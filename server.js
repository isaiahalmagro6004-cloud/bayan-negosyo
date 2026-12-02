'use strict';
/*
 * Bayan Negosyo: Philippine Tycoon - local game server (zero dependencies).
 *
 * Serves index.html and style.css, plus a small JSON API:
 *   GET    /api/health            server status
 *   GET    /api/slots             metadata for the 3 save slots
 *   POST   /api/save?slot=1       store a game (validated, written atomically)
 *   GET    /api/load?slot=1       read a saved game (null if empty)
 *   DELETE /api/save?slot=1       delete a save slot
 *   POST   /api/score             record a finished game
 *   GET    /api/scores            top 10 finished games
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const zlib = require('zlib');
const crypto = require('crypto');

const PORT = Number(process.env.PORT) || 3000;
const HOST = process.env.HOST || '0.0.0.0'; // 0.0.0.0 is required on Render/Railway/Docker
const ROOT = __dirname;
const DATA = path.join(ROOT, 'data');
const MAX_BODY = 1024 * 1024;       // 1 MB per request body
const SLOT_COUNT = 3;
const SCORE_LIMIT = 10;
const RATE_WINDOW_MS = 60 * 1000;
const RATE_MAX = 240;               // requests per IP per minute
const SAVE_VERSION = 3;
const STARTED = Date.now();

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.json': 'application/json; charset=utf-8',
  '.ico': 'image/x-icon',
  '.svg': 'image/svg+xml'
};

// Only these files can ever be served. Nothing else on disk is reachable.
const STATIC = new Map([
  ['/', 'index.html'],
  ['/index.html', 'index.html'],
  ['/style.css', 'style.css']
]);

const staticCache = new Map(); // file -> { mtime, raw, gz, etag }
const hits = new Map();        // ip -> [timestamps]

/* ----------------------------- small helpers ----------------------------- */

function log(id, ...args) {
  const t = new Date().toISOString().slice(11, 19);
  console.log(`[${t}] [${id}]`, ...args);
}

function ensureDataDir() {
  try { fs.mkdirSync(DATA, { recursive: true }); }
  catch (err) { console.error('Cannot create data folder:', err.message); process.exit(1); }
}

function slotFile(n) { return path.join(DATA, `slot${n}.json`); }
const SCORE_FILE = () => path.join(DATA, 'scores.json');

function readJSON(file, fallback) {
  try {
    if (!fs.existsSync(file)) return fallback;
    return JSON.parse(fs.readFileSync(file, 'utf8'));
  } catch (err) {
    console.warn(`Could not read ${path.basename(file)}: ${err.message}`);
    // Try the backup written by atomicWrite before giving up.
    try { return JSON.parse(fs.readFileSync(file + '.bak', 'utf8')); }
    catch { return fallback; }
  }
}

// Write to a temp file, keep the previous version as .bak, then rename.
// A crash mid-write can never leave a half-written save behind.
function atomicWrite(file, text) {
  const tmp = file + '.tmp';
  fs.writeFileSync(tmp, text);
  if (fs.existsSync(file)) {
    try { fs.copyFileSync(file, file + '.bak'); } catch { /* backup is best-effort */ }
  }
  fs.renameSync(tmp, file);
}

function send(res, code, body, headers = {}) {
  res.writeHead(code, Object.assign({
    'X-Content-Type-Options': 'nosniff',
    'X-Frame-Options': 'SAMEORIGIN',
    'Referrer-Policy': 'no-referrer',
    'Cache-Control': 'no-store'
  }, headers));
  res.end(body);
}

function sendJSON(res, code, obj) {
  send(res, code, JSON.stringify(obj), { 'Content-Type': MIME['.json'] });
}

function readBody(req) {
  return new Promise((resolve, reject) => {
    let size = 0;
    const chunks = [];
    req.on('data', chunk => {
      size += chunk.length;
      if (size > MAX_BODY) {
        reject(Object.assign(new Error('Request body too large'), { status: 413 }));
        req.destroy();
        return;
      }
      chunks.push(chunk);
    });
    req.on('end', () => resolve(Buffer.concat(chunks).toString('utf8')));
    req.on('error', reject);
  });
}

function parseSlot(url) {
  const n = Number(url.searchParams.get('slot') || 1);
  if (!Number.isInteger(n) || n < 1 || n > SLOT_COUNT) {
    throw Object.assign(new Error(`slot must be 1-${SLOT_COUNT}`), { status: 400 });
  }
  return n;
}

function rateLimited(ip) {
  const now = Date.now();
  const list = (hits.get(ip) || []).filter(t => now - t < RATE_WINDOW_MS);
  list.push(now);
  hits.set(ip, list);
  return list.length > RATE_MAX;
}

// Clean out idle IPs so the map cannot grow forever.
setInterval(() => {
  const now = Date.now();
  for (const [ip, list] of hits) {
    if (!list.some(t => now - t < RATE_WINDOW_MS)) hits.delete(ip);
  }
}, RATE_WINDOW_MS).unref();

/* ------------------------------ save validation -------------------------- */

function isNum(v) { return typeof v === 'number' && Number.isFinite(v); }

// The client is trusted to play, but not to send garbage: check the shape
// so a bad or corrupted file cannot be stored and later crash the game.
function validateSave(s) {
  if (!s || typeof s !== 'object' || Array.isArray(s)) return 'save must be an object';
  if (s.v !== SAVE_VERSION) return `save version must be ${SAVE_VERSION}`;
  for (const k of ['day', 'cash', 'rep', 'com', 'credit', 'loan']) {
    if (!isNum(s[k])) return `${k} must be a number`;
  }
  if (s.day < 1 || s.day > 400) return 'day out of range';
  if (s.rep < 0 || s.rep > 100 || s.com < 0 || s.com > 100) return 'meters out of range';
  if (!Array.isArray(s.outlets) || s.outlets.length < 1 || s.outlets.length > 12) return 'outlets invalid';
  for (const o of s.outlets) {
    if (!o || typeof o.biz !== 'string' || typeof o.city !== 'string') return 'outlet malformed';
    if (!isNum(o.stock) || !isNum(o.price) || !Array.isArray(o.staff)) return 'outlet fields malformed';
  }
  if (!Array.isArray(s.npc) || !Array.isArray(s.news) || !Array.isArray(s.orders) || !Array.isArray(s.queue)) {
    return 'lists malformed';
  }
  return null;
}

function slotMeta(n) {
  const s = readJSON(slotFile(n), null);
  if (!s || validateSave(s)) return { slot: n, empty: true };
  let saved = null;
  try { saved = fs.statSync(slotFile(n)).mtime.toISOString(); } catch { /* ignore */ }
  return {
    slot: n, empty: false, name: String(s.name || 'Player').slice(0, 24),
    day: s.day, cash: Math.round(s.cash), outlets: s.outlets.length, saved
  };
}

/* ------------------------------- API routes ------------------------------ */

async function handleApi(req, res, url, id) {
  const route = url.pathname;
  const method = req.method;

  if (route === '/api/health' && method === 'GET') {
    return sendJSON(res, 200, { ok: true, uptime: Math.round((Date.now() - STARTED) / 1000), node: process.version });
  }

  if (route === '/api/slots' && method === 'GET') {
    const out = [];
    for (let n = 1; n <= SLOT_COUNT; n++) out.push(slotMeta(n));
    return sendJSON(res, 200, out);
  }

  if (route === '/api/save') {
    const slot = parseSlot(url);
    if (method === 'POST') {
      const body = await readBody(req);
      let save;
      try { save = JSON.parse(body); }
      catch { return sendJSON(res, 400, { ok: false, error: 'invalid JSON' }); }
      const problem = validateSave(save);
      if (problem) return sendJSON(res, 400, { ok: false, error: problem });
      atomicWrite(slotFile(slot), JSON.stringify(save));
      log(id, `saved slot ${slot} (day ${save.day})`);
      return sendJSON(res, 200, { ok: true, slot });
    }
    if (method === 'DELETE') {
      for (const f of [slotFile(slot), slotFile(slot) + '.bak']) {
        try { fs.unlinkSync(f); } catch { /* already gone */ }
      }
      return sendJSON(res, 200, { ok: true, slot });
    }
    return methodNotAllowed(res, 'POST, DELETE');
  }

  if (route === '/api/load' && method === 'GET') {
    const slot = parseSlot(url);
    const s = readJSON(slotFile(slot), null);
    if (!s || validateSave(s)) return send(res, 200, 'null', { 'Content-Type': MIME['.json'] });
    return sendJSON(res, 200, s);
  }

  if (route === '/api/score') {
    if (method !== 'POST') return methodNotAllowed(res, 'POST');
    const body = await readBody(req);
    let entry;
    try { entry = JSON.parse(body); }
    catch { return sendJSON(res, 400, { ok: false, error: 'invalid JSON' }); }
    if (!entry || !isNum(entry.score) || !isNum(entry.networth)) {
      return sendJSON(res, 400, { ok: false, error: 'score and networth are required numbers' });
    }
    const clean = {
      name: String(entry.name || 'Player').replace(/[<>]/g, '').slice(0, 24),
      ending: String(entry.ending || 'Unknown').replace(/[<>]/g, '').slice(0, 40),
      business: String(entry.business || '').replace(/[<>]/g, '').slice(0, 30),
      score: Math.round(entry.score),
      networth: Math.round(entry.networth),
      rep: Math.round(Number(entry.rep) || 0),
      com: Math.round(Number(entry.com) || 0),
      date: new Date().toISOString()
    };
    const list = readJSON(SCORE_FILE(), []);
    list.push(clean);
    list.sort((a, b) => b.score - a.score);
    atomicWrite(SCORE_FILE(), JSON.stringify(list.slice(0, 50)));
    log(id, `score ${clean.score} for ${clean.name}`);
    return sendJSON(res, 200, { ok: true });
  }

  if (route === '/api/scores' && method === 'GET') {
    return sendJSON(res, 200, readJSON(SCORE_FILE(), []).slice(0, SCORE_LIMIT));
  }

  return sendJSON(res, 404, { ok: false, error: 'unknown API route' });
}

function methodNotAllowed(res, allow) {
  send(res, 405, JSON.stringify({ ok: false, error: 'method not allowed' }),
    { Allow: allow, 'Content-Type': MIME['.json'] });
}

/* ---------------------------- static file serving ------------------------ */

function loadStatic(name) {
  const file = path.join(ROOT, name);
  const mtime = fs.statSync(file).mtimeMs;
  const cached = staticCache.get(name);
  if (cached && cached.mtime === mtime) return cached;
  const raw = fs.readFileSync(file);
  const entry = {
    mtime, raw,
    gz: zlib.gzipSync(raw),
    etag: '"' + crypto.createHash('sha1').update(raw).digest('hex').slice(0, 16) + '"'
  };
  staticCache.set(name, entry);
  return entry;
}

function serveStatic(req, res, name) {
  let entry;
  try { entry = loadStatic(name); }
  catch (err) {
    return send(res, 500, `Missing file: ${name}. Keep all four project files in one folder.`,
      { 'Content-Type': 'text/plain; charset=utf-8' });
  }
  const headers = {
    'Content-Type': MIME[path.extname(name)] || 'application/octet-stream',
    ETag: entry.etag,
    'Cache-Control': 'no-cache',
    Vary: 'Accept-Encoding'
  };
  if (req.headers['if-none-match'] === entry.etag) return send(res, 304, '', headers);
  const wantsGzip = /\bgzip\b/.test(req.headers['accept-encoding'] || '');
  if (wantsGzip) {
    headers['Content-Encoding'] = 'gzip';
    headers['Content-Length'] = entry.gz.length;
  } else {
    headers['Content-Length'] = entry.raw.length;
  }
  if (req.method === 'HEAD') return send(res, 200, '', headers);
  send(res, 200, wantsGzip ? entry.gz : entry.raw, headers);
}

/* --------------------------------- server -------------------------------- */

const server = http.createServer(async (req, res) => {
  const id = crypto.randomBytes(3).toString('hex');
  const ip = req.socket.remoteAddress || 'unknown';
  try {
    const url = new URL(req.url, 'http://localhost');
    if (rateLimited(ip)) return sendJSON(res, 429, { ok: false, error: 'slow down' });

    if (url.pathname.startsWith('/api/')) {
      log(id, req.method, url.pathname);
      return await handleApi(req, res, url, id);
    }

    if (req.method !== 'GET' && req.method !== 'HEAD') return methodNotAllowed(res, 'GET, HEAD');
    const name = STATIC.get(url.pathname);
    if (!name) return send(res, 404, 'Not found', { 'Content-Type': 'text/plain; charset=utf-8' });
    return serveStatic(req, res, name);
  } catch (err) {
    const status = err.status || 500;
    if (status === 500) console.error(`[${id}] error:`, err);
    if (!res.headersSent) sendJSON(res, status, { ok: false, error: status === 500 ? 'server error' : err.message });
    else res.end();
  }
});

server.on('error', err => {
  if (err.code === 'EADDRINUSE') console.error(`Port ${PORT} is busy. Try: PORT=3001 node server.js`);
  else console.error('Server error:', err.message);
  process.exit(1);
});

function shutdown(signal) {
  console.log(`\n${signal} received. Closing server...`);
  server.close(() => process.exit(0));
  setTimeout(() => process.exit(0), 2000).unref();
}
process.on('SIGINT', () => shutdown('SIGINT'));
process.on('SIGTERM', () => shutdown('SIGTERM'));

ensureDataDir();
server.listen(PORT, HOST, () => {
  console.log('==========================================');
  console.log(' Bayan Negosyo: Philippine Tycoon');
  console.log(` Listening on ${HOST}:${PORT} (local: http://localhost:${PORT})`);
  console.log(' Saves and scores live in the ./data folder');
  console.log('==========================================');
});

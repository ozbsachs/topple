// TOPPLE round engine. In production this runs on the server; the client only ever sees what drop() returns.
(function (root) {
  // --- sha256 / hmac (sync, no dependencies) ---
  const K = [], H0 = []; { let n = 2, c = 0; const f = x => ((x - Math.floor(x)) * 4294967296) | 0; while (c < 64) { let p = 1; for (let i = 2; i * i <= n; i++) if (n % i === 0) { p = 0; break; } if (p) { if (c < 8) H0.push(f(Math.sqrt(n))); K.push(f(Math.cbrt(n))); c++; } n++; } }
  function sha256(b) {
    const l = b.length, m = new Uint8Array(((l + 72) >> 6) << 6); m.set(b); m[l] = 128; const dv = new DataView(m.buffer); dv.setUint32(m.length - 8, Math.floor(l / 536870912)); dv.setUint32(m.length - 4, l << 3);
    const h = H0.slice(), w = new Int32Array(64), r = (x, n) => (x >>> n) | (x << (32 - n));
    for (let o = 0; o < m.length; o += 64) {
      for (let i = 0; i < 16; i++) w[i] = dv.getInt32(o + i * 4);
      for (let i = 16; i < 64; i++) { const a = w[i - 15], e = w[i - 2]; w[i] = (w[i - 16] + (r(a, 7) ^ r(a, 18) ^ (a >>> 3)) + w[i - 7] + (r(e, 17) ^ r(e, 19) ^ (e >>> 10))) | 0; }
      let [a, b1, c, d, e, f, g, x] = h;
      for (let i = 0; i < 64; i++) { const t1 = (x + (r(e, 6) ^ r(e, 11) ^ r(e, 25)) + ((e & f) ^ (~e & g)) + K[i] + w[i]) | 0, t2 = ((r(a, 2) ^ r(a, 13) ^ r(a, 22)) + ((a & b1) ^ (a & c) ^ (b1 & c))) | 0; x = g; g = f; f = e; e = (d + t1) | 0; d = c; c = b1; b1 = a; a = (t1 + t2) | 0; }
      [a, b1, c, d, e, f, g, x].forEach((v, i) => h[i] = (h[i] + v) | 0);
    }
    const out = new Uint8Array(32), od = new DataView(out.buffer); h.forEach((v, i) => od.setInt32(i * 4, v)); return out;
  }
  const enc = new TextEncoder(), toHex = b => Array.from(b, x => x.toString(16).padStart(2, '0')).join('');
  function hmac(key, msg) { let k = enc.encode(key); if (k.length > 64) k = sha256(k); const i = new Uint8Array(64), o = new Uint8Array(64); for (let n = 0; n < 64; n++) { i[n] = (k[n] || 0) ^ 54; o[n] = (k[n] || 0) ^ 92; } const m = enc.encode(msg), a = new Uint8Array(64 + m.length); a.set(i); a.set(m, 64); const b = new Uint8Array(96); b.set(o); b.set(sha256(a), 64); return sha256(b); }
  // 52-bit float in [0,1)
  const float = (s, c, n, step) => { const h = hmac(s, `${c}:${n}:${step}`); return (((h[0] << 24 | h[1] << 16 | h[2] << 8 | h[3]) >>> 0) * 1048576 + (h[4] << 12 | h[5] << 4 | h[6] >> 4)) / 4503599627370496; };

  // --- rules ---
  const RTP = .983, CAP = 10000, CLOSE = .35;
  const TYPES = { std: { w: .40 }, heavy: { w: .16 }, sketchy: { w: .13 }, slime: { w: .09 }, gold: { w: .11 }, bunker: { w: .0275 }, rocket: { w: .0275 }, mine: { w: .0275 }, beacon: { w: .0275 } };
  // Difficulty only changes the step size, and the chance is always 1/step, so every level returns the same 98.3%.
  const LEVELS = {
    easy: { std: 1.1, heavy: 1.2, sketchy: 1.4, slime: 1.15, gold: 3 },
    medium: { std: 1.25, heavy: 1.5, sketchy: 2, slime: 1.4, gold: 5 },
    hard: { std: 1.6, heavy: 2, sketchy: 3, slime: 1.8, gold: 7 },
    extreme: { std: 2.5, heavy: 3.5, sketchy: 5, slime: 3, gold: 10 },
  };
  // Power houses cannot fall and do not change the multiplier. What they do:
  // bunker: one safe floor. rocket: three safe floors.
  // mine: the next block is gold. beacon: the next three blocks are Steady.
  const POWERS = ['bunker', 'rocket', 'mine', 'beacon'], isPower = t => POWERS.includes(t), special = t => t === 'gold' || isPower(t);
  const typeOf = r => { let a = 0; for (const k in TYPES) { a += TYPES[k].w; if (r < a) return k; } return 'std'; };
  // The drawn type, after what earlier blocks did to it. a[k] = final type of block k, counted from 1.
  const settle = (raw, k, a) => a[k - 1] === 'mine' ? 'gold' : a[k - 1] === 'beacon' || a[k - 2] === 'beacon' || a[k - 3] === 'beacon' ? 'std' : (k === 1 || a[k - 1] === 'slime') && special(raw) ? 'std' : raw;
  // One drop. Slime is a two-floor drop: it carries the whole step and the guaranteed block after it pays nothing extra,
  // so there is no point where cashing out is worth less than 98.3%. The last drop shrinks to land exactly on the cap.
  const odds = (type, mult, level = 'medium') => { const x = isPower(type) ? 1 : Math.min(LEVELS[level][type], CAP / mult); return { x, p: 1 / x }; };

  class Server {
    constructor(o = {}) { this.rand = o.rand || (() => toHex(crypto.getRandomValues(new Uint8Array(32)))); this.clientSeed = o.clientSeed || 'topple'; this.nonce = 0; this.balance = o.balance ?? 100000; this.rotate(); this.r = null; } // money in cents
    rotate() { const old = this.seed; this.seed = this.rand(); this.hash = toHex(sha256(enc.encode(this.seed))); this.nonce = 0; return old; }
    _type(k) { const a = this.r.types; for (let i = a.length; i <= k; i++) a[i] = settle(typeOf(float(this.seed, this.clientSeed, this.nonce, i * 2)), i, a); return a[k]; }
    _roll(k) { return float(this.seed, this.clientSeed, this.nonce, k * 2 + 1); }
    _queue() { const r = this.r, q = []; for (let i = 1; i <= 3; i++) q.push(this._type(r.k + i)); return q; }
    _pub(x = {}) { const r = this.r, q = this._queue(); return { floor: r.floor, block: r.k, mult: r.mult, payout: Math.floor(r.bet * r.mult + 1e-7), queue: q, level: r.level, next: odds(q[0], r.mult, r.level), canSkip: r.live && r.floor > 0 && q[0] === 'gold', balance: this.balance, over: !r.live, ...x }; }
    start(bet, level = 'medium') { if (this.r && this.r.live) throw Error('ROUND_OPEN'); if (!Number.isInteger(bet) || bet < 1) throw Error('BAD_BET'); if (!Object.hasOwn(LEVELS, level)) throw Error('BAD_LEVEL'); if (bet > this.balance) throw Error('NO_FUNDS'); this.balance -= bet; this.nonce++; this.r = { seed: this.seed, bet, level, floor: 0, k: 0, mult: RTP, types: [null], live: true }; return this._pub({ hash: this.hash, nonce: this.nonce }); }
    drop() { // k counts blocks used, floor counts height
      const r = this.r; if (!r || !r.live) throw Error('NO_ROUND');
      const k = r.k + 1, type = this._type(k), roll = this._roll(k), { x, p } = odds(type, r.mult, r.level), survived = roll < p;
      // How close the roll was, 0 = a hair from going the other way. Spread evenly for wins and falls, so a close call holds exactly as often as p says.
      const edge = p >= 1 ? null : survived ? (p - roll) / p : (roll - p) / (1 - p);
      if (!survived) { r.live = false; const q = this._queue(); r.mult = 0; return { survived, type, edge, drama_tier: type === 'slime' ? 'slime_splat' : 'collapse', floor: r.floor, mult: 0, payout: 0, queue: q, balance: this.balance, over: true }; }
      r.mult *= x; r.k = k; r.floor++; const capped = r.mult >= CAP - 1e-6; let free = [];
      if (!capped) for (let t = type; t === 'slime'; r.k++, r.floor++) free.push(t = this._type(r.k + 1)); // a free slime grabs the next block too, until something else lands
      if (type === 'rocket') { free = ['std', 'std']; r.floor += 2; }
      const tier = type === 'slime' ? 'slime_cinch' : type === 'gold' ? 'gold' : isPower(type) ? 'power' : edge < CLOSE ? 'near_miss' : 'clean', out = { survived, type, edge, free, drama_tier: tier };
      if (capped) { r.mult = CAP; return { ...this.cashout(), ...out, capped }; }
      return this._pub(out);
    }
    skip() { const r = this.r; if (!r || !r.live || !r.floor || this._type(r.k + 1) !== 'gold') throw Error('NO_SKIP'); r.k++; return this._pub({ skipped: true }); } // gold only, never after seeing its result
    cashout() { const r = this.r; if (!r || !r.live || !r.floor) throw Error('NO_CASHOUT'); r.live = false; const pay = Math.floor(r.bet * r.mult + 1e-7); this.balance += pay; return this._pub({ cashed: pay }); }
    // After a cash out only: what the rest of this tower would have done, passing on every gold house. Pays nothing and changes nothing.
    peek() {
      const r = this.r; if (!r || r.live || !r.mult || r.seed !== this.seed) throw Error('NO_PEEK'); const out = []; let k = r.k, mult = r.mult, floor = r.floor;
      while (mult < CAP - 1e-6) { k++; const type = this._type(k); if (type === 'gold') continue; const { x, p } = odds(type, mult, r.level), survived = this._roll(k) < p; if (!survived) { out.push({ type, survived, mult, floor, free: [] }); break; } mult = Math.min(CAP, mult * x); floor++; let free = []; if (mult < CAP - 1e-6) for (let t = type; t === 'slime'; k++, floor++) free.push(t = this._type(k + 1)); if (type === 'rocket') { free = ['std', 'std']; floor += 2; } out.push({ type, survived, mult, floor, free }); }
      return out;
    }
  }
  const api = { Server, TYPES, LEVELS, POWERS, isPower, settle, RTP, CAP, CLOSE, odds, typeOf, float, sha256: s => toHex(sha256(enc.encode(s))), hmacHex: (k, m) => toHex(hmac(k, m)) };
  if (typeof module !== 'undefined') module.exports = api; else root.ToppleEngine = api;
})(this);

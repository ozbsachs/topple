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
  const RTP = .983, CAP = 10000;
  const TYPES = { std: { w: .55 }, heavy: { w: .20 }, sketchy: { w: .15 }, slime: { w: .10 } };
  // Difficulty only changes the step size, and the chance is always 1/step, so every level returns the same 98.3%.
  const LEVELS = {
    easy: { std: 1.1, heavy: 1.2, sketchy: 1.4, slime: 1.15 },
    medium: { std: 1.25, heavy: 1.5, sketchy: 2, slime: 1.4 },
    hard: { std: 1.6, heavy: 2, sketchy: 3, slime: 1.8 },
    extreme: { std: 2.5, heavy: 3.5, sketchy: 5, slime: 3 },
  };
  const typeOf = r => { let a = 0; for (const k in TYPES) { a += TYPES[k].w; if (r < a) return k; } return 'std'; };
  // One drop. Slime is a two-floor drop: it carries the whole step and the guaranteed block after it pays nothing extra,
  // so there is no point where cashing out is worth less than 98.3%. The last drop shrinks to land exactly on the cap.
  const odds = (type, mult, level = 'medium') => { const x = Math.min(LEVELS[level][type], CAP / mult); return { x, p: 1 / x }; };

  class Server {
    constructor(o = {}) { this.rand = o.rand || (() => toHex(crypto.getRandomValues(new Uint8Array(32)))); this.clientSeed = o.clientSeed || 'topple'; this.nonce = 0; this.balance = o.balance ?? 100000; this.rotate(); this.r = null; } // money in cents
    rotate() { const old = this.seed; this.seed = this.rand(); this.hash = toHex(sha256(enc.encode(this.seed))); this.nonce = 0; return old; }
    _type(f) { return typeOf(float(this.seed, this.clientSeed, this.nonce, f * 2)); }
    _roll(f) { return float(this.seed, this.clientSeed, this.nonce, f * 2 + 1); }
    _queue() { const r = this.r, q = []; for (let i = 1; i <= 3; i++) q.push(this._type(r.floor + i)); return q; }
    _pub(x = {}) { const r = this.r; return { floor: r.floor, mult: r.mult, payout: Math.floor(r.bet * r.mult + 1e-7), queue: this._queue(), level: r.level, next: odds(this._type(r.floor + 1), r.mult, r.level), balance: this.balance, over: !r.live, ...x }; }
    start(bet, level = 'medium') { if (this.r && this.r.live) throw Error('ROUND_OPEN'); if (!Number.isInteger(bet) || bet < 1) throw Error('BAD_BET'); if (!Object.hasOwn(LEVELS, level)) throw Error('BAD_LEVEL'); if (bet > this.balance) throw Error('NO_FUNDS'); this.balance -= bet; this.nonce++; this.r = { bet, level, floor: 0, mult: RTP, live: true }; return this._pub({ hash: this.hash, nonce: this.nonce }); }
    drop() {
      const r = this.r; if (!r || !r.live) throw Error('NO_ROUND');
      const f = r.floor + 1, type = this._type(f), roll = this._roll(f), { x, p } = odds(type, r.mult, r.level), survived = roll < p;
      if (!survived) { r.live = false; const fl = r.floor; const q = this._queue(); r.mult = 0; return { survived, type, drama_tier: type === 'slime' ? 'slime_splat' : 'collapse', floor: fl, mult: 0, payout: 0, queue: q, balance: this.balance, over: true }; }
      r.mult *= x; r.floor = f; let free = null; if (type === 'slime' && r.mult < CAP - 1e-6) { free = this._type(f + 1); r.floor = f + 1; }
      const tier = type === 'slime' ? 'slime_cinch' : roll > p - .05 ? 'near_miss' : 'clean';
      if (r.mult >= CAP - 1e-6) { r.mult = CAP; return { ...this.cashout(), survived, type, free, drama_tier: tier, capped: true }; }
      return this._pub({ survived, type, free, drama_tier: tier });
    }
    cashout() { const r = this.r; if (!r || !r.live || !r.floor) throw Error('NO_CASHOUT'); r.live = false; const pay = Math.floor(r.bet * r.mult + 1e-7); this.balance += pay; return this._pub({ cashed: pay }); }
  }
  const api = { Server, TYPES, LEVELS, RTP, CAP, odds, typeOf, float, sha256: s => toHex(sha256(enc.encode(s))), hmacHex: (k, m) => toHex(hmac(k, m)) };
  if (typeof module !== 'undefined') module.exports = api; else root.ToppleEngine = api;
})(this);

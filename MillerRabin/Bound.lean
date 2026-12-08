/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/

module

public import MillerRabin.Defs
public import PrimeCert.SieveCorrect

import PrimeCert.ForMathlib

/-! # The Wieferich condition along a residue class of a sieve

`wieferichAtK lit t` checks the Wieferich condition at index `t` of the sieve `lit`, with
`wieferichAtK_iff` as its specification. `not_wieferich_of_forallB` concludes that a prime is not
Wieferich from a `forallB` scan of its residue class modulo `m`.
-/

namespace MillerRabin

open PrimeCert PrimeCert.Sieve

/-- The Wieferich check at index `t` of the sieve `lit`: true when bit `t` is clear or `value t`
is not `Wieferich`. -/
@[expose] public noncomputable def wieferichAtK (lit t : ℕ) : Bool :=
  (testBitK lit t).not.or (wieferichK (valueK t)).not

/-- The check holds exactly when bit `t` is clear or `value t` fails `wieferichK`. -/
@[simp, grind =] public theorem wieferichAtK_iff {lit t : ℕ} :
    wieferichAtK lit t ↔ ¬lit.testBit t ∨ ¬wieferichK (value t) := by grind [wieferichAtK]

/-- A prime `p ≤ n` coprime to 6 at whose index `wieferichAtK lit` holds is not Wieferich. -/
public theorem not_wieferich_of_wieferichAtK {n lit p : ℕ} (hs : IsSieve n lit) (hp : p.Prime)
    (hb : p ≤ n) (hc : p.Coprime 6) (h : wieferichAtK lit (index p)) : ¬Wieferich p := by
  grind [wieferichK_eq_false_iff, hp.ne_one, IsSieve.testBit_of_prime]

/-- A prime `p ≤ n` coprime to 6 is not Wieferich if `wieferichAtK lit` holds at the `len` indices
`index (p % m) + m / 3 * i` for `j ≤ i < j + len`, where `6 ∣ m` and `j ≤ p / m < j + len`. -/
public theorem not_wieferich_of_forallB_offset {n lit p m j len : ℕ} (hs : IsSieve n lit)
    (hp : p.Prime) (hb : p ≤ n) (hm : 6 ∣ m) (hc : p.Coprime 6) (hj : j ≤ p / m)
    (hk : p / m - j < len)
    (hfold : forallB (wieferichAtK lit) (index (p % m) + m / 3 * j) len (m / 3)) :
    ¬Wieferich p :=
  not_wieferich_of_wieferichAtK hs hp hb hc <| by
    have hr : (p % m).Coprime 6 := by
      rwa [Nat.coprime_six_iff, Nat.mod_mod_of_dvd p hm, ← Nat.coprime_six_iff]
    simpa [Nat.mod_add_div] using apply_index_add_mul_of_forallB hr hm hj hk hfold

/-- A prime `p ≤ n` coprime to 6 is not Wieferich if `wieferichAtK lit` holds at the `len` indices
`index (p % m) + m / 3 * i` for `i < len`, where `6 ∣ m` and `p / m < len`. -/
public theorem not_wieferich_of_forallB {n lit p m len : ℕ} (hs : IsSieve n lit) (hp : p.Prime)
    (hb : p ≤ n) (hm : 6 ∣ m) (hc : p.Coprime 6) (hk : p / m < len)
    (hfold : forallB (wieferichAtK lit) (index (p % m)) len (m / 3)) : ¬Wieferich p :=
  not_wieferich_of_forallB_offset hs hp hb hm hc (Nat.zero_le _) (by simpa using hk)
    (by simpa using hfold)

end MillerRabin

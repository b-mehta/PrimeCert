/-
Copyright (c) 2026 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/

module

public import MillerRabin.Defs
public import PrimeCert.SieveCorrect
public import PrimeCert.ForallB

import PrimeCert.ForMathlib

/-! # The Wieferich condition along a residue class of a sieve

`wieferichAtK s` reads the condition at one position of the sieve `s`, with `wieferichAtK_iff` as
its specification. `not_wieferich_of_fold` and `not_wieferich_of_fold_offset` turn a scan of one
residue class into the statement that a prime of that class fails the condition.
-/

namespace MillerRabin

open PrimeCert PrimeCert.Sieve

/-- The Wieferich check at position `t` of the sieve `s`: true when the bit at `t` is clear, or
when the number at `t` fails `Wieferich`. -/
@[expose] public noncomputable def wieferichAtK (s t : ℕ) : Bool :=
  (testBitK s t).not.or (wieferichK (valueK t)).not

/-- The check holds exactly when the bit is clear or the number there fails `Wieferich`. -/
@[simp, grind =] public theorem wieferichAtK_iff {s t : ℕ} :
    wieferichAtK s t ↔ ¬ s.testBit t ∨ ¬ wieferichK (value t) := by
  grind [wieferichAtK]

/-- A prime `p ≤ n` coprime to 6 at whose index `wieferichAtK s` holds is not Wieferich. -/
public theorem not_wieferich_of_check {n s p : ℕ} (hs : IsSieve n s) (hp : p.Prime)
    (hb : p ≤ n) (hc : p.Coprime 6) (h : wieferichAtK s (index p)) :
    ¬ Wieferich p := by
  grind [wieferichK_eq_false_iff, hp.ne_one, value_index, hs.testBit_of_prime hp hb hc]

/-- A prime `p ≤ n` coprime to 6 is not Wieferich if `wieferichAtK s` holds at the `len` indices
`index (p % m) + d * i` for `j ≤ i < j + len`, where `d = m / 3`, `6 ∣ m` and `j ≤ p / m < j + len`.
-/
public theorem not_wieferich_of_fold_offset {n s p m d j len : ℕ} (hs : IsSieve n s)
    (hp : p.Prime) (hb : p ≤ n) (hm : 6 ∣ m) (hc : p.Coprime 6) (hd : m / 3 = d)
    (hj : j ≤ p / m) (hk : p / m - j < len)
    (hfold : forallB (wieferichAtK s) (index (p % m) + d * j) len d) : ¬ Wieferich p := by
  refine not_wieferich_of_check hs hp hb hc ?_
  have := apply_index_add_mul_of_forallB (k := p / m) (hc.mod_six hm) hm hd hj hk hfold
  rwa [Nat.mod_add_div] at this

/-- A prime `p ≤ n` coprime to 6 is not Wieferich if `wieferichAtK s` holds at the `len` indices
`index (p % m) + (m / 3) * i` for `i < len`, where `6 ∣ m` and `p / m < len`. -/
public theorem not_wieferich_of_fold {n s p m len : ℕ} (hs : IsSieve n s) (hp : p.Prime)
    (hb : p ≤ n) (hm : 6 ∣ m) (hc : p.Coprime 6) (hk : p / m < len)
    (hfold : forallB (wieferichAtK s) (index (p % m)) len (m / 3)) : ¬ Wieferich p :=
  not_wieferich_of_fold_offset hs hp hb hm hc rfl (Nat.zero_le _) (by simpa using hk)
    (by simpa using hfold)

end MillerRabin

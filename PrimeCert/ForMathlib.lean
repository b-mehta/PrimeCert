/-
Copyright (c) 2025 Kenny Lau, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Bhavik Mehta
-/
module

public import Mathlib.Algebra.BigOperators.ModEq
public import Mathlib.RingTheory.Multiplicity

import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Finset.Pairwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Order

/-! # Lemmas destined for Mathlib

General-purpose facts about `Nat.ModEq`, `multiplicity`, and primality used by the
certificate proofs. None of these are specific to primality certificates; they are collected
here as candidates for upstreaming to Mathlib.
-/

public theorem Nat.prime_iff_not_exists_mul_eq' (p : ℕ) :
    Nat.Prime p ↔ 2 ≤ p ∧ ¬∃ m n, 2 ≤ m ∧ m < p ∧ 2 ≤ n ∧ n < p ∧ m * n = p := by
  rw [prime_iff_not_exists_mul_eq]
  refine and_congr_right fun hp ↦ not_congr <| exists_congr fun m ↦ exists_congr fun n ↦ ?_
  refine ⟨fun ⟨hmp, hnp, hmnp⟩ ↦ ⟨?_, hmp, ?_, hnp, hmnp⟩, by tauto⟩
  · by_contra hm; interval_cases m <;> lia
  · by_contra hn; interval_cases n <;> lia

theorem Nat.modEq_finset_prod_iff {a b : ℕ} {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (co : (s : Set ι).Pairwise (Coprime.onFun e)) :
    a ≡ b [MOD ∏ i ∈ s, e i] ↔ ∀ i ∈ s, a ≡ b [MOD e i] := by
  classical
  obtain ⟨l, hl, rfl⟩ := s.exists_list_nodup_eq
  rw [List.prod_toFinset e hl, Nat.modEq_list_map_prod_iff]
  · simp_rw [List.mem_toFinset]
  · rwa [← List.pairwise_iff_coe_toFinset_pairwise hl]

public theorem Nat.modEq_iff_forall_prime_dvd {a b n : ℕ} (hn₀ : n ≠ 0) :
    a ≡ b [MOD n] ↔ ∀ p : ℕ, p ∣ n → p.Prime → a ≡ b [MOD p ^ multiplicity p n] := by
  conv_lhs => rw [← prod_factorization_pow_eq_self hn₀]
  rw [Finsupp.prod, modEq_finset_prod_iff]
  · simp_rw [support_factorization, mem_primeFactors_of_ne_zero hn₀, and_comm, and_imp]
    refine forall_congr' fun p ↦ imp_congr_right fun hpn ↦ imp_congr_right fun hp ↦ ?_
    rw [multiplicity_eq_factorization hp]
  · grind [support_factorization, coprime_pow_primes, Set.Pairwise]

public theorem Nat.pow_multiplicity_dvd_of_dvd_of_not_dvd_div
    {q n x : ℕ} (hq : q.Prime) (hxn : x ∣ n) (hxnq : ¬ x ∣ n / q) :
    q ^ multiplicity q n ∣ x := by
  by_cases hqn : q ∣ n
  · obtain ⟨n, rfl⟩ := hqn
    rw [Nat.mul_div_cancel_left _ hq.pos] at hxnq
    by_cases hn₀ : n = 0
    · subst hn₀; exact (hxnq <| dvd_zero _).elim
    have hqn₀ : q * n ≠ 0 := mul_ne_zero hq.ne_zero hn₀
    have hx₀ : x ≠ 0 := by rintro rfl; exact hqn₀ <| zero_dvd_iff.mp hxn
    rw [← Nat.factorization_le_iff_dvd hx₀ hn₀] at hxnq
    rw [← Nat.factorization_le_iff_dvd hx₀ hqn₀] at hxn
    rw [Nat.factorization_mul hq.ne_zero hn₀, hq.factorization, add_comm] at hxn
    refine pow_dvd_of_le_multiplicity ?_
    rw [multiplicity_eq_factorization hq, multiplicity_eq_factorization hq,
      Nat.factorization_mul hq.ne_zero hn₀, Finsupp.add_apply, hq.factorization,
      Finsupp.single_apply, ite_eq_left rfl, add_comm]
    refine le_of_not_gt fun h ↦ hxnq fun p ↦ ?_
    by_cases hpq : p = q
    · subst hpq; exact Nat.lt_succ_iff.mp h
    convert hxn p using 1
    rw [Finsupp.add_apply, Finsupp.single_apply, ite_eq_right (Ne.symm hpq), add_zero]
  · rw [multiplicity_eq_factorization hq, factorization_eq_zero_of_not_dvd hqn, pow_zero]
    exact one_dvd _

public theorem Nat.modEq_one_of_dvd_of_prime (n b : ℕ)
    (prime : ∀ p, Nat.Prime p → p ∣ n → p ≡ 1 [MOD b])
    (d : ℕ) (hdn : d ∣ n) : d ≡ 1 [MOD b] := by
  by_cases hn : n = 0
  · have := prime 2 prime_two <| hn ▸ dvd_zero _
    rw [ModEq.comm, modEq_iff_dvd' (by lia), dvd_one] at this
    exact this ▸ modEq_one
  have hd : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hdn; lia
  rw [← prod_factorization_pow_eq_self hd, Finsupp.prod,
    ← Finset.prod_const_one (s := d.factorization.support)]
  refine Nat.ModEq.prod fun p hp ↦ ?_
  rw [support_factorization, mem_primeFactors] at hp
  exact ((prime p hp.1 (hp.2.1.trans hdn)).pow _).trans <| by simp; rfl

public theorem Nat.add_sq_eq_dist_sq_add_four_mul (c d : ℕ) :
    (c + d) ^ 2 = (max c d - min c d) ^ 2 + 4 * (c * d) := by
  wlog h : c ≤ d
  · rw [add_comm, max_comm, min_comm, mul_comm c d]; exact this d c (by order)
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp h
  rw [max_eq_right h, min_eq_left h, Nat.add_sub_cancel_left]
  ring

@[simp] public lemma Nat.ldiff_zero_left {b : ℕ} : Nat.ldiff 0 b = 0 :=
  Nat.eq_of_testBit_eq (by simp)

@[simp] public lemma Nat.ldiff_zero_right {b : ℕ} : Nat.ldiff b 0 = b :=
  Nat.eq_of_testBit_eq (by simp)

/-- Disjoint OR equals ADD, for `Nat`; hence subtracting a submask acts as bitwise `ldiff`. -/
public theorem Nat.and_add_ldiff {a b : ℕ} : (a &&& b) + a.ldiff b = a := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit ba a' ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b' _ => grind [Nat.land_bit, Nat.ldiff_bit, Nat.bit_val, cases Bool]

public theorem Nat.sub_and_eq_ldiff {a b : ℕ} : a - (a &&& b) = a.ldiff b := by
  grind [Nat.and_add_ldiff]

/-- A prime other than `2` and `3` is 1 or 5 modulo 6. -/
public theorem Nat.Prime.mod_six_eq_one_or_five {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h₂ : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left (by lia))
  have h₃ : p % 3 ≠ 0 := by
    rw [ne_eq, ← Nat.dvd_iff_mod_eq_zero, Nat.dvd_prime_two_le hp (by lia)]
    lia
  lia

/-- A natural number is coprime to 6 exactly when it is 1 or 5 modulo 6. -/
@[grind =]
public theorem Nat.coprime_six_iff {m : ℕ} : m.Coprime 6 ↔ m % 6 = 1 ∨ m % 6 = 5 := by
  have : ∀ t < 6, t.gcd 6 = 1 ↔ t % 6 = 1 ∨ t % 6 = 5 := by decide
  simpa using this (m % 6) (Nat.mod_lt _ (by simp))

public alias ⟨Nat.Coprime.mod_six_eq_one_or_five, _⟩ := Nat.coprime_six_iff
attribute [grind .] Nat.Coprime.mod_six_eq_one_or_five

/-- A prime other than `2` and `3` is coprime to 6. -/
public theorem Nat.Prime.coprime_six {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) :
    p.Coprime 6 :=
  Nat.coprime_six_iff.2 (hp.mod_six_eq_one_or_five hp₂ hp₃)

/-- A comparison of naturals scrutinised by `Bool.rec`, in `if` form. -/
public theorem Nat.bool_rec_beq_eq {α : Sort*} {a b : ℕ} {x y : α} :
    (a.beq b).rec x y = if a = b then y else x := by
  cases h : a.beq b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]

/-- An order test of naturals scrutinised by `Bool.rec`, in `if` form. -/
public theorem Nat.bool_rec_ble_eq {α : Sort*} {a b : ℕ} {x y : α} :
    (a.ble b).rec x y = if a ≤ b then y else x := by
  cases h : a.ble b
  · refine (ite_eq_right fun hle ↦ ?_).symm
    rw [Nat.ble_eq_true_of_le hle] at h
    exact Bool.noConfusion h
  · rw [ite_eq_left (Nat.le_of_ble_eq_true h)]

/-- A set position read as a shift and a remainder. -/
public theorem Nat.testBit_iff_shiftRight_mod_two {v t : ℕ} : v.testBit t ↔ (v >>> t) % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

/-- Masking a window and shifting it down reads the window in place. -/
public theorem Nat.land_shiftLeft_shiftRight {v m s : ℕ} :
    (v &&& (m <<< s)) >>> s = (v >>> s) &&& m := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]

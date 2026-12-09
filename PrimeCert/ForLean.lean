/-
Copyright (c) 2022 Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bhavik Mehta
-/
module

import Mathlib.Data.Nat.Bitwise

/-! # Lemmas destined for Lean core

Definitional `@[simp]` normalisations rewriting the raw `Nat` functions `.mod` and `.div` to
their `%` and `/` notation, and facts about `Nat` comparisons, bits and masks that mention nothing
of this project. Collected as candidates for upstreaming to Lean core.
-/

@[simp] public theorem Nat.mod_eq_mod {a b : Nat} : a.mod b = a % b := rfl
@[simp] public theorem Nat.div_eq_div {a b : Nat} : a.div b = a / b := rfl

/-- A comparison of naturals scrutinised by `Bool.rec`, in `if` form. -/
public theorem bool_rec_beq_eq {α : Sort*} {a b : ℕ} {x y : α} :
    (a.beq b).rec x y = if a = b then y else x := by
  cases h : a.beq b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]

/-- An order test of naturals scrutinised by `Bool.rec`, in `if` form. -/
public theorem bool_rec_ble_eq {α : Sort*} {a b : ℕ} {x y : α} :
    (a.ble b).rec x y = if a ≤ b then y else x := by
  cases h : a.ble b
  · refine (ite_eq_right fun hle ↦ ?_).symm
    rw [Nat.ble_eq_true_of_le hle] at h
    exact Bool.noConfusion h
  · rw [ite_eq_left (Nat.le_of_ble_eq_true h)]

/-- A set position read as a shift and a remainder. -/
public theorem testBit_iff_shiftRight_mod_two {v t : ℕ} : v.testBit t ↔ (v >>> t) % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp

/-- Masking a window and shifting it down reads the window in place. -/
public theorem land_shiftLeft_shiftRight {v m s : ℕ} :
    (v &&& (m <<< s)) >>> s = (v >>> s) &&& m := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  simp [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft]

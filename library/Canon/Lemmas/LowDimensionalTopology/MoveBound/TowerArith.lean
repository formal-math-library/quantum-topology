/-
Arithmetic of towers of exponentials.
-/
import Canon.Diagram.MoveBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arithmetic of the iterated exponential

Upper bounds that are obtained in several steps (numbers of simplices, of moves, of crossings, of
classes of diagrams) are absorbed by a few more levels of a tower of exponentials.  This file
holds the inequalities used for that.

## Main results

* `LowDimensionalTopology.iteratedExp_add`: towers compose.
* `LowDimensionalTopology.iteratedExp_le_iteratedExp`: monotonicity in height and argument.
* `LowDimensionalTopology.iteratedExp_mul_le`, `LowDimensionalTopology.iteratedExp_pow_le`: a product or a power of
  two towers lies below a tower one or two levels higher.
-/

namespace LowDimensionalTopology

open Diagram

/-- A tower of height zero is its argument. -/
@[simp]
theorem iteratedExp_zero (x : ℕ) : iteratedExp 0 x = x :=
  rfl

/-- A tower one level higher is a power of two with the tower as exponent. -/
theorem iteratedExp_succ (k x : ℕ) : iteratedExp (k + 1) x = 2 ^ iteratedExp k x :=
  Function.iterate_succ_apply' _ _ _

/-- Towers compose: heights add. -/
theorem iteratedExp_add (j k x : ℕ) :
    iteratedExp (j + k) x = iteratedExp j (iteratedExp k x) :=
  Function.iterate_add_apply _ _ _ _

/-- A tower is monotone in its argument. -/
theorem iteratedExp_mono_right (k : ℕ) {x y : ℕ} (h : x ≤ y) :
    iteratedExp k x ≤ iteratedExp k y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [iteratedExp_succ, iteratedExp_succ]
    exact Nat.pow_le_pow_right (by norm_num) ih

/-- A tower dominates its argument. -/
theorem self_le_iteratedExp (k x : ℕ) : x ≤ iteratedExp k x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedExp_succ]
    exact ih.trans Nat.lt_two_pow_self.le

/-- A tower is monotone in height and argument. -/
theorem iteratedExp_le_iteratedExp {j k x y : ℕ} (hjk : j ≤ k) (hxy : x ≤ y) :
    iteratedExp j x ≤ iteratedExp k y := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [iteratedExp_add]
  exact iteratedExp_mono_right j (hxy.trans (self_le_iteratedExp d y))

/-- A tower of positive height is at least twice its lower neighbour. -/
theorem two_mul_iteratedExp_le (k : ℕ) {x : ℕ} (hx : 0 < x) :
    2 * iteratedExp k x ≤ iteratedExp (k + 1) x := by
  have hpos : 0 < iteratedExp k x := hx.trans_le (self_le_iteratedExp k x)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
  rw [iteratedExp_succ, hm, zero_add, pow_succ]
  have := (Nat.lt_two_pow_self : m < 2 ^ m)
  omega

/-- A product of two numbers below towers lies below a tower two levels higher. -/
theorem iteratedExp_mul_le {k x a b : ℕ} (hx : 0 < x) (ha : a ≤ iteratedExp k x)
    (hb : b ≤ iteratedExp k x) : a * b ≤ iteratedExp (k + 2) x :=
  calc a * b ≤ 2 ^ a * 2 ^ b :=
        Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm
    _ ≤ 2 ^ iteratedExp (k + 1) x :=
        Nat.pow_le_pow_right (by norm_num) ((by omega : a + b ≤ 2 * iteratedExp k x).trans
          (two_mul_iteratedExp_le k hx))
    _ = iteratedExp (k + 2) x := (iteratedExp_succ _ _).symm

/-- A power with base and exponent below towers lies below a tower three levels higher. -/
theorem iteratedExp_pow_le {k x a b : ℕ} (hx : 0 < x) (ha : a ≤ iteratedExp k x)
    (hb : b ≤ iteratedExp k x) : a ^ b ≤ iteratedExp (k + 3) x :=
  calc a ^ b ≤ (2 ^ a) ^ b := Nat.pow_le_pow_left Nat.lt_two_pow_self.le b
    _ = 2 ^ (a * b) := (pow_mul 2 a b).symm
    _ ≤ 2 ^ iteratedExp (k + 2) x :=
        Nat.pow_le_pow_right (by norm_num) (iteratedExp_mul_le hx ha hb)
    _ = iteratedExp (k + 3) x := (iteratedExp_succ _ _).symm

/-- A linear expression in a tower is absorbed by the tower as soon as the coefficients are below
it, at the cost of three levels. -/
theorem iteratedExp_linear_le {k x a b c : ℕ} (hx : 0 < x) (ha : a ≤ iteratedExp k x)
    (hb : b ≤ iteratedExp k x) (hc : c ≤ iteratedExp k x) :
    a * b + c ≤ iteratedExp (k + 3) x := by
  have h₁ : a * b ≤ iteratedExp (k + 2) x := iteratedExp_mul_le hx ha hb
  have h₂ : c ≤ iteratedExp (k + 2) x :=
    hc.trans (iteratedExp_le_iteratedExp (Nat.le_add_right k 2) le_rfl)
  have h₃ : 2 * iteratedExp (k + 2) x ≤ iteratedExp (k + 3) x := two_mul_iteratedExp_le (k + 2) hx
  omega

end LowDimensionalTopology

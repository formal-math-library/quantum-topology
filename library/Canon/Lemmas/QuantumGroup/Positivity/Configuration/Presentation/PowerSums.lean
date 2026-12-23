/-
Products of linear series with the same power sums.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Products `∏ (1 + x t)` from the power sums of the `x`

In an algebra over the reals the series `∏ (1 + x t)` is determined by the power sums of the `x`:
its derivative is itself times `∑ x / (1 + x t)`.

* `HodgeRiemann.prod_one_add_eq_of_sum_pow_eq`: the statement.
-/

open Finset PowerSeries

namespace HodgeRiemann

variable {R : Type*} [CommRing R]

/-- The series whose coefficients are the signed power sums. -/
noncomputable def powerSumSeries {α : Type*} (s : Finset α) (x : α → R) : PowerSeries R :=
  mk fun n => (-1) ^ n * ∑ a ∈ s, x a ^ (n + 1)

theorem one_add_mul_powerSumSeries_singleton {α : Type*} (a : α) (x : α → R) :
    (1 + C (x a) * X) * powerSumSeries {a} x = C (x a) := by
  ext n
  cases n with
  | zero => simp [powerSumSeries]
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, coeff_C_mul, coeff_succ_X_mul, coeff_C,
      if_neg n.succ_ne_zero]
    simp only [powerSumSeries, coeff_mk, sum_singleton]
    ring

theorem derivative_prod_one_add {α : Type*} (s : Finset α) (x : α → R) :
    d⁄dX R (∏ a ∈ s, (1 + C (x a) * X)) =
      (∏ a ∈ s, (1 + C (x a) * X)) * powerSumSeries s x := by
  classical
  induction s using Finset.induction with
  | empty => ext n; simp [powerSumSeries]
  | insert a s ha ih =>
    have hs : powerSumSeries (insert a s) x = powerSumSeries {a} x + powerSumSeries s x := by
      ext n
      simp [powerSumSeries, sum_insert ha, mul_add]
    rw [prod_insert ha, Derivation.leibniz, ih, hs, mul_add, map_add,
      Derivation.map_one_eq_zero, zero_add, Derivation.leibniz, derivative_C, derivative_X,
      smul_zero, add_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
    rw [mul_right_comm _ (∏ b ∈ s, (1 + C (x b) * X)) (powerSumSeries {a} x),
      one_add_mul_powerSumSeries_singleton]
    ring

/-- Families with the same power sums have the same product `∏ (1 + x t)`. -/
theorem prod_one_add_eq_of_sum_pow_eq [Algebra ℝ R] {α β : Type*} (s : Finset α) (x : α → R)
    (t : Finset β) (y : β → R) (h : ∀ k, 0 < k → ∑ a ∈ s, x a ^ k = ∑ b ∈ t, y b ^ k) :
    ∏ a ∈ s, (1 + C (x a) * X) = ∏ b ∈ t, (1 + C (y b) * X) := by
  have hS : powerSumSeries s x = powerSumSeries t y := by
    ext n
    simp only [powerSumSeries, coeff_mk, h (n + 1) n.succ_pos]
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      simp only [coeff_zero_eq_constantCoeff_apply, map_prod, map_add, map_mul, map_one,
        constantCoeff_X, mul_zero, add_zero, prod_const_one]
    | succ n =>
      have key : coeff n (d⁄dX R (∏ a ∈ s, (1 + C (x a) * X))) =
          coeff n (d⁄dX R (∏ b ∈ t, (1 + C (y b) * X))) := by
        rw [derivative_prod_one_add, derivative_prod_one_add, hS, coeff_mul, coeff_mul]
        refine sum_congr rfl fun p hp => ?_
        rw [ih p.1 (by have := Finset.mem_antidiagonal.1 hp; omega)]
      rw [coeff_derivative, coeff_derivative] at key
      refine (IsUnit.mul_left_inj ?_).1 key
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      simpa using (hn.isUnit.map (algebraMap ℝ R))

end HodgeRiemann

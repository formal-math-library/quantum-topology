import Canon.AlgebraicGeometry.WeilConjectures.Weight
import Mathlib.Tactic.ComputeDegree

/-!
# Weil numbers of degree two

## Main results

* `WebsterWilliamson.isWeilNumber_of_sq_add_eq`: the eigenvalues of the Frobenius endomorphism of an
  elliptic curve are Weil numbers of weight one.
-/

open Polynomial

namespace WebsterWilliamson

/-- A root of the polynomial `X ^ 2 - t * X + q` is a Weil number of weight one, if the discriminant
is not positive. -/
theorem isWeilNumber_of_sq_add_eq {K : Type*} [Field K] [CharZero K] {α : K} {q : ℕ} {t : ℤ}
    (hα : α ^ 2 + q = t * α) (ht : t ^ 2 ≤ 4 * q) : IsWeilNumber q 1 α := by
  have hm : (X ^ 2 - (t : ℚ[X]) * X + (q : ℚ[X])).Monic := by monicity!
  have h : aeval α (X ^ 2 - (t : ℚ[X]) * X + (q : ℚ[X])) = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_intCast, map_natCast]
    linear_combination hα
  refine ⟨⟨_, hm.ne_zero, h⟩, fun β hβ ↦ ?_⟩
  have hβ' := aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly.dvd ℚ α h) hβ
  simp only [map_sub, map_add, map_mul, map_pow, aeval_X, map_intCast, map_natCast] at hβ'
  have hre := congrArg Complex.re hβ'
  have him := congrArg Complex.im hβ'
  simp [sq] at hre him
  have hβt : 2 * β.re = t := by
    by_cases hy : β.im = 0
    · have : (t : ℝ) ^ 2 ≤ 4 * q := by exact_mod_cast ht
      rw [hy] at hre
      nlinarith [sq_nonneg (2 * β.re - t)]
    · exact mul_right_cancel₀ hy (by linear_combination him)
  have hn : ‖β‖ ^ 2 = q := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    linear_combination β.re * hβt - hre
  rw [← hn, ← Real.rpow_natCast_mul (norm_nonneg β)]
  norm_num

end WebsterWilliamson

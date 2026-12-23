import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Log

/-!
# The logarithm of a power series
-/

namespace Canon.FiniteType

open PowerSeries

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- For a series with constant term `1`, `f · (log f)' = f'`. -/
theorem mul_derivative_logOf {f : A⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX A (logOf f) = d⁄dX A f := by
  have hsub : HasSubst (f - 1) := HasSubst.of_constantCoeff_zero' (by simp [hf])
  have hgeo : (1 + X) * d⁄dX A (log A) = 1 := by
    rw [deriv_log, add_mul, one_mul]
    ext (_ | n) <;> simp [pow_succ]
  have h := congrArg (subst (f - 1)) hgeo
  rw [subst_mul hsub, subst_add hsub, subst_X hsub, ← coe_substAlgHom hsub, map_one,
    coe_substAlgHom hsub, add_sub_cancel] at h
  rw [logOf_eq, derivative_subst hsub, ← mul_assoc, h]
  simp

/-- If a series begins `1 + 0·x`, then it and its logarithm have the same coefficient at `x²`. -/
theorem coeff_two_logOf {f : ℚ⟦X⟧} (hf : constantCoeff f = 1)
    (h1 : coeff 1 f = 0) : coeff 2 (logOf f) = coeff 2 f := by
  have h := congrArg (coeff 1) (mul_derivative_logOf hf)
  have hanti : Finset.HasAntidiagonal.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [coeff_mul, hanti, Finset.sum_pair (by decide)] at h
  simp [h1, hf, coeff_derivative] at h
  linarith

/-- The coefficient of `xⁿ` in `log f` uses only the first `n` terms of the logarithmic series. -/
theorem coeff_logOf_eq_sum {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) (n : ℕ) :
    coeff n (logOf f) =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k + 1) / k * coeff n ((f - 1) ^ k) := by
  rw [logOf_eq, coeff_subst' (HasSubst.of_constantCoeff_zero' (by simp [hf])),
    finsum_eq_sum_of_support_subset _ (s := Finset.Icc 1 n)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [coeff_log, if_neg (by rw [Finset.mem_Icc] at hk; omega), smul_eq_mul,
      Algebra.algebraMap_self, RingHom.id_apply]
  · intro k hk
    simp only [Function.mem_support, coeff_log, smul_eq_mul] at hk
    simp only [Finset.coe_Icc, Set.mem_Icc]
    by_contra hcon
    refine hk ?_
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · simp
    · refine mul_eq_zero_of_right _ (X_pow_dvd_iff.1 (pow_dvd_pow_of_dvd ?_ k) n (by omega))
      exact X_dvd_iff.2 (by simp [hf])

end Canon.FiniteType

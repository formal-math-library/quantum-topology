/-
Scalar R-matrices.
-/
import Canon.Lemmas.StableMappingClass.CohFT.OddExp
import Canon.Lemmas.StableMappingClass.CohFT.RMatrix

/-!
# Scalar `R`-matrices

A scalar `R`-matrix `exp (∑ a_k z^k)` has the inverse `exp (-∑ a_k z^k)`, which gives its
translation vector.

## Main results

* `StableMappingClass.Recon.translationCoeff_scalar`: its translation vector.
-/

open PowerSeries

noncomputable section

namespace StableMappingClass.Recon

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {η : LinearMap.BilinForm ℂ V} {a : ℕ → ℂ}

/-- The exponentials of a series and of its negative are inverse. -/
theorem exp_subst_neg_mul (h0 : a 0 = 0) :
    (exp ℂ).subst (-mk a) * (exp ℂ).subst (mk a) = 1 := by
  have hc : constantCoeff (mk a) = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk, h0]
  have hc' : constantCoeff (-mk a) = 0 := by rw [map_neg, hc, neg_zero]
  refine eq_one_of_derivative_eq_zero ?_ ?_
  · rw [Derivation.leibniz, derivative_subst (HasSubst.of_constantCoeff_zero' hc),
      derivative_subst (HasSubst.of_constantCoeff_zero' hc'), derivative_exp, map_neg,
      smul_eq_mul, smul_eq_mul]
    ring
  · rw [map_mul, constantCoeff_exp_subst hc, constantCoeff_exp_subst hc', mul_one]

/-- **The translation vector of a scalar `R`-matrix.** -/
theorem translationCoeff_scalar (R : RMatrix η) (h0 : a 0 = 0)
    (hR : R.series = PowerSeries.map (algebraMap ℂ (Module.End ℂ V)) ((exp ℂ).subst (mk a)))
    (one : V) (k : ℕ) :
    R.translationCoeff one k = coeff k (X * (1 - (exp ℂ).subst (-mk a))) • one := by
  have hinv : ∀ j, R.invCoeff j =
      algebraMap ℂ (Module.End ℂ V) (coeff j ((exp ℂ).subst (-mk a))) := fun j => by
    have h1 : R.series * invOfUnit R.series 1 = 1 :=
      mul_invOfUnit _ 1 (by rw [R.constantCoeff_series, Units.val_one])
    have h2 : PowerSeries.map (algebraMap ℂ (Module.End ℂ V)) ((exp ℂ).subst (-mk a)) *
        R.series = 1 := by
      rw [hR, ← map_mul, exp_subst_neg_mul h0, map_one]
    rw [RMatrix.invCoeff, ← left_inv_eq_right_inv h2 h1, coeff_map]
  rcases k with _ | k
  · simp [RMatrix.translationCoeff]
  · rw [RMatrix.translationCoeff, coeff_succ_X_mul, map_sub, coeff_one, hinv,
      Module.algebraMap_end_apply, sub_smul]
    split_ifs <;> simp

end StableMappingClass.Recon

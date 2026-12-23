import Canon.Other.Proofs.Lemmas.FiniteType.PositiveTriple
import Canon.Other.Proofs.Manifold.Surgery.Charge
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The sense of the positive meridians of a tube

The coordinates of a tube with the discs run in the sense `ε` keep the orientation of space only
when `ε` is the sign of the tube.

## Main results

* `Canon.tubeSign_eq_of_det_pos`
-/

noncomputable section

open scoped Real

namespace Canon

/-- When the coordinates of a tube with the discs run in the sense `ε` keep the orientation of
space at the parameter `0`, the sense is the sign of the tube. -/
theorem tubeSign_eq_of_det_pos {τ : ℝ × ℂ → (EuclideanSpace ℝ (Fin 3))}
    (hτ : DifferentiableAt ℝ τ (0, 0)) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hdet : 0 < LinearMap.det (fderiv ℝ (fun x : (EuclideanSpace ℝ (Fin 3)) =>
      τ (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩)) 0).toLinearMap) :
    tubeSign τ = ε := by
  set c : (EuclideanSpace ℝ (Fin 3)) → ℝ × ℂ := fun x =>
      (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩) with hc
  have hproj : ∀ k : Fin 3, HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 3)) => y k)
      (EuclideanSpace.proj k : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ) 0 :=
    fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hd : HasFDerivAt c
      (((2 * π)⁻¹ • (EuclideanSpace.proj 2 : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)).prod
        ((EuclideanSpace.proj 0 : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).smulRight (1 : ℂ) +
          (ε • (EuclideanSpace.proj 1 : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)).smulRight Complex.I))
              0 := by
    refine ((((hproj 2).arctan).mul_const (2 * π)⁻¹).congr_fderiv (by simp)).prodMk
      (((hproj 0).smul_const (1 : ℂ)).fun_add
        (((hproj 1).const_mul ε).smul_const Complex.I)) |>.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y => Prod.ext (div_eq_mul_inv _ _) ?_)
    apply Complex.ext <;> simp [c]
  have hc0 : c 0 = (0, 0) := by simp [c, Complex.ext_iff]
  have hdτ : DifferentiableAt ℝ τ (c 0) := hc0.symm ▸ hτ
  have hcomp := (hdτ.hasFDerivAt.comp 0 hd).fderiv
  rw [show (fun x : (EuclideanSpace ℝ (Fin 3)) => τ (Real.arctan (x 2) / (2 * π), ⟨x 0, ε * x 1⟩))
      = τ ∘ c from rfl,
    hcomp, hc0] at hdet
  set D := fderiv ℝ τ ((0, 0) : ℝ × ℂ)
  set A := ((2 * π)⁻¹ • (EuclideanSpace.proj 2 : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)).prod
    ((EuclideanSpace.proj 0 : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ).smulRight (1 : ℂ) +
      (ε • (EuclideanSpace.proj 1 : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ)).smulRight Complex.I)
  have k : ∀ j, (D.comp A).toLinearMap (EuclideanSpace.single j 1) =
      ![D (0, 1), ε • D (0, Complex.I), (2 * π)⁻¹ • D (1, 0)] j := fun j => by
    rw [← D.map_smul, ← D.map_smul]
    fin_cases j <;> exact congrArg D (by simp [A])
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    at hdet
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, k] at hdet
  simp at hdet
  rw [tubeSign, tripleProduct, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  have hπ : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  rcases hε with rfl | rfl <;> simp at hdet
  · refine Real.sign_of_pos (pos_of_mul_pos_right (a := (2 * π)⁻¹) ?_ hπ)
    rw [mul_inv]
    linarith
  · refine Real.sign_of_neg (neg_of_mul_neg_right (a := (2 * π)⁻¹) ?_ hπ)
    rw [mul_inv]
    linarith

end Canon

end

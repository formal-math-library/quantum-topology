/-
Derivatives as linear functions of the tangent vector.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Derivative
import Canon.Lemmas.SeibergWitten.VortexSurface.SlowRegion

/-!
# Derivatives as linear functions of the tangent vector

The tangent vectors of the product of a line with a framed three-manifold are quaternions. The
derivative of a function on the product is linear in them, and it is bounded by the derivatives
along the units.

## Main results

* `SeibergWitten.VortexSurface.pathDerivHom`: the derivative as a linear map.
* `SeibergWitten.VortexSurface.norm_sum_inner_smul_le`: the length of a vector with given
  components.
* `SeibergWitten.VortexSurface.pathDeriv_betaPart_eq_sum`: derivatives along planes.
-/

open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The length of a vector with given components. -/
theorem norm_sum_inner_smul_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (x : Fin 4 → W)
    (h : ℍ[ℝ]) : ‖∑ k, ⟪unit k, h⟫ • x k‖ ≤ √(∑ k, ‖x k‖ ^ 2) * ‖h‖ := by
  have h1 : ∑ k, |⟪unit k, h⟫| ^ 2 = ‖h‖ ^ 2 := by
    simpa only [unitBasis_apply, Real.norm_eq_abs] using unitBasis.sum_sq_norm_inner_right h
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_comm]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans_eq ?_
  rw [h1, Real.sqrt_sq (norm_nonneg h), mul_comm]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {W : Type*} [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The derivative as a linear function of the tangent vector. -/
def pathDerivHom (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (f : ℝ → Y → W) (t : ℝ) (y : Y) :
    ℍ[ℝ] →ₗ[ℝ] W where
  toFun := pathDeriv e f t y
  map_add' a b := by
    simp only [pathDeriv, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
      Quaternion.imK_add, add_smul]
    abel
  map_smul' c a := by simp [pathDeriv, mul_smul, smul_add]

/-- Its values are the derivatives. -/
theorem pathDerivHom_apply (f : ℝ → Y → W) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    pathDerivHom e f t y h = pathDeriv e f t y h := rfl

/-- The vector fields that span the planes. -/
def planeField (v m : ℝ → Y → Fin 3 → ℝ) (k : Fin 4) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  betaPart (v t y) (m t y) (unit k)

/-- Derivatives along planes. -/
theorem pathDeriv_betaPart_eq_sum (f : ℝ → Y → W) (v m : ℝ → Y → Fin 3 → ℝ) (t : ℝ) (y : Y)
    (h : ℍ[ℝ]) : pathDeriv e f t y (betaPart (v t y) (m t y) h) =
      ∑ k, ⟪unit k, h⟫ • planeDeriv e v m f k t y := by
  have h1 : betaPart (v t y) (m t y) h = ∑ k, ⟪unit k, h⟫ • planeField v m k t y := by
    conv_lhs => rw [← sum_inner_unit_smul h]
    simp only [planeField, betaPart, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_comm]
  simp only [h1, ← pathDerivHom_apply, map_sum, map_smul]
  rfl

end SeibergWitten.VortexSurface

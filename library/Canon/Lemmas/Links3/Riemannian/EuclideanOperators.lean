/-
Scalar curvature and gradients on Euclidean and hyperbolic space as Riemannian manifolds.
-/
import Canon.Lemmas.Links3.Riemannian.FlatMetric
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Lemmas.Links3.Riemannian.WarpedRicci
import Canon.Published3.Riemannian.LaplaceBeltrami

/-!
# Euclidean and hyperbolic space as Riemannian manifolds

* `Published3.EuclideanOperators.gradientNormSqAt_const`: a constant function on a Riemannian
  manifold has `|∇f|² = 0`.
* `Published3.EuclideanOperators.scalarCurvatureAt_flat`: Euclidean space has scalar curvature `0`.
* `Published3.EuclideanOperators.scalarCurvatureAt_hyperbolic`: hyperbolic three-space has scalar
  curvature `-6`.
* `Published3.EuclideanOperators.laplaceBeltrami_const`: the Laplacian of a constant function.
* `Published3.EuclideanOperators.laplaceBeltrami_flat`: the Laplacian on Euclidean space.
* `Published3.EuclideanOperators.laplaceBeltrami_const_add_sq`: the function `c + x²` on the line.
* `Published3.EuclideanOperators.gradientNormSqAt_gaussian`: the potential `|x|² / (4τ)` has
  `|∇f|² = |x|² / (4τ²)`.
-/

open Bundle
open scoped Manifold ContDiff
open Riemannian (flatMetric)

namespace Published3.EuclideanOperators

variable {n : ℕ}

section Constant

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (c : ℝ) (x : M)

/-- The gradient of a constant function has norm zero. -/
theorem gradientNormSqAt_const : Riemannian.gradientNormSqAt g (fun _ => c) x = 0 := by
  have h : fderiv ℝ ((fun _ : M => c) ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) = 0 := fderiv_const_apply c
  rw [Riemannian.gradientNormSqAt, h, zero_apply]

/-- The Laplacian of a constant function vanishes. -/
theorem laplaceBeltrami_const : Riemannian.laplaceBeltrami g (fun _ => c) x = 0 :=
  Riemannian.FlatMetric.laplacian_const _ c _

end Constant

/-- Euclidean space has scalar curvature zero. -/
theorem scalarCurvatureAt_flat (x : EuclideanSpace ℝ (Fin n)) :
    Riemannian.scalarCurvatureAt (flatMetric (EuclideanSpace ℝ (Fin n))) x = 0 := by
  rw [Riemannian.scalarCurvatureAt, IdentityChart.chartMetric_chartAt
    (E := EuclideanSpace ℝ (Fin n)) (flatMetric (EuclideanSpace ℝ (Fin n))).inner]
  exact Riemannian.FlatMetric.scalarCurvature_eq_zero _ _

/-- On Euclidean space the Laplace–Beltrami operator is the Laplacian in the coordinates. -/
theorem laplaceBeltrami_flat (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Riemannian.laplaceBeltrami (flatMetric (EuclideanSpace ℝ (Fin n))) f x =
      Riemannian.laplacian (fun _ => innerSL ℝ) f x := by
  rw [Riemannian.laplaceBeltrami, IdentityChart.chartMetric_chartAt
    (E := EuclideanSpace ℝ (Fin n)) (flatMetric (EuclideanSpace ℝ (Fin n))).inner, chartAt_self_eq]
  rfl

/-- On the Euclidean line the function `c + x²` has the Laplacian `2`. -/
theorem laplaceBeltrami_const_add_sq (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    Riemannian.laplaceBeltrami (flatMetric (EuclideanSpace ℝ (Fin 1))) (fun z => c + z 0 ^ 2) x =
      2 := by
  have h : deriv (fun r : ℝ => c + r ^ 2) = fun r => 2 * r := by
    ext r
    simp
  rw [laplaceBeltrami_flat, Riemannian.FlatMetric.laplacian_coord (φ := fun r => c + r ^ 2)
    (by fun_prop), h, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]

/-- The Gaussian potential `|x|² / (4τ)` on Euclidean space has `|∇f|² = |x|² / (4τ²)`. -/
theorem gradientNormSqAt_gaussian (τ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Riemannian.gradientNormSqAt (flatMetric (EuclideanSpace ℝ (Fin n)))
      (fun z => ‖z‖ ^ 2 / (4 * τ)) x = ‖x‖ ^ 2 / (4 * τ ^ 2) := by
  rw [Riemannian.gradientNormSqAt, IdentityChart.chartMetric_chartAt
    (E := EuclideanSpace ℝ (Fin n)) (flatMetric (EuclideanSpace ℝ (Fin n))).inner, chartAt_self_eq]
  have h1 : fderiv ℝ ((fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / (4 * τ)) ∘
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n))).symm)
      (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) x) = (2 * τ)⁻¹ • innerSL ℝ x :=
    congrFun (Riemannian.FlatMetric.fderiv_gaussian τ) x
  rw [h1]
  refine (congrArg _ (Riemannian.FlatMetric.gradient_gaussian τ x)).trans ?_
  simp
  field_simp
  ring

/-- Hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` has scalar curvature `-6`. -/
theorem scalarCurvatureAt_hyperbolic (x : EuclideanSpace ℝ (Fin 3)) :
    Riemannian.scalarCurvatureAt _root_.Riemannian.hyperbolicMetric x = -6 := by
  rw [Riemannian.scalarCurvatureAt, IdentityChart.chartMetric_chartAt
    (E := EuclideanSpace ℝ (Fin 3)) _root_.Riemannian.hyperbolicMetric.inner, chartAt_self_eq]
  change Riemannian.scalarCurvature (_root_.Riemannian.warpedMetric Real.exp Real.exp) x = -6
  have h := fun v w => Riemannian.Warped.ricci_eq (y := x) (v := v) (w := w)
    Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt (Real.exp_ne_zero _)
    (Real.exp_ne_zero _)
  simp only [Riemannian.scalarCurvature, Riemannian.ricciEndomorphism, h,
    _root_.Riemannian.inverse_warpedMetric (Real.exp_ne_zero _) (Real.exp_ne_zero _)]
  simp [_root_.Riemannian.warpedInverse_apply, Fin.sum_univ_three]
  field_simp
  ring

end Published3.EuclideanOperators

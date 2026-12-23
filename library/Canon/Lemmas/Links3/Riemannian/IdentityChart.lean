/-
Metrics on a vector space read in the identity chart.
-/
import Canon.Lemmas.Riemannian.Warped
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# Metrics in the identity chart

* `Published3.IdentityChart.chartMetric_chartAt`: on a normed space the coordinate expression of a
  metric in the preferred chart at a point is the metric itself.
* `Published3.IdentityChart.laplacian_sq`: the Laplacian of `x²` on the Euclidean line is `2`.
* `Published3.IdentityChart.gradient_hyperbolic`: the gradient of the second coordinate of
  hyperbolic space `dr² + e^{2r} (dμ² + dλ²)`.
-/

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open scoped Manifold

namespace Published3.IdentityChart

/-- On a normed space the coordinate expression of a metric in the preferred chart at a point is the
metric itself. -/
theorem chartMetric_chartAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (x : E) : chartMetric (M := E) g (chartAt E x) = g := by
  funext y
  have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (OpenPartialHomeomorph.refl E).symm y =
      ContinuousLinearMap.id ℝ E := by
    rw [mfderiv_eq_fderiv]
    exact fderiv_id
  rw [chartAt_self_eq]
  unfold chartMetric
  simp only [h]
  rfl

/-- On the Euclidean line the function `x²` has the Laplacian `2`. -/
theorem laplacian_sq (y : EuclideanSpace ℝ (Fin 1)) :
    Riemannian.laplacian (fun _ => innerSL ℝ) (fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2) y =
      2 := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => z 0 ^ 2) = fun z => (2 * z 0) • p := by
    funext z
    have h : fderiv ℝ (fun x => p x ^ 2) z = (2 * p z) • p := by
      simpa using ((p.hasFDerivAt (x := z)).pow 2).fderiv
    exact h
  have h2 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => (2 * z 0) • p) y =
      ((2 : ℝ) • p).smulRight p :=
    (((p.hasFDerivAt (x := y)).const_mul 2).smul_const p).fderiv
  have h3 : (Matrix.of fun i j : Fin 1 => innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ))) = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [innerSL_apply_apply]
  simp [Riemannian.laplacian, h3, Riemannian.hessian, h1, h2, _root_.Riemannian.christoffel,
    _root_.Riemannian.christoffelLower, p]

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the coordinate `μ` has the gradient
`e^{-2r} ∂_μ`. -/
theorem gradient_hyperbolic (y : EuclideanSpace ℝ (Fin 3)) :
    Riemannian.gradient (_root_.Riemannian.warpedMetric Real.exp Real.exp)
      (fun z : EuclideanSpace ℝ (Fin 3) => z 1) y =
        (Real.exp (y 0) ^ 2)⁻¹ • EuclideanSpace.single 1 1 := by
  have hd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => z 1) y = _root_.Riemannian.coord 1 :=
    (_root_.Riemannian.coord 1).fderiv
  rw [Riemannian.gradient_eq_inverse, _root_.Riemannian.inverse_warpedMetric (Real.exp_ne_zero _)
    (Real.exp_ne_zero _), _root_.Riemannian.warpedInverse_apply, hd]
  ext i
  fin_cases i <;> simp

end Published3.IdentityChart

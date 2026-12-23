/-
The curvature and the Ricci tensor of the product of the hyperbolic plane and a line.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor
import Canon.Lemmas.Riemannian.WarpedExpCurvature
import Canon.Riemannian.Ricci

/-!
# The product of the hyperbolic plane and a line

The metric `dr² + e^{2r} dμ² + dλ²` on `ℝ³`, the case `f = exp`, `h = 1` of
`Riemannian.warpedMetric f h`: a metric that is neither flat nor of constant curvature, whose
coefficients depend on the point.
-/

namespace Published3.Riemannian.HyperbolicProduct

open scoped ContDiff
open _root_.Riemannian (IsMetricOn warpedMetric warpedMetric_apply curvature ricci)

set_option maxSynthPendingDepth 3 in
/-- The coefficients `1`, `e^{2r}`, `1` are those of a smooth metric on all of `ℝ³`. -/
theorem isMetricOn : IsMetricOn (warpedMetric Real.exp fun _ => 1) Set.univ where
  isOpen := isOpen_univ
  contDiffOn := by
    have hc : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0) ^ 2 :=
      ((_root_.Riemannian.coord 0).contDiff.exp).pow 2
    exact ((contDiff_const.add (hc.smul contDiff_const)).add contDiff_const).contDiffOn
  symm z u v := by
    simp only [warpedMetric_apply]
    ring
  pos z _ u hu := (_root_.Riemannian.warpedMetric_exp_one_pos_and_isVonNBounded z).1 u hu

/-- The curvature tensor is that of curvature `-1` in the directions `r`, `μ`. -/
theorem curvature_apply (y u v w t : EuclideanSpace ℝ (Fin 3)) :
    warpedMetric Real.exp (fun _ => 1) y
        (curvature (warpedMetric Real.exp fun _ => 1) y u v w) t =
      -(Real.exp (y 0) ^ 2 * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))) := by
  rw [_root_.Riemannian.warpedMetric_exp_curvature_apply contDiffAt_const one_ne_zero]
  simp [pow_two]

/-- The Ricci tensor is `-(dr² + e^{2r} dμ²)`. -/
theorem ricci_apply (y v w : EuclideanSpace ℝ (Fin 3)) :
    ricci (warpedMetric Real.exp fun _ => 1) y v w =
      -(v 0 * w 0 + Real.exp (y 0) ^ 2 * (v 1 * w 1)) := by
  have h : ∀ X : EuclideanSpace ℝ (Fin 3),
      X 0 = warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 0 1) ∧
      X 1 = (Real.exp (y 0) ^ 2)⁻¹ *
        warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 1 1) ∧
      X 2 = warpedMetric Real.exp (fun _ => 1) y X (EuclideanSpace.single 2 1) := fun X => by
    simp [warpedMetric_apply]
  rw [ricci, Fin.sum_univ_three, (h _).1, (h _).2.1, (h _).2.2]
  simp only [curvature_apply]
  simp

end Published3.Riemannian.HyperbolicProduct

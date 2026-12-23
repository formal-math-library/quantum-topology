/-
The scalar curvature of a metric of constant curvature.
-/
import Canon.Lemmas.Riemannian.ConstantCurvatureTensors
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# Scalar curvature in constant curvature

* `Published3.Riemannian.scalarCurvatureAt_of_hasConstantCurvature`: a metric of constant curvature
  `κ` in dimension `n` has the scalar curvature `n (n - 1) κ`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A metric of constant curvature `κ` has the scalar curvature `n (n - 1) κ`. -/
theorem scalarCurvatureAt_of_hasConstantCurvature
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)} {κ : ℝ}
    (h : _root_.Riemannian.HasConstantCurvature g κ) (x : M) :
    scalarCurvatureAt g x = n * (n - 1) * κ := by
  have hm := _root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x)
  set m := _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
    (chartAt (EuclideanSpace ℝ (Fin n)) x)
  set y := chartAt (EuclideanSpace ℝ (Fin n)) x x
  have hv (v : EuclideanSpace ℝ (Fin n)) : ricciEndomorphism m y v = ((n - 1) * κ) • v := by
    rw [ricciEndomorphism, ← (hm.isInvertible hy).inverse_apply_self (((n - 1) * κ) • v)]
    congr 1
    ext w
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w]
    simp [hm.ricci_eq hy (h.at_chartAt x), mul_comm]
  change scalarCurvature m y = _
  simp [scalarCurvature, hv]
  ring

end Published3.Riemannian

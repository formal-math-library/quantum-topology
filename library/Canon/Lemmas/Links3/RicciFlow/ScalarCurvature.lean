/-
The scalar curvature in index notation.
-/
import Canon.Lemmas.Riemannian.Surgery.Necks.ScalarCurvature
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# Scalar curvature in index notation

* `Published3.RicciFlow.scal_eq_scalarCurvatureAt`: the scalar curvature of a Riemannian manifold,
  written with the inverse of the metric tensor, is the trace of the Ricci endomorphism.
-/

open scoped Manifold ContDiff
open Bundle Riemannian.Coord

namespace Published3.RicciFlow

variable {n : ℕ}

/-- The trace of the Ricci endomorphism in index notation. -/
theorem scal_eq_scalarCurvature {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)}
    (hg : _root_.Riemannian.IsMetricOn g U) {y : Space n} (hy : y ∈ U) :
    scal g y = Riemannian.scalarCurvature g y := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [_root_.Riemannian.Surgery.apply_eq_sum_ginv hg hy
    (Riemannian.ricciEndomorphism g y (EuclideanSpace.single i 1)) i]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Riemannian.ricciEndomorphism, (hg.isInvertible hy).self_apply_inverse,
    ← _root_.Riemannian.Global.ricci_eq_ric]
  simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]

/-- The scalar curvature of a Riemannian manifold in index notation. -/
theorem scal_eq_scalarCurvatureAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)) (x : M) :
    _root_.Riemannian.Global.scal g x = Riemannian.scalarCurvatureAt g x :=
  scal_eq_scalarCurvature (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt (Space n) x).map_source (mem_chart_source _ x))

end Published3.RicciFlow

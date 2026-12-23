import Canon.Lemmas.Links3.Proofs.Riemannian.Coordinates
import Canon.Lemmas.Riemannian.Global.ChartFormula

/-!
# The scalar curvature of a Riemannian manifold

The scalar curvature `Riemannian.Global.scal` that the proofs about Ricci flow use is the official
one, `Published3.Riemannian.scalarCurvatureAt`. Both are computed in the preferred chart at a point.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Links

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- **Scalar curvature.** The two scalar curvatures of a Riemannian metric are equal at every
point. -/
theorem scal_eq_scalarCurvatureAt (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) (x : M) :
    Riemannian.Global.scal g x = Published3.Riemannian.scalarCurvatureAt g x :=
  Coordinates.scal_eq (_root_.Riemannian.isMetricOn_chartMetric g (chart_mem_atlas _ x))
    ((chartAt _ x).map_source (mem_chart_source _ x))

end Published3.Links

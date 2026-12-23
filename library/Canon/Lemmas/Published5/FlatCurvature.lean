/-
The curvature of the flat torus.
-/
import Canon.Lemmas.Geometry.SpaceForm.Metric
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Canon.Lemmas.Riemannian.Warped

/-!
# The flat torus has curvature zero

* `Published5.hasConstantCurvature_flatTorus`: the flat torus has constant curvature zero.
-/

open scoped Manifold ContDiff
open Riemannian

namespace Published5

/-- The flat torus has constant curvature zero. -/
theorem hasConstantCurvature_flatTorus (n : ℕ) :
    HasConstantCurvature (Manifold.FlatTorus.metric n) 0 :=
  HasConstantCurvature.of_comap_surjective (h := flatMetric (EuclideanSpace ℝ (Fin n)))
    (fun _ he _ hy _ _ huv => SpaceForm.sectionalCurvature_innerSL he hy huv)
    (Manifold.FlatTorus.contMDiff_proj ∞) Manifold.FlatTorus.proj_surjective fun x v w => by
      rw [Manifold.FlatTorus.mfderiv_proj]
      rfl

end Published5

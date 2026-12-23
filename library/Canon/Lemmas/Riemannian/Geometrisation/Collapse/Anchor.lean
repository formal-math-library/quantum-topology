/-
The anchors of collapse.
-/
import Canon.Lemmas.Riemannian.Geometrisation.AlmostGeometric

/-!
# Anchors of collapse

An anchor is a point `z` with a radius `s ≤ ε` whose ball has volume at least `w s³` and around
which, up to the distance `s / ε`, the curvature is at least `-(ε / s)²`.  The scale of collapse
comes with an anchor near every point, and the models are the limits at anchors.

* `Geometrisation.IsAnchor`: anchors.
-/

open Bundle Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace Geometrisation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]

/-- An anchor: a ball of radius `s ≤ ε` of volume at least `w s³` with curvature at least
`-(ε / s)²` on the ball of radius `s / ε`. -/
def IsAnchor (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)) (w ε : ℝ) (z : M) (s : ℝ) : Prop :=
  s ∈ Ioc 0 ε ∧ CurvatureMemOn g (Riemannian.ball g z (s / ε)) (Ici (-(ε / s) ^ 2)) ∧
    w * s ^ 3 ≤ (Riemannian.volumeMeasure g).real (Riemannian.ball g z s)

end Geometrisation

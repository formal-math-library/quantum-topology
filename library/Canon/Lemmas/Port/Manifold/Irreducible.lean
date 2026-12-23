import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Topology.Schoenflies
import Canon.Lemmas.Port.Topology.SphereConnectivity
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Irreducibility of space and of the 3-torus

A tame sphere in `ℝ³` bounds a ball by the generalised Schoenflies theorem. A tame sphere in a
manifold covered by `ℝ³` lifts to `ℝ³`, where the ball that it bounds is disjoint from all its
translates, provided no deck transformation carries a non-empty compact set into itself, so that it
projects to a ball. The 3-torus is an example.
-/

noncomputable section

open Set Metric Topology

namespace Port

theorem one_lt_rank_euclideanSpace_three : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Module.one_lt_rank_of_one_lt_finrank (by simp)

/-- The universal covering of the 3-torus by three-space. -/
def threeTorusProj (x : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × Circle :=
  ((Circle.exp (x 0), Circle.exp (x 1)), Circle.exp (x 2))

end Port

end

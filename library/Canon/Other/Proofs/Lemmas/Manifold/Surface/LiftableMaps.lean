import Canon.Other.Proofs.Lemmas.Manifold.ProjectivePlane
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Spaces whose maps to the circle and to the projective plane lift

Only maps that are constant off a compact set need lift, so that non-compact surfaces such as
the plane with its points at infinity removed qualify. This is what the classification of compact
surfaces without non-separating curves uses of simple connectivity.
-/

noncomputable section

open Set Metric Function Topology

namespace Canon

/-- Every map to the circle that is constant off a compact set lifts to the line, and every such
map to the projective plane lifts to the sphere. -/
structure HasLiftableMaps (S : Type*) [TopologicalSpace S] : Prop where
  exists_lift_circle : ∀ g : C(S, Circle), (∃ C, IsCompact C ∧ ∃ a, ∀ y ∉ C, g y = a) →
    ∃ G : C(S, ℝ), ∀ y, Circle.exp (G y) = g y
  exists_lift_projective : ∀ g : C(S, RealProjectivePlane),
    (∃ C, IsCompact C ∧ ∃ a, ∀ y ∉ C, g y = a) →
    ∃ G : C(S, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), ∀ y, RealProjectivePlane.mk (G y) = g y

/-- A simply connected, locally path-connected space has liftable maps. -/
theorem HasLiftableMaps.of_simplyConnected {S : Type*} [TopologicalSpace S]
    [SimplyConnectedSpace S] [LocallyPathConnectedSpace S] : HasLiftableMaps S := by
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  constructor
  · intro g _
    obtain ⟨G, ⟨-, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts g a _
      (Circle.exp_arg (g a))
    exact ⟨G, congrFun hG⟩
  · intro g _
    obtain ⟨e, he⟩ := RealProjectivePlane.surjective_mk (g a)
    obtain ⟨G, ⟨-, hG⟩, -⟩ :=
      RealProjectivePlane.isCoveringMap_mk.existsUnique_continuousMap_lifts g a e he
    exact ⟨G, congrFun hG⟩

end Canon

end

import Canon.Lemmas.Port.Manifold.Chartwise.SideExtension.HandleCutGlue
import Canon.Lemmas.Port.Manifold.Hierarchy.CompactSide
import Canon.Lemmas.Port.Manifold.Hierarchy.HandleWall
import Canon.Lemmas.Port.Topology.BallExhaustion.LiftWalls
import Canon.Lemmas.Port.Topology.BallExhaustion.Basic
import Canon.Lemmas.Port.Topology.UniversalCover
import Canon.Lemmas.Port.Notions.Manifold.Aspherical
import Canon.Lemmas.Port.Topology.CoveringLocallyCompact
import Canon.Lemmas.Port.Topology.CoveringSecondCountable
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Undoing a disc cut on universal covers

When the universal covers of the components of a side cut along a meridian disc are exhausted by
balls, so are those of the components of the side: the disc is a collared wall, its copies in a
universal cover are discs, and the pieces are components of the cut side.

## Main results

* `Port.Chartwise.IsHandleCut.isBallExhausted_universalCover`
-/

noncomputable section

open Set Metric Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Port

/-- A component of a component is a component. -/
theorem connectedComponentIn_inter_connectedComponentIn {X : Type*} [TopologicalSpace X]
    {A B : Set X} {x y : X} (hAB : A ⊆ B) (hy : y ∈ A) (hyx : y ∈ connectedComponentIn B x) :
    connectedComponentIn (A ∩ connectedComponentIn B x) y = connectedComponentIn A y := by
  refine (connectedComponentIn_mono y inter_subset_left).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hy)
      (subset_inter (connectedComponentIn_subset _ _) ?_))
  rw [connectedComponentIn_eq hyx]
  exact connectedComponentIn_mono y hAB

end Port

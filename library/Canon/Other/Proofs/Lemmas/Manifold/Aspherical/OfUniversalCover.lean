import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy
import Canon.Other.Proofs.Manifold.Aspherical

/-!
# A space covered by a vector space is aspherical

A space with a universal cover by a real topological vector space is an Eilenberg–MacLane space of
type `(π, 1)`: higher homotopy lifts to the vector space, where it is null.

## Main results

* `Canon.IsUniversalCover.isEilenbergMacLaneSpaceOne`
-/

noncomputable section

open Topology
open scoped Topology.Homotopy

namespace Canon

/-- The base of a universal cover by a real topological vector space is a space of type
`(π, 1)`, `π` its fundamental group at any point. -/
theorem IsUniversalCover.isEilenbergMacLaneSpaceOne {V X : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [ContinuousAdd V] [ContinuousSMul ℝ V] [TopologicalSpace X] {p : V → X}
    (hp : IsUniversalCover p) (x : X) :
    IsEilenbergMacLaneSpaceOne (FundamentalGroup X x) X := by
  have := hp.simplyConnectedSpace
  have hX : PathConnectedSpace X :=
    hp.surjective.pathConnectedSpace hp.isCoveringMap.continuous
  refine ⟨hX, fun y => ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y x⟩,
    fun n hn y => ?_⟩
  obtain ⟨v, rfl⟩ := hp.surjective y
  have : Subsingleton (π_ n V v) := subsingleton_homotopyGroup_of_module v
  exact hp.isCoveringMap.subsingleton_homotopyGroup hn v

end Canon

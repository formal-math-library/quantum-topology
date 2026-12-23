import Canon.Lemmas.MilnorJoin.Cohomology
import Canon.Lemmas.HomotopyGroup.Contractible

/-!
# Homotopy groups of the base of Milnor's universal bundle of a discrete group

For a discrete group `G` the base `B G` of Milnor's universal bundle is an Eilenberg–MacLane
space `K(G, 1)`: it is path connected (`MilnorJoin.pathConnectedSpace_base`), its fundamental
group is `G`, and its higher homotopy groups vanish, because the projection from the infinite
join, which is contractible, is a covering map.

## Main results

* `MilnorJoin.nonempty_mulEquiv_pi_one_base`: the group `π_1 (B G, b)` is isomorphic to `G`.
* `MilnorJoin.subsingleton_homotopyGroup_base`: the groups `π_k (B G, b)` with `k ≥ 2` are
  trivial.
-/

open scoped Topology

namespace MilnorJoin

variable (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- The first homotopy group of the base of Milnor's universal bundle of a discrete group `G`
is isomorphic to `G`, at every base point. -/
theorem nonempty_mulEquiv_pi_one_base (b : Base G) : Nonempty (π_ 1 (Base G) b ≃* G) := by
  obtain ⟨φ⟩ := nonempty_mulEquiv_fundamentalGroup_base G b
  exact ⟨HomotopyGroup.pi1MulEquivFundamentalGroup.trans φ⟩

/-- The homotopy groups of the base of Milnor's universal bundle of a discrete group that are
indexed by a finite type with at least two elements (the groups `π_k` with `k ≥ 2`) are
trivial: the projection from the infinite join is a covering map and the join is contractible. -/
theorem subsingleton_homotopyGroup_base (N : Type*) [Fintype N] [Nontrivial N] (b : Base G) :
    Subsingleton (HomotopyGroup N (Base G) b) := by
  obtain ⟨e, rfl⟩ := surjective_proj (G := G) b
  exact (isQuotientCoveringMap_proj G).isCoveringMap.subsingleton_homotopyGroup_base e
    (HomotopyGroup.subsingleton_of_contractibleSpace e)

end MilnorJoin

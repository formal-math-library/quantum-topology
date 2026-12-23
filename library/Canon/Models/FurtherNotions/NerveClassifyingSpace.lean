import Canon.AlgebraicTopology.BasedRealization.Sanity
import Canon.Lemmas.Checks.ClassifyingSpace
import Canon.Topology.EilenbergMacLane.Sanity

/-!
# The nerve model of a classifying space

The realisation of the nerve of a group `G` is an Eilenberg–MacLane space of type `K(G, 1)`.

## Main results

* `FurtherNotions.NerveClassifyingSpace.isEilenbergMacLaneOneB`
-/

universe u

open AlgebraicTopology CategoryTheory

namespace FurtherNotions.NerveClassifyingSpace

/-- The nerve model of the classifying space of `G` is an Eilenberg–MacLane space of type
`K(G, 1)`. -/
theorem isEilenbergMacLaneOneB (G : Type u) [Group G] :
    IsEilenbergMacLaneOneB G (nerveClassifyingSpace G).right := by
  have : PathConnectedSpace (nerveClassifyingSpace G).right :=
    SSet.pathConnectedSpace_toTop (v := Checks.ClassifyingSpace.vertex G) fun w =>
      ⟨SSet.constSimplex (Checks.ClassifyingSpace.vertex G) 1,
        (Checks.ClassifyingSpace.eq_vertex G _), (Checks.ClassifyingSpace.eq_vertex G _).trans
          (Checks.ClassifyingSpace.eq_vertex G w).symm⟩
  obtain ⟨e⟩ := BasedRealizationSanity.nonempty_pi_one_nerveClassifyingSpace G
  refine .of_basePoint (nerveClassifyingSpace G).pt
    (HomotopyGroup.pi1MulEquivFundamentalGroup.symm.trans e) fun n hn => ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact Checks.ClassifyingSpace.subsingleton_pi G n

end FurtherNotions.NerveClassifyingSpace

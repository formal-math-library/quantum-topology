/-
Components of a union of finitely many disjoint closed connected sets.
-/
import Mathlib.Topology.Connected.Clopen

/-!
# Components of finite disjoint unions

In a union of finitely many pairwise disjoint closed preconnected sets each of them is the
component of each of its points.

## Main results

* `Set.Finite.connectedComponentIn_sUnion`
-/

open Set

/-- A piece of a finite disjoint union of closed preconnected sets is a component. -/
theorem Set.Finite.connectedComponentIn_sUnion {X : Type*} [TopologicalSpace X] {S : Set (Set X)}
    (hS : S.Finite) (hclosed : ∀ A ∈ S, IsClosed A) (hconn : ∀ A ∈ S, IsPreconnected A)
    (hdisj : S.PairwiseDisjoint id) {A : Set X} (hA : A ∈ S) {p : X} (hp : p ∈ A) :
    connectedComponentIn (⋃₀ S) p = A := by
  refine Subset.antisymm ?_ ((hconn A hA).subset_connectedComponentIn hp (subset_sUnion_of_mem hA))
  have hcl : IsClosed (⋃₀ (S \ {A})) :=
    by
    rw [sUnion_eq_biUnion]
    exact (hS.subset sdiff_subset).isClosed_biUnion fun B hB => hclosed B hB.1
  have hAB : Disjoint A (⋃₀ (S \ {A})) :=
    disjoint_sUnion_right.2 fun B hB => hdisj hA hB.1 (Ne.symm hB.2)
  have hsub : connectedComponentIn (⋃₀ S) p ⊆ A ∪ ⋃₀ (S \ {A}) := by
    refine (connectedComponentIn_subset _ _).trans (sUnion_subset fun B hB => ?_)
    by_cases h : B = A
    · exact h ▸ subset_union_left
    · exact (subset_sUnion_of_mem (show B ∈ S \ {A} from ⟨hB, h⟩)).trans subset_union_right
  refine ((isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn)
    A _ (hclosed A hA) hcl hsub (by rw [hAB.inter_eq, inter_empty])).resolve_right fun h => ?_
  exact disjoint_left.1 hAB hp (h (mem_connectedComponentIn (mem_sUnion_of_mem hp hA)))

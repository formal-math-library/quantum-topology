/-
Open subsets that are connected and closed: the open connected components.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Constructions.SumProd

/-!
# Connected open and closed subsets

A subset of a space that is connected, open and closed is a connected component of the space;
in a locally connected space every connected component is of this kind.  This file determines
these subsets for a connected space and for a disjoint union of two connected spaces.

## Main results

* `TopologicalSpace.Opens.eq_top_of_isConnected_of_isClosed`: in a connected space the only one
  is the whole space.
* `TopologicalSpace.Opens.not_isConnected_of_isEmpty`: an empty space has none.
* `TopologicalSpace.Opens.exists_isConnected_isClosed_mem`: in a locally connected space every
  point lies in one.
* `TopologicalSpace.Opens.isConnected_isClosed_sum_iff`: in the disjoint union of two connected
  spaces they are the two summands.
-/

namespace TopologicalSpace.Opens

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a preconnected space an open subset that is connected and closed is the whole space. -/
theorem eq_top_of_isConnected_of_isClosed [PreconnectedSpace X] {U : Opens X}
    (hU : IsConnected (U : Set X)) (hc : IsClosed (U : Set X)) : U = ⊤ :=
  SetLike.coe_injective ((IsClopen.eq_univ ⟨hc, U.isOpen⟩ hU.nonempty).trans coe_top.symm)

/-- In a connected space the whole space is an open subset that is connected and closed. -/
theorem isConnected_isClosed_top [ConnectedSpace X] :
    IsConnected ((⊤ : Opens X) : Set X) ∧ IsClosed ((⊤ : Opens X) : Set X) := by
  rw [coe_top]
  exact ⟨isConnected_univ, isClosed_univ⟩

/-- An empty space has no connected subset. -/
theorem not_isConnected_of_isEmpty [IsEmpty X] (U : Opens X) : ¬ IsConnected (U : Set X) :=
  fun h => h.nonempty.elim fun p _ => isEmptyElim p

/-- In a locally connected space every point lies in an open subset that is connected and
closed: its connected component. -/
theorem exists_isConnected_isClosed_mem [LocallyConnectedSpace X] (p : X) :
    ∃ U : Opens X, p ∈ U ∧ IsConnected (U : Set X) ∧ IsClosed (U : Set X) :=
  ⟨⟨connectedComponent p, isOpen_connectedComponent⟩, mem_connectedComponent,
    isConnected_connectedComponent, isClosed_connectedComponent⟩

/-- The open subsets of the disjoint union of two connected spaces that are connected and
closed are the two summands. -/
theorem isConnected_isClosed_sum_iff [ConnectedSpace X] [ConnectedSpace Y] (U : Opens (X ⊕ Y)) :
    IsConnected (U : Set (X ⊕ Y)) ∧ IsClosed (U : Set (X ⊕ Y)) ↔
      (U : Set (X ⊕ Y)) = Set.range Sum.inl ∨ (U : Set (X ⊕ Y)) = Set.range Sum.inr := by
  constructor
  · rintro ⟨hU, hc⟩
    have hclo : IsClopen (U : Set (X ⊕ Y)) := ⟨hc, U.isOpen⟩
    obtain ⟨p, hp⟩ := hU.nonempty
    rcases p with a | b
    · refine Or.inl (Set.Subset.antisymm ?_ ?_)
      · exact hU.isPreconnected.subset_isClopen ⟨isClosed_range_inl, isOpen_range_inl⟩
          ⟨Sum.inl a, hp, Set.mem_range_self a⟩
      · exact (isPreconnected_range continuous_inl).subset_isClopen hclo
          ⟨Sum.inl a, Set.mem_range_self a, hp⟩
    · refine Or.inr (Set.Subset.antisymm ?_ ?_)
      · exact hU.isPreconnected.subset_isClopen ⟨isClosed_range_inr, isOpen_range_inr⟩
          ⟨Sum.inr b, hp, Set.mem_range_self b⟩
      · exact (isPreconnected_range continuous_inr).subset_isClopen hclo
          ⟨Sum.inr b, Set.mem_range_self b, hp⟩
  · rintro (h | h)
    · rw [h]
      exact ⟨isConnected_range continuous_inl, isClosed_range_inl⟩
    · rw [h]
      exact ⟨isConnected_range continuous_inr, isClosed_range_inr⟩

end TopologicalSpace.Opens

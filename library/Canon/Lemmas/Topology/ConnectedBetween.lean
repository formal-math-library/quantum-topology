/-
Connected open sets between a compact set and a connected open set.
-/
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Separation.Regular

/-!
# Connected sets between a compact set and a connected open set

## Main result

* `IsPreconnected.exists_between`: in a locally connected regular space a compact part of a
  connected open set lies in a connected open set whose closure lies in the first one.
-/

open Set Filter Topology

/-- A compact part of a connected open set lies in a smaller connected open set. -/
theorem IsPreconnected.exists_between {X : Type*} [TopologicalSpace X] [RegularSpace X]
    [LocallyConnectedSpace X] {O K : Set X} (hOc : IsPreconnected O) (hO : IsOpen O)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ W, IsOpen W ∧ IsPreconnected W ∧ K ⊆ W ∧ closure W ⊆ O := by
  rcases O.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨∅, isOpen_empty, isPreconnected_empty, hKO, by simp⟩
  have h (x : X) (hx : x ∈ O) :
      ∃ W, IsOpen W ∧ IsPreconnected W ∧ a ∈ W ∧ x ∈ W ∧ closure W ⊆ O := by
    refine hOc.induction₂ (fun a x => ∃ W, IsOpen W ∧ IsPreconnected W ∧ a ∈ W ∧ x ∈ W ∧
      closure W ⊆ O) (fun x hx => ?_) ?_ ?_ ha hx
    · obtain ⟨V, ⟨hxV, hV⟩, hVO⟩ := ((nhds_basis_opens x).lift'_closure).mem_iff.1
        ((lift'_nhds_closure x).symm ▸ hO.mem_nhds hx)
      have hW := hV.connectedComponentIn (x := x)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (mem_connectedComponentIn hxV))]
        with y hy
      exact ⟨_, hW, isPreconnected_connectedComponentIn, mem_connectedComponentIn hxV, hy,
        (closure_mono (connectedComponentIn_subset V x)).trans hVO⟩
    · rintro x y z - - - ⟨W, h1, h2, h3, h4, h5⟩ ⟨W', h1', h2', h3', h4', h5'⟩
      exact ⟨W ∪ W', h1.union h1', h2.union y h4 h3' h2', .inl h3, .inr h4',
        closure_union.trans_subset (union_subset h5 h5')⟩
    · rintro x y - - ⟨W, h1, h2, h3, h4, h5⟩
      exact ⟨W, h1, h2, h4, h3, h5⟩
  obtain ⟨W, h1, h2, -, h3⟩ := hK.induction_on (p := fun S => ∃ W, IsOpen W ∧ IsPreconnected W ∧
    a ∈ W ∧ S ⊆ W ∧ closure W ⊆ O)
    ((h a ha).imp fun W h => ⟨h.1, h.2.1, h.2.2.1, empty_subset _, h.2.2.2.2⟩)
    (fun S S' hS h => h.imp fun W h => ⟨h.1, h.2.1, h.2.2.1, hS.trans h.2.2.2.1, h.2.2.2.2⟩)
    (fun S S' ⟨W, h1, h2, h3, h4, h5⟩ ⟨W', h1', h2', h3', h4', h5'⟩ => ⟨W ∪ W', h1.union h1',
      h2.union a h3 h3' h2', .inl h3, union_subset_union h4 h4',
        closure_union.trans_subset (union_subset h5 h5')⟩)
    fun x hx => by
      obtain ⟨W, h1, h2, h3, h4, h5⟩ := h x (hKO hx)
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (h1.mem_nhds h4), W, h1, h2, h3, subset_rfl, h5⟩
  exact ⟨W, h1, h2, h3⟩


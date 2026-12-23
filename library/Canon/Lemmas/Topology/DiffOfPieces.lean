/-
Removing a closed set that a connected set meets in disjoint open pieces.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Removing a closed set from pieces of a connected set

A connected set stays connected without a closed set that it meets only in disjoint open pieces, if
each piece stays connected without that set.

## Main results

* `IsPreconnected.diff_of_pieces`: the statement.
-/

open Set

/-- A connected set stays connected without a closed set that it meets only in disjoint open
pieces of it that stay connected without that set. -/
theorem IsPreconnected.diff_of_pieces {S ι : Type*} [TopologicalSpace S] {U K : Set S}
    {N : ι → Set S} (hU : IsPreconnected U) (hK : IsClosed K) (hN : ∀ i, IsOpen (N i))
    (hNU : ∀ i, N i ⊆ U) (hdis : ∀ i i', i ≠ i' → Disjoint (N i) (N i'))
    (hcov : U ∩ K ⊆ ⋃ i, N i) (hNK : ∀ i, IsPreconnected (N i \ K)) :
    IsPreconnected (U \ K) := by
  classical
  intro A B hA hB hAB ⟨a, ha, haA⟩ ⟨b, hb, hbB⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hempty
  have hside : ∀ i, ¬ N i \ K ⊆ A → N i \ K ⊆ B := fun i hi x hx => by
    by_contra hxB
    obtain ⟨y, hy, hyA⟩ := not_subset.1 hi
    have hyB := (hAB ⟨hNU i hy.1, hy.2⟩).resolve_left hyA
    have hxA := (hAB ⟨hNU i hx.1, hx.2⟩).resolve_right hxB
    obtain ⟨w, hw, hwAB⟩ := hNK i A B hA hB (fun v hv => hAB ⟨hNU i hv.1, hv.2⟩) ⟨x, hx, hxA⟩
      ⟨y, hy, hyB⟩
    exact hempty w ⟨⟨hNU i hw.1, hw.2⟩, hwAB⟩
  obtain ⟨x, hx, hx₁, hx₂⟩ := hU ((A \ K) ∪ ⋃ i ∈ {i | N i \ K ⊆ A}, N i)
    ((B \ K) ∪ ⋃ i ∈ {i | ¬ N i \ K ⊆ A}, N i)
    ((hA.sdiff hK).union (isOpen_biUnion fun i _ => hN i))
    ((hB.sdiff hK).union (isOpen_biUnion fun i _ => hN i))
    (fun x hx => by
      by_cases hxK : x ∈ K
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hx, hxK⟩)
        by_cases hiA : N i \ K ⊆ A
        · exact Or.inl (Or.inr (mem_biUnion hiA hi))
        · exact Or.inr (Or.inr (mem_biUnion hiA hi))
      · exact (hAB ⟨hx, hxK⟩).imp (fun h => Or.inl ⟨h, hxK⟩) fun h => Or.inl ⟨h, hxK⟩)
    ⟨a, ha.1, Or.inl ⟨haA, ha.2⟩⟩ ⟨b, hb.1, Or.inl ⟨hbB, hb.2⟩⟩
  simp only [mem_union, mem_iUnion₂, mem_ofPred_eq] at hx₁ hx₂
  rcases hx₁ with ⟨hxA, hxK⟩ | ⟨i, hiA, hxi⟩ <;> rcases hx₂ with ⟨hxB, hxK'⟩ | ⟨i', hi', hxi'⟩
  · exact hempty x ⟨⟨hx, hxK⟩, hxA, hxB⟩
  · exact hempty x ⟨⟨hx, hxK⟩, hxA, hside i' hi' ⟨hxi', hxK⟩⟩
  · exact hempty x ⟨⟨hx, hxK'⟩, hiA ⟨hxi, hxK'⟩, hxB⟩
  · exact disjoint_left.1 (hdis i i' fun e => hi' (e ▸ hiA)) hxi hxi'

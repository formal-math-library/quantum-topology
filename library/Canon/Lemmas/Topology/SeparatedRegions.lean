/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Topology.Separation.Hausdorff

/-!
# Disjoint neighbourhoods that contain given open sets

## Main results

* `exists_isOpen_pairwise_disjoint_union`: finitely many disjoint open sets are enlarged to disjoint
  neighbourhoods of disjoint compact sets.
-/

open Filter Function Set Topology

/-- **Disjoint open sets `K i` are enlarged to disjoint open sets that contain the compact sets
`M i`** and still avoid the closed sets `N i`. -/
theorem exists_isOpen_pairwise_disjoint_union {X ι : Type*} [TopologicalSpace X] [T2Space X]
    [Finite ι] {K M N : ι → Set X} (hK : ∀ i, IsOpen (K i)) (hM : ∀ i, IsCompact (M i))
    (hN : ∀ i, IsClosed (N i)) (hKN : ∀ i, Disjoint (K i) (N i)) (hMN : ∀ i, Disjoint (M i) (N i))
    (hKK : Pairwise (Disjoint on K)) (hMM : Pairwise (Disjoint on M))
    (hMK : ∀ i j, i ≠ j → Disjoint (M i) (closure (K j))) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ M i ⊆ V i ∧ Disjoint (V i) (N i)) ∧
      Pairwise (Disjoint on V) := by
  have hd : Pairwise (Disjoint on fun i => 𝓝ˢ (M i)) := fun i j hij =>
    separatedNhds_iff_disjoint.1 (.of_isCompact_isCompact (hM i) (hM j) (hMM hij))
  obtain ⟨U, hU, hUU⟩ := hd.exists_mem_filter_of_disjoint
  have hZ (i : ι) : IsClosed (N i ∪ ⋃ j : {j // i ≠ j}, closure (K j)) :=
    (hN i).union (isClosed_iUnion_of_finite fun _ => isClosed_closure)
  have key (i j : ι) (hij : i ≠ j) :
      Disjoint (interior (U i) \ (N i ∪ ⋃ j : {j // i ≠ j}, closure (K j))) (K j) :=
    disjoint_sdiff_left.mono_right (subset_closure.trans
      ((subset_iUnion (fun j : {j // i ≠ j} => closure (K j)) ⟨j, hij⟩).trans subset_union_right))
  refine ⟨fun i => K i ∪ interior (U i) \ (N i ∪ ⋃ j : {j // i ≠ j}, closure (K j)), fun i =>
    ⟨(hK i).union (isOpen_interior.sdiff (hZ i)), subset_union_left,
      fun x hx => Or.inr ⟨subset_interior_iff_mem_nhdsSet.2 (hU i) hx, ?_⟩,
      (hKN i).union_left (disjoint_sdiff_left.mono_right subset_union_left)⟩, fun i j hij =>
    ((hKK hij).union_right (key j i hij.symm).symm).union_left ((key i j hij).union_right
      ((hUU hij).mono (sdiff_subset.trans interior_subset) (sdiff_subset.trans interior_subset)))⟩
  rintro (h | h)
  · exact (hMN i).le_bot ⟨hx, h⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact (hMK i j j.2).le_bot ⟨hx, hj⟩

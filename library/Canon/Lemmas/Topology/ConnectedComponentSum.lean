import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Connected components of a subset of a disjoint union

The components of `A ⊔ B` in a disjoint union of two spaces are those of `A` and those of `B`.

* `connectedComponentIn_sum_inl`, `connectedComponentIn_sum_inr`: the component of a point of one
  of the summands.
-/

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- In a disjoint union the component of a point of the left summand is its component there. -/
theorem connectedComponentIn_sum_inl (A : Set X) (B : Set Y) (x : X) :
    connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B) (Sum.inl x) =
      Sum.inl '' connectedComponentIn A x := by
  by_cases hx : x ∈ A
  · refine Subset.antisymm ?_ ((isPreconnected_connectedComponentIn.image _
      continuous_inl.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hx))
        ((image_mono (connectedComponentIn_subset A x)).trans subset_union_left))
    have hmem : (Sum.inl x : X ⊕ Y) ∈
        connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B) (Sum.inl x) :=
      mem_connectedComponentIn (Or.inl (mem_image_of_mem _ hx))
    obtain ⟨t, ht, h⟩ | ⟨t, -, h⟩ := Sum.isPreconnected_iff.1
      (isPreconnected_connectedComponentIn (x := (Sum.inl x : X ⊕ Y))
        (F := Sum.inl '' A ∪ Sum.inr '' B))
    · rw [h] at hmem ⊢
      refine image_mono (ht.subset_connectedComponentIn (by simpa using hmem) fun y hy => ?_)
      have := connectedComponentIn_subset _ _ (h.superset (mem_image_of_mem Sum.inl hy))
      simpa using this
    · rw [h] at hmem
      simp at hmem
  · rw [connectedComponentIn_eq_empty hx, connectedComponentIn_eq_empty (by simpa using hx),
      image_empty]

/-- In a disjoint union the component of a point of the right summand is its component there. -/
theorem connectedComponentIn_sum_inr (A : Set X) (B : Set Y) (y : Y) :
    connectedComponentIn (Sum.inl '' A ∪ Sum.inr '' B) (Sum.inr y) =
      Sum.inr '' connectedComponentIn B y := by
  by_cases hy : y ∈ B
  · have h := (Homeomorph.sumComm Y X).image_connectedComponentIn
      (s := Sum.inl '' B ∪ Sum.inr '' A) (x := Sum.inl y) (Or.inl (mem_image_of_mem _ hy))
    rw [connectedComponentIn_sum_inl, image_union, image_image, image_image, image_image,
      union_comm] at h
    exact h.symm
  · rw [connectedComponentIn_eq_empty hy, connectedComponentIn_eq_empty (by simpa using hy),
      image_empty]

/-
Two disjoint closed manifolds with boundary in one space form one.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.OpenEmbedding

/-!
# Disjoint unions of manifolds inside a space

Two disjoint closed subsets which are manifolds of one dimension have a union which is one, and
its boundary is the union of theirs.

## Main results

* `TopManifold.isTopologicalManifold_union_of_disjoint`, `TopManifold.image_boundary_union`,
  `TopManifold.frontier_union_of_disjoint`.
-/

open Set Topology

namespace TopManifold

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n] {A B : Set X}

/-- One of two disjoint closed subsets is open in their union. -/
theorem isOpenEmbedding_inclusion_union (hB : IsClosed B) (hd : Disjoint A B) :
    IsOpenEmbedding (inclusion (subset_union_left : A ⊆ A ∪ B)) := by
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  have h : range (inclusion (subset_union_left : A ⊆ A ∪ B)) =
      ((↑) ⁻¹' B : Set ↥(A ∪ B))ᶜ := by
    ext x
    rw [range_inclusion]
    exact ⟨fun hx => Set.disjoint_left.1 hd hx, fun hx => x.2.resolve_right hx⟩
  rw [h]
  exact (hB.preimage continuous_subtype_val).isOpen_compl

/-- The second of two disjoint closed subsets is open in their union. -/
theorem isOpenEmbedding_inclusion_union_right (hA : IsClosed A) (hd : Disjoint A B) :
    IsOpenEmbedding (inclusion (subset_union_right : B ⊆ A ∪ B)) :=
  (Homeomorph.setCongr (union_comm B A)).isOpenEmbedding.comp
    (isOpenEmbedding_inclusion_union hA hd.symm)

/-- Two disjoint closed subsets which are manifolds of dimension `n` form one. -/
theorem isTopologicalManifold_union_of_disjoint [SecondCountableTopology X] [T2Space X]
    (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) (hAm : IsTopologicalManifold n A)
    (hBm : IsTopologicalManifold n B) : IsTopologicalManifold n ↥(A ∪ B) := by
  refine isTopologicalManifold_of_forall_exists_chart fun ⟨x, hx⟩ => ?_
  rcases hx with hx | hx
  · exact hAm.exists_halfSpace_chart_apply (isOpenEmbedding_inclusion_union hB hd) ⟨x, hx⟩
  · exact hBm.exists_halfSpace_chart_apply (isOpenEmbedding_inclusion_union_right hA hd) ⟨x, hx⟩

/-- The boundary of the union of two disjoint closed subsets is the union of their boundaries. -/
theorem image_boundary_union (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    Subtype.val '' boundary n ↥(A ∪ B) =
      Subtype.val '' boundary n A ∪ Subtype.val '' boundary n B := by
  ext x
  constructor
  · rintro ⟨⟨y, hy | hy⟩, h, rfl⟩
    · exact Or.inl ⟨⟨y, hy⟩, (mem_boundary_iff_of_isOpenEmbedding
        (isOpenEmbedding_inclusion_union hB hd) _).1 h, rfl⟩
    · exact Or.inr ⟨⟨y, hy⟩, (mem_boundary_iff_of_isOpenEmbedding
        (isOpenEmbedding_inclusion_union_right hA hd) _).1 h, rfl⟩
  · rintro (⟨y, h, rfl⟩ | ⟨y, h, rfl⟩)
    · exact ⟨_, (mem_boundary_iff_of_isOpenEmbedding
        (isOpenEmbedding_inclusion_union hB hd) y).2 h, rfl⟩
    · exact ⟨_, (mem_boundary_iff_of_isOpenEmbedding
        (isOpenEmbedding_inclusion_union_right hA hd) y).2 h, rfl⟩

omit [NeZero n] in
/-- The frontier of the union of two disjoint closed subsets is the union of their frontiers. -/
theorem frontier_union_of_disjoint (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B) :
    frontier (A ∪ B) = frontier A ∪ frontier B := by
  have key : ∀ {A B : Set X}, IsClosed B → Disjoint A B →
      ∀ x ∈ A, x ∈ interior (A ∪ B) → x ∈ interior A := fun {A B} hB hd x hx hi =>
    mem_interior.2 ⟨interior (A ∪ B) ∩ Bᶜ, fun y hy => (interior_subset hy.1).resolve_right hy.2,
      isOpen_interior.inter hB.isOpen_compl, hi, Set.disjoint_left.1 hd hx⟩
  ext x
  simp only [(hA.union hB).frontier_eq, hA.frontier_eq, hB.frontier_eq, mem_union, mem_diff]
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact Or.inl ⟨hx, fun h => hn (interior_mono subset_union_left h)⟩
    · exact Or.inr ⟨hx, fun h => hn (interior_mono subset_union_right h)⟩
  · rintro (⟨hx, hn⟩ | ⟨hx, hn⟩)
    · exact ⟨Or.inl hx, fun h => hn (key hB hd x hx h)⟩
    · exact ⟨Or.inr hx, fun h => hn (key hA hd.symm x hx (union_comm A B ▸ h))⟩

end TopManifold

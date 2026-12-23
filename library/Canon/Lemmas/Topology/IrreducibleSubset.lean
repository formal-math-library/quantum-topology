import Mathlib.Topology.Irreducible

/-!
# Irreducible components of a subset of a topological space

The irreducible components of a subset `S` of a topological space are the maximal irreducible
subsets of `S`; irreducibility of a subset is the same for the topology of the space and for the
one it induces on `S`. Those of the whole space are its irreducible components; a one-point set
is its own only component; and if two disjoint sets are relatively open in their union, the
components of the union are those of the two sets.
-/

namespace IrreducibleSubset

variable {X : Type*} [TopologicalSpace X]

variable {X : Type*} [TopologicalSpace X]

/-- The maximal irreducible subsets of the whole space are its irreducible components. -/
theorem maximal_subset_univ_isIrreducible_iff {C : Set X} :
    Maximal (fun D => D ⊆ Set.univ ∧ IsIrreducible D) C ↔ C ∈ irreducibleComponents X := by
  simp only [Set.subset_univ, true_and]
  rfl

/-- The only maximal irreducible subset of a one-point set is the set itself. -/
theorem maximal_subset_singleton_isIrreducible_iff {x : X} {C : Set X} :
    Maximal (fun D => D ⊆ {x} ∧ IsIrreducible D) C ↔ C = {x} := by
  constructor
  · rintro ⟨⟨hC, hne, -⟩, -⟩
    exact (Set.subset_singleton_iff_eq.mp hC).resolve_left hne.ne_empty
  · rintro rfl
    exact ⟨⟨subset_rfl, isIrreducible_singleton⟩, fun D hD _ => hD.1⟩

/-- If two disjoint subsets `S`, `T` of a topological space are both relatively open in their
union, every irreducible subset of the union lies in `S` or in `T`. -/
theorem subset_or_subset_of_isIrreducible {S T D : Set X} {V W : Set X} (hV : IsOpen V)
    (hW : IsOpen W) (hS : V ∩ (S ∪ T) = S) (hT : W ∩ (S ∪ T) = T) (hST : Disjoint S T)
    (hD : D ⊆ S ∪ T) (hirr : IsIrreducible D) : D ⊆ S ∨ D ⊆ T := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨a, haD, haS⟩, ⟨b, hbD, hbT⟩⟩ := Set.not_subset.mp hcon.1, Set.not_subset.mp hcon.2
  have haT : a ∈ T := (hD haD).resolve_left haS
  have hbS : b ∈ S := (hD hbD).resolve_right hbT
  have haW : a ∈ W := by rw [← hT] at haT; exact haT.1
  have hbV : b ∈ V := by rw [← hS] at hbS; exact hbS.1
  obtain ⟨z, hzD, hzV, hzW⟩ := hirr.2 V W hV hW ⟨b, hbD, hbV⟩ ⟨a, haD, haW⟩
  have hzS : z ∈ S := by rw [← hS]; exact ⟨hzV, hD hzD⟩
  have hzT : z ∈ T := by rw [← hT]; exact ⟨hzW, hD hzD⟩
  exact Set.disjoint_left.mp hST hzS hzT

/-- If two disjoint subsets `S`, `T` of a topological space are both relatively open in their
union, the irreducible components of the union are those of `S` together with those of `T`. -/
theorem maximal_subset_union_isIrreducible_iff {S T : Set X} {V W : Set X} (hV : IsOpen V)
    (hW : IsOpen W) (hS : V ∩ (S ∪ T) = S) (hT : W ∩ (S ∪ T) = T) (hST : Disjoint S T)
    {C : Set X} :
    Maximal (fun D => D ⊆ S ∪ T ∧ IsIrreducible D) C ↔
      Maximal (fun D => D ⊆ S ∧ IsIrreducible D) C ∨
        Maximal (fun D => D ⊆ T ∧ IsIrreducible D) C := by
  constructor
  · rintro ⟨⟨hC, hirr⟩, hmax⟩
    rcases subset_or_subset_of_isIrreducible hV hW hS hT hST hC hirr with h | h
    · exact Or.inl ⟨⟨h, hirr⟩, fun D hD hCD =>
        hmax ⟨hD.1.trans Set.subset_union_left, hD.2⟩ hCD⟩
    · exact Or.inr ⟨⟨h, hirr⟩, fun D hD hCD =>
        hmax ⟨hD.1.trans Set.subset_union_right, hD.2⟩ hCD⟩
  · rintro (⟨⟨hC, hirr⟩, hmax⟩ | ⟨⟨hC, hirr⟩, hmax⟩)
    · refine ⟨⟨hC.trans Set.subset_union_left, hirr⟩, fun D hD hCD => ?_⟩
      rcases subset_or_subset_of_isIrreducible hV hW hS hT hST hD.1 hD.2 with h | h
      · exact hmax ⟨h, hD.2⟩ hCD
      · obtain ⟨x, hx⟩ := hirr.1
        exact absurd (h (hCD hx)) (Set.disjoint_left.mp hST (hC hx))
    · refine ⟨⟨hC.trans Set.subset_union_right, hirr⟩, fun D hD hCD => ?_⟩
      rcases subset_or_subset_of_isIrreducible hV hW hS hT hST hD.1 hD.2 with h | h
      · obtain ⟨x, hx⟩ := hirr.1
        exact absurd (hC hx) (Set.disjoint_left.mp hST (h (hCD hx)))
      · exact hmax ⟨h, hD.2⟩ hCD

end IrreducibleSubset

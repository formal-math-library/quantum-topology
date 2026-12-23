/-
Mayer–Vietoris squares of open subsets.
-/
import Canon.Lemmas.SingularHomology.CyclicCoveringMayerVietoris

/-!
# Mayer–Vietoris squares of open subsets
-/

universe w v t

open CategoryTheory Limits AlgebraicTopology

namespace SingularHomology

section Action

variable {X : Type w} [TopologicalSpace X] {G : Type*} [Group G] (ρ : G →* (X ≃ₜ X))

variable {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The singular homology of a subspace, with coefficients in the module `M`. -/
noncomputable abbrev subspaceHomology (W : Set X) (n : ℕ) : ModuleCat.{max w t} R :=
  ((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).obj (TopCat.of W)

/-- Two open subsets of a space, their intersection and their union form a Mayer–Vietoris
square. -/
theorem isMayerVietorisSquare_of_isOpen {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) :
    IsMayerVietorisSquare
      (subspaceInclusion (Set.inter_subset_left : A ∩ B ⊆ A))
      (subspaceInclusion (Set.inter_subset_right : A ∩ B ⊆ B))
      (subspaceInclusion (Set.subset_union_left : A ⊆ A ∪ B))
      (subspaceInclusion (Set.subset_union_right : B ⊆ A ∪ B)) where
  w := rfl
  isEmbedding_fst := Topology.IsEmbedding.inclusion Set.inter_subset_left
  isEmbedding_left := Topology.IsEmbedding.inclusion Set.subset_union_left
  isEmbedding_right := Topology.IsEmbedding.inclusion Set.subset_union_right
  exists_of_eq := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain rfl : x = y := congrArg Subtype.val hxy
    exact ⟨⟨x, hx, hy⟩, rfl, rfl⟩
  cover := by
    have o₀ : IsOpen (Set.range (Set.inclusion (Set.subset_union_left : A ⊆ A ∪ B))) := by
      rw [Set.range_inclusion]
      exact hA.preimage continuous_subtype_val
    have o₁ : IsOpen (Set.range (Set.inclusion (Set.subset_union_right : B ⊆ A ∪ B))) := by
      rw [Set.range_inclusion]
      exact hB.preimage continuous_subtype_val
    change interior (Set.range (Set.inclusion (Set.subset_union_left : A ⊆ A ∪ B))) ∪
      interior (Set.range (Set.inclusion (Set.subset_union_right : B ⊆ A ∪ B))) = Set.univ
    rw [o₀.interior_eq, o₁.interior_eq, Set.range_inclusion, Set.range_inclusion]
    ext ⟨y, hy⟩
    exact ⟨fun _ => trivial, fun _ => hy⟩

end Action

end SingularHomology

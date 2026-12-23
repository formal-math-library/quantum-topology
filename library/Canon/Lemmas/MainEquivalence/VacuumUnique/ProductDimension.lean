import Canon.Lemmas.MainEquivalence.Groups.ProductFactors
import Canon.Lemmas.MainEquivalence.VacuumUnique.Dimension

/-!
# The dimension of `Bun_N` for a product of pinned groups

## Main result

* `MainEquivalence.VacuumUnique.dimension_eq_add`: it is the sum of the dimensions for the factors.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus
  LanglandsStatement BunUnipotent
open scoped TensorProduct

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] {X₁ X₂ X : Type u}
  [AddCommGroup X₁] [Module.Free ℤ X₁] [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂]
  [Module.Finite ℤ X₂] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P₁ : Pinning k H₁ X₁}
  {P₂ : Pinning k H₂ X₂} {P : Pinning k (H₁ ⊗[k] H₂) X} {j₁ : X₁ →+ X} {j₂ : X₂ →+ X}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {F₁ : SchemeTorsor P₁.toBorelTorus.torusGroup C}
  {F₂ : SchemeTorsor P₂.toBorelTorus.torusGroup C}

/-- **The dimension of `Bun_N` for a product** is the sum of the dimensions for the factors. -/
theorem dimension_eq_add (hP : IsProduct P₁ P₂ P j₁ j₂) (h₁ : IsReductive k H₁)
    (h₂ : IsReductive k H₂) (q₁ : TorusBundleMap j₁ F F₁) (q₂ : TorusBundleMap j₂ F F₂)
    {d d₁ d₂ : ℤ}
    (hd : (BunFixedTorus.toBase (P := P.toBorelTorus) (F := F)).IsSmoothOfDimension d)
    (hd₁ : (BunFixedTorus.toBase (P := P₁.toBorelTorus) (F := F₁)).IsSmoothOfDimension d₁)
    (hd₂ : (BunFixedTorus.toBase (P := P₂.toBorelTorus) (F := F₂)).IsSmoothOfDimension d₂) :
    d = d₁ + d₂ := by
  have : Algebra.Smooth k H₁ := h₁.1
  have : Algebra.Smooth k H₂ := h₂.1
  have : Algebra.FiniteType k (H₁ ⊗[k] H₂) := .trans (S := H₁) inferInstance inferInstance
  obtain ⟨h, _⟩ := isReductive_tensorProduct h₁ h₂
  obtain ⟨w⟩ := nonempty_torusFrame F
  have hpos : P.positiveRoots = j₁ '' P₁.positiveRoots ∪ j₂ '' P₂.positiveRoots := by
    refine Set.Subset.antisymm (fun α hα => ?_) (Set.union_subset ?_ ?_)
    · obtain ⟨β, rfl⟩ | ⟨β, rfl⟩ := hP.exists_eq_of_mem_roots (P.positiveRoots_subset hα)
      · exact .inl ⟨β, hP.mem_positiveRoots_left_iff.1 hα, rfl⟩
      · exact .inr ⟨β, hP.mem_positiveRoots_right_iff.1 hα, rfl⟩
    · exact Set.image_subset_iff.2 fun α => hP.mem_positiveRoots_left
    · exact Set.image_subset_iff.2 fun α => hP.mem_positiveRoots_right
  have hdis : Disjoint (j₁ '' P₁.positiveRoots) (j₂ '' P₂.positiveRoots) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨α, hα, rfl⟩ ⟨β, -, hβ⟩
    have := hP.bijective.1 (a₁ := (α, 0)) (a₂ := (0, β)) (by simp [hβ])
    exact hα.1 (congrArg Prod.fst this)
  rw [w.dimension_eq h hd, (q₁.frame w).dimension_eq h₁ hd₁, (q₂.frame w).dimension_eq h₂ hd₂, hpos,
    finsum_mem_union hdis ((P₁.finite_roots.subset P₁.positiveRoots_subset).image _)
      ((P₂.finite_roots.subset P₂.positiveRoots_subset).image _),
    finsum_mem_image hP.injective_left.injOn, finsum_mem_image hP.injective_right.injOn]
  rfl

end MainEquivalence.VacuumUnique

end

import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapMap

/-!
# Comparisons from uniqueness of the operations

If at the second object the operations are the only ones with the unit laws, an involution
keeping the unit and a crosscap whose square is a handle with a leg reflected, then any
isomorphism with the image of the first object compares the two.

## Main results

* `FrobeniusWord.CrosscapComparison.of_unique`.
-/

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj
open CategoryTheory.Functor.OplaxMonoidal (δ)

namespace Canon.FrobeniusWord

universe v v' u u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {A : C} {B : D} [MonObj A] [ComonObj A]
  [MonObj B] [ComonObj B] {φ : A ⟶ A} {θ : 𝟙_ C ⟶ A} {φ₀ : B ⟶ B} {θ₀ : 𝟙_ D ⟶ B}

/-- Where the operations are determined by their laws, every isomorphism is a comparison. -/
theorem CrosscapComparison.of_unique (i : F.obj A ≅ B) [IsMonHom φ] (hA : IsCrosscap φ θ)
    (H : ∀ {η' : 𝟙_ D ⟶ B} {μ' : B ⊗ B ⟶ B} {Δ' : B ⟶ B ⊗ B} {ε' : B ⟶ 𝟙_ D} {φ' : B ⟶ B}
      {θ' : 𝟙_ D ⟶ B}, η' ▷ B ≫ μ' = (λ_ B).hom → B ◁ η' ≫ μ' = (ρ_ B).hom →
      Δ' ≫ ε' ▷ B = (λ_ B).inv → Δ' ≫ B ◁ ε' = (ρ_ B).inv → η' ≫ φ' = η' →
      θ' ≫ (λ_ B).inv ≫ θ' ▷ B ≫ μ' = η' ≫ Δ' ≫ B ◁ φ' ≫ μ' →
      η' = η[B] ∧ μ' = μ[B] ∧ Δ' = Δ[B] ∧ ε' = ε[B] ∧ φ' = φ₀ ∧ θ' = θ₀) :
    CrosscapComparison F i φ θ φ₀ θ₀ := by
  set η' : 𝟙_ D ⟶ B := Functor.LaxMonoidal.ε F ≫ F.map η[A] ≫ i.hom with hη
  set μ' : B ⊗ B ⟶ B := (i.inv ⊗ₘ i.inv) ≫ Functor.LaxMonoidal.μ F A A ≫ F.map μ[A] ≫ i.hom with hμ
  set Δ' : B ⟶ B ⊗ B := i.inv ≫ F.map Δ[A] ≫ δ F A A ≫ (i.hom ⊗ₘ i.hom) with hΔ
  set ε' : B ⟶ 𝟙_ D := i.inv ≫ F.map ε[A] ≫ Functor.OplaxMonoidal.η F with hε
  set φ' : B ⟶ B := i.inv ≫ F.map φ ≫ i.hom with hφ
  set θ' : 𝟙_ D ⟶ B := Functor.LaxMonoidal.ε F ≫ F.map θ ≫ i.hom with hθ
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ : η' = η[B] ∧ μ' = μ[B] ∧ Δ' = Δ[B] ∧ ε' = ε[B] ∧ φ' = φ₀ ∧
      θ' = θ₀ := by
    refine H ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hη, hμ, tensorHom_def]
      simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
      rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
        Functor.LaxMonoidal.μ_natural_left_assoc, ← F.map_comp_assoc, MonObj.one_mul,
        ← Functor.LaxMonoidal.left_unitality_assoc, leftUnitor_naturality_assoc,
        Iso.inv_hom_id, Category.comp_id]
    · rw [hη, hμ, tensorHom_def']
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
      rw [whisker_exchange_assoc, whisker_exchange_assoc,
        Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc, MonObj.mul_one,
        ← Functor.LaxMonoidal.right_unitality_assoc, rightUnitor_naturality_assoc,
        Iso.inv_hom_id, Category.comp_id]
    · rw [hΔ, hε, tensorHom_def']
      simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
      rw [← comp_whiskerRight, whisker_exchange, comp_whiskerRight, Category.assoc,
        Functor.OplaxMonoidal.δ_natural_left_assoc, ← F.map_comp_assoc, ComonObj.counit_comul,
        ← Functor.OplaxMonoidal.left_unitality_assoc, ← leftUnitor_inv_naturality,
        Iso.inv_hom_id_assoc]
    · rw [hΔ, hε, tensorHom_def]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, whiskerLeft_hom_inv_assoc]
      rw [← MonoidalCategory.whiskerLeft_comp, ← whisker_exchange,
        MonoidalCategory.whiskerLeft_comp, Category.assoc,
            Functor.OplaxMonoidal.δ_natural_right_assoc, ← F.map_comp_assoc,
        ComonObj.comul_counit, ← Functor.OplaxMonoidal.right_unitality_assoc,
        ← rightUnitor_inv_naturality, Iso.inv_hom_id_assoc]
    · rw [hη, hφ]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp_assoc, IsMonHom.one_hom φ]
    · have hl : θ' ≫ (λ_ B).inv ≫ θ' ▷ B ≫ μ' =
          Functor.LaxMonoidal.ε F ≫ F.map (θ ≫ mulBy θ) ≫ i.hom := by
        rw [hθ, hμ, tensorHom_def]
        simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]
        rw [← whisker_exchange_assoc, ← whisker_exchange_assoc,
          Functor.LaxMonoidal.μ_natural_left_assoc, ← leftUnitor_inv_naturality_assoc,
          Iso.hom_inv_id_assoc, Functor.LaxMonoidal.left_unitality_inv_assoc,
          ← F.map_comp_assoc, ← F.map_comp_assoc, ← F.map_comp_assoc]
        simp only [mulBy, Category.assoc]
      have hr : η' ≫ Δ' ≫ B ◁ φ' ≫ μ' =
          Functor.LaxMonoidal.ε F ≫ F.map (η[A] ≫ Δ[A] ≫ A ◁ φ ≫ μ[A]) ≫ i.hom := by
        rw [hη, hΔ, hφ, hμ]
        simp only [Category.assoc, Iso.hom_inv_id_assoc, ← id_tensorHom,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.hom_inv_id, Category.comp_id]
        rw [id_tensorHom, id_tensorHom, Functor.OplaxMonoidal.δ_natural_right_assoc,
          Functor.Monoidal.δ_μ_assoc]
        simp only [Functor.map_comp, Category.assoc]
      rw [hl, hr, hA.sq]
  refine ⟨e₁, ?_, ?_, ?_, ?_, e₆⟩
  · rw [← e₂, hμ, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  · rw [← e₃, hΔ, Iso.hom_inv_id_assoc]
  · rw [← e₄, hε, Iso.hom_inv_id_assoc]
  · rw [← e₅, hφ, Iso.hom_inv_id_assoc]

end Canon.FrobeniusWord

import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Factors that join another factor

In a product `χ ⊗ A ⊗ F` in a braided category the factors `χ` and `F` come together.  In a
symmetric category this is compatible with a further factor of `A`.

## Main definition and results

* `MainEquivalence.joinFactor`: the factor `F` joins `χ`.
* `MainEquivalence.whiskerLeft_comp_absorb`: products that absorb one factor after the other.
* `MainEquivalence.whiskerLeft_comp_joinFactor`: products that absorb a further factor.
-/

open CategoryTheory MonoidalCategory

namespace MainEquivalence

/-- Products that absorb one factor after the other. -/
theorem whiskerLeft_comp_absorb {S : Type*} [Category* S] [MonoidalCategory S]
    {G' l l' G A A₁ A₂ W W₁ W₂ W₃ : S} {m : l ⊗ A ⟶ A₂} {n : l ⊗ A ⟶ A₁} {t : A₁ ⟶ A₂}
    {M : G ⊗ A ⟶ W} {M₁ : G' ⊗ A₁ ⟶ W₁} {M₂ : G' ⊗ A₂ ⟶ W₂} {M₃ : l' ⊗ A ⟶ W₃} {t₁ : W₁ ⟶ W₂}
    {t₂ : W₂ ⟶ W} {t₃ : W₃ ⟶ W} {a : W₃ ⟶ W₁} {q : G' ⊗ l ⟶ l'} {c : l' ⟶ G} (h₁ : m = n ≫ t)
    (h₂ : G' ◁ t ≫ M₂ = M₁ ≫ t₁) (h₃ : G' ◁ n ≫ M₁ = (α_ _ _ _).inv ≫ q ▷ A ≫ M₃ ≫ a)
    (h₄ : c ▷ A ≫ M = M₃ ≫ t₃) (h₅ : a ≫ t₁ ≫ t₂ = t₃) :
    G' ◁ m ≫ M₂ ≫ t₂ = (α_ _ _ _).inv ≫ (q ≫ c) ▷ A ≫ M := by
  rw [h₁, MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h₂, reassoc_of% h₃, h₅,
    comp_whiskerRight, Category.assoc, h₄]

section Braided

variable {S : Type*} [Category* S] [MonoidalCategory S] [BraidedCategory S] {χ F M : S}

/-- **The factor `F` joins `χ`.** -/
def joinFactor (g : χ ⊗ F ≅ M) (A : S) : χ ⊗ A ⊗ F ≅ M ⊗ A :=
  whiskerLeftIso χ (β_ A F) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso g A

/-- This is natural in the other factor. -/
theorem joinFactor_naturality (g : χ ⊗ F ≅ M) {A A' : S} (f : A ⟶ A') :
    χ ◁ f ▷ F ≫ (joinFactor g A').hom = (joinFactor g A).hom ≫ M ◁ f := by
  simp only [joinFactor, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [← whisker_exchange, ← associator_inv_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_left]

end Braided

variable {S : Type*} [Category* S] [MonoidalCategory S] [SymmetricCategory S]

/-- A factor that moves past a product, and back past its first part. -/
theorem whiskerLeft_braiding_comp_braiding (χ l A F : S) :
    χ ◁ ((α_ l A F).inv ≫ (β_ (l ⊗ A) F).hom) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ≫ χ ◁ (β_ F l).hom ≫ (α_ _ _ _).inv) ▷ A =
        (α_ _ _ _).inv ≫ (χ ⊗ l) ◁ (β_ A F).hom ≫ (α_ _ _ _).inv := by
  have h : χ ◁ (β_ l F).hom ▷ A ≫ χ ◁ (β_ F l).hom ▷ A = 𝟙 _ := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id]
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp [reassoc_of% h]

/-- **A factor joins `χ`** in products that absorb a further factor `l`. -/
theorem whiskerLeft_comp_joinFactor {χ χ' l F A A' G G' W W' : S} {m : l ⊗ A ⟶ A'} {M : G ⊗ A ⟶ W}
    {M' : G' ⊗ A' ⟶ W'} {w : W' ⟶ W} {p : χ' ⊗ l ⟶ χ} {g : χ ⊗ F ≅ G} {g' : χ' ⊗ F ≅ G'}
    {q : G' ⊗ l ⟶ G}
    (h : ((α_ _ _ _).hom ≫ χ' ◁ (β_ _ _).hom ≫ (α_ _ _ _).inv ≫ p ▷ _) ≫ g.hom = g'.hom ▷ _ ≫ q)
    (hM : G' ◁ m ≫ M' ≫ w = (α_ _ _ _).inv ≫ q ▷ A ≫ M) :
    χ' ◁ ((α_ _ _ _).inv ≫ m ▷ F) ≫ ((joinFactor g' A').hom ≫ M') ≫ w =
      (α_ _ _ _).inv ≫ p ▷ _ ≫ (joinFactor g A).hom ≫ M := by
  have h₁ : g'.hom ▷ (l ⊗ A) ≫ (α_ _ _ _).inv ≫ q ▷ A = (α_ _ _ _).inv ≫
      ((α_ _ _ _).hom ≫ χ' ◁ (β_ F l).hom ≫ (α_ _ _ _).inv) ▷ A ≫ (p ▷ F) ▷ A ≫ g.hom ▷ A := by
    rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, ← h]
    simp
  have h₂ : χ' ◁ (m ▷ F) ≫ χ' ◁ (β_ A' F).hom ≫ (α_ _ _ _).inv ≫ g'.hom ▷ A' =
      χ' ◁ (β_ (l ⊗ A) F).hom ≫ (α_ _ _ _).inv ≫ g'.hom ▷ (l ⊗ A) ≫ G' ◁ m := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_left,
      ← whisker_exchange, MonoidalCategory.whiskerLeft_comp_assoc,
      associator_inv_naturality_right_assoc]
  have h₃ := whiskerLeft_braiding_comp_braiding χ' l A F
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h₃ ⊢
  simp only [joinFactor, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    Category.assoc]
  rw [reassoc_of% h₂, hM, reassoc_of% h₁, reassoc_of% h₃, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc]

end MainEquivalence

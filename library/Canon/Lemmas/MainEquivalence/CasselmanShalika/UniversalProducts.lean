import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Universal arrows in products of pullbacks

Let a map from an object to a pullback be universal, also in products.  Then a product of pullbacks
that begins or ends with this map is the pullback of exactly one product.

## Main results

* `SatakeTheory.PullbackComp.bijective_whiskerRight_comp_pullMul`,
  `SatakeTheory.PullbackComp.bijective_whiskerRight_comp_pullTriple`,
  `SatakeTheory.PullbackComp.bijective_whiskerLeft_comp_pullMul`: products with a universal arrow.
* `SatakeTheory.comp_eq_of_assoc`: associativity of composites.
-/

universe v₁ u₁ v₂ u₂

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal

noncomputable section

namespace SatakeTheory

/-- Composites under an associative product of the coefficients. -/
theorem comp_eq_of_assoc {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {P₁ P₂ P₃ P₁₂ P₂₃ P P' A K K' K'' : C} {m₁ : P₁ ⊗ P₂ ⟶ P₁₂} {m₂ : P₁₂ ⊗ P₃ ⟶ P} {θ : P ⟶ P'}
    {m₃ : P₂ ⊗ P₃ ⟶ P₂₃} {m₄ : P₁ ⊗ P₂₃ ⟶ P'}
    (h : m₁ ▷ _ ≫ m₂ ≫ θ = (α_ _ _ _).hom ≫ _ ◁ m₃ ≫ m₄) {x : P₃ ⊗ A ⟶ K} {y : P₂ ⊗ K ⟶ K'}
    {w : P₁ ⊗ K' ⟶ K''} {yw : P₁₂ ⊗ K ⟶ K''} {xy : P₂₃ ⊗ A ⟶ K'} {t : P' ⊗ A ⟶ K''}
    (hyw : m₁ ▷ _ ≫ yw = (α_ _ _ _).hom ≫ _ ◁ y ≫ w)
    (hxy : m₃ ▷ _ ≫ xy = (α_ _ _ _).hom ≫ _ ◁ x ≫ y)
    (ht : m₄ ▷ _ ≫ t = (α_ _ _ _).hom ≫ _ ◁ xy ≫ w) :
    m₁ ▷ _ ▷ _ ≫ m₂ ▷ _ ≫ θ ▷ _ ≫ t = m₁ ▷ _ ▷ _ ≫ (α_ _ _ _).hom ≫ _ ◁ x ≫ yw := by
  have h₁ := congrArg (· ▷ A ≫ t) h
  simp only [comp_whiskerRight, Category.assoc, ht] at h₁
  rw [h₁, associator_naturality_left_assoc, ← whisker_exchange_assoc, hyw,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hxy]
  simp

namespace PullbackComp

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {X X' Y₁ Y₂ Y₃ Z : ℬ} {φ : X' ⟶ X} {f : X ⟶ Y₁} {g : X ⟶ Y₂} {h : X ⟶ Y₃} {l : X ⟶ Z}
  {f' : X' ⟶ Y₁} {g' : X' ⟶ Y₂} {h' : X' ⟶ Y₃} {l' : X' ⟶ Z} (w₁ : φ ≫ f = f') (w₂ : φ ≫ g = g')
  (w₃ : φ ≫ h = h') (w : φ ≫ l = l') {A : 𝒞 Y₁} {B : 𝒞 Y₂} {D : 𝒞 Y₃} {C : 𝒞 Z} {S : 𝒞 X'}

/-- The pullback of a product is an isomorphism if that of the arrow is. -/
theorem isIso_pullMul {x : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull l).obj C}
    (hx : IsIso ((pull φ).map x)) : IsIso (κ.pullMul w₁ w₂ w x) := by
  unfold pullMul
  infer_instance

section Right

variable (hφ : ∀ {S : 𝒞 X'} {N : 𝒞 X} {u : S ⟶ (pull φ).obj N}, (pull φ).IsUniversalArrowTo u →
    ∀ B, (pull φ).IsUniversalArrowTo (u ▷ (pull φ).obj B ≫ μ (pull φ) N B))
  {x : S ⟶ (pull f').obj A} (hx : (pull φ).IsUniversalArrowTo (x ≫ (κ.iso w₁ A).inv))

include hφ hx

/-- **Products that begin with a universal arrow** are those before the pullback. -/
theorem bijective_whiskerRight_comp_pullMul :
    Function.Bijective fun z : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull l).obj C =>
      x ▷ _ ≫ κ.pullMul w₁ w₂ w z := by
  have hu := hφ hx ((pull g).obj B) ((pull l).obj C)
  have e : (fun z : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull l).obj C =>
      x ▷ _ ≫ κ.pullMul w₁ w₂ w z) = (whiskerLeftIso S (κ.iso w₂ B)).homCongr (κ.iso w C) ∘
        fun z => ((x ≫ (κ.iso w₁ A).inv) ▷ (pull φ).obj ((pull g).obj B) ≫ μ (pull φ) _ _) ≫
          (pull φ).map z := funext fun z => by
    simp [pullMul, Iso.homCongr, MonoidalCategory.tensorHom_def, whisker_exchange_assoc]
  exact e ▸ (Equiv.comp_bijective _ _).2 hu

/-- Products of three that begin with a universal arrow are those before the pullback. -/
theorem bijective_whiskerRight_comp_pullTriple :
    Function.Bijective fun z : ((pull f).obj A ⊗ (pull g).obj B) ⊗ (pull h).obj D ⟶
      (pull l).obj C => x ▷ _ ▷ _ ≫ κ.pullTriple w₁ w₂ w₃ w z := by
  have hu := hφ (hφ hx ((pull g).obj B)) ((pull h).obj D) ((pull l).obj C)
  have e : (fun z : ((pull f).obj A ⊗ (pull g).obj B) ⊗ (pull h).obj D ⟶ (pull l).obj C =>
      x ▷ _ ▷ _ ≫ κ.pullTriple w₁ w₂ w₃ w z) =
      (whiskerLeftIso S (κ.iso w₂ B) ⊗ᵢ κ.iso w₃ D).homCongr (κ.iso w C) ∘
        fun z => (((x ≫ (κ.iso w₁ A).inv) ▷ (pull φ).obj ((pull g).obj B) ≫ μ (pull φ) _ _) ▷
          (pull φ).obj ((pull h).obj D) ≫ μ (pull φ) _ _) ≫ (pull φ).map z := funext fun z => by
    simp only [← tensorHom_id, ← id_tensorHom, Category.assoc, pullTriple, Iso.homCongr_apply,
      Function.comp_apply, tensorIso_inv, whiskerLeftIso_inv, tensorHom_comp_tensorHom_assoc,
      Category.id_comp, Category.comp_id]
  exact e ▸ (Equiv.comp_bijective _ _).2 hu

end Right

/-- **Products that end with a universal arrow** are those before the pullback. -/
theorem bijective_whiskerLeft_comp_pullMul
    (hφ : ∀ {S : 𝒞 X'} {N : 𝒞 X} {u : S ⟶ (pull φ).obj N}, (pull φ).IsUniversalArrowTo u →
      ∀ B, (pull φ).IsUniversalArrowTo ((pull φ).obj B ◁ u ≫ μ (pull φ) B N))
    {x : S ⟶ (pull g').obj B} (hx : (pull φ).IsUniversalArrowTo (x ≫ (κ.iso w₂ B).inv)) :
    Function.Bijective fun z : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull l).obj C =>
      _ ◁ x ≫ κ.pullMul w₁ w₂ w z := by
  have hu := hφ hx ((pull f).obj A) ((pull l).obj C)
  have e : (fun z : (pull f).obj A ⊗ (pull g).obj B ⟶ (pull l).obj C =>
      _ ◁ x ≫ κ.pullMul w₁ w₂ w z) = (whiskerRightIso (κ.iso w₁ A) S).homCongr (κ.iso w C) ∘
        fun z => ((pull φ).obj ((pull f).obj A) ◁ (x ≫ (κ.iso w₂ B).inv) ≫ μ (pull φ) _ _) ≫
          (pull φ).map z := funext fun z => by
    simp only [← tensorHom_id, ← id_tensorHom, Category.assoc, pullMul, Iso.homCongr_apply,
      Function.comp_apply, whiskerRightIso_inv, tensorHom_comp_tensorHom_assoc, Category.id_comp,
      Category.comp_id]
  exact e ▸ (Equiv.comp_bijective _ _).2 hu

end PullbackComp

end SatakeTheory

end

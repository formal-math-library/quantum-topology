import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Morphisms out of tensor products of biproducts

In a preadditive monoidal category, a morphism out of a tensor product of binary biproducts is
determined by its restrictions to the tensor products of the summands.

## Main statements

* `Published3.tensor_biprod_ext`: two factors.
* `Published3.tensor_tensor_biprod_ext`: three factors.
-/

namespace Published3

open CategoryTheory MonoidalCategory Limits

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasBinaryBiproducts C]
  [MonoidalPreadditive C]

/-- A morphism out of a tensor product with a biproduct on the right is determined on the two
summands. -/
theorem whiskerLeft_biprod_ext {W X Y Z : C} {f g : W ⊗ (X ⊞ Y) ⟶ Z}
    (hl : W ◁ biprod.inl ≫ f = W ◁ biprod.inl ≫ g)
    (hr : W ◁ biprod.inr ≫ f = W ◁ biprod.inr ≫ g) : f = g := by
  have h : 𝟙 (W ⊗ (X ⊞ Y)) =
      W ◁ biprod.fst ≫ W ◁ biprod.inl + W ◁ biprod.snd ≫ W ◁ biprod.inr := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← MonoidalPreadditive.whiskerLeft_add, biprod.total, whiskerLeft_id]
  rw [← Category.id_comp f, ← Category.id_comp g, h]
  simp only [Preadditive.add_comp, Category.assoc, hl, hr]

/-- A morphism out of a tensor product with a biproduct on the left is determined on the two
summands. -/
theorem whiskerRight_biprod_ext {W X Y Z : C} {f g : (X ⊞ Y) ⊗ W ⟶ Z}
    (hl : biprod.inl ▷ W ≫ f = biprod.inl ▷ W ≫ g)
    (hr : biprod.inr ▷ W ≫ f = biprod.inr ▷ W ≫ g) : f = g := by
  have h : 𝟙 ((X ⊞ Y) ⊗ W) =
      biprod.fst ▷ W ≫ biprod.inl ▷ W + biprod.snd ▷ W ≫ biprod.inr ▷ W := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight,
      biprod.total, id_whiskerRight]
  rw [← Category.id_comp f, ← Category.id_comp g, h]
  simp only [Preadditive.add_comp, Category.assoc, hl, hr]

/-- A morphism out of a tensor product of two biproducts is determined on the four tensor products
of summands. -/
theorem tensor_biprod_ext {X Y X' Y' Z : C} {f g : (X ⊞ Y) ⊗ (X' ⊞ Y') ⟶ Z}
    (h₁ : (biprod.inl ⊗ₘ biprod.inl) ≫ f = (biprod.inl ⊗ₘ biprod.inl) ≫ g)
    (h₂ : (biprod.inl ⊗ₘ biprod.inr) ≫ f = (biprod.inl ⊗ₘ biprod.inr) ≫ g)
    (h₃ : (biprod.inr ⊗ₘ biprod.inl) ≫ f = (biprod.inr ⊗ₘ biprod.inl) ≫ g)
    (h₄ : (biprod.inr ⊗ₘ biprod.inr) ≫ f = (biprod.inr ⊗ₘ biprod.inr) ≫ g) : f = g := by
  simp only [tensorHom_def', Category.assoc] at h₁ h₂ h₃ h₄
  refine whiskerRight_biprod_ext (whiskerLeft_biprod_ext ?_ ?_) (whiskerLeft_biprod_ext ?_ ?_) <;>
    assumption

/-- A morphism out of a tensor product of three biproducts is determined on the eight tensor
products of summands. -/
theorem tensor_tensor_biprod_ext {X Y X' Y' X'' Y'' Z : C}
    {f g : ((X ⊞ Y) ⊗ (X' ⊞ Y')) ⊗ (X'' ⊞ Y'') ⟶ Z}
    (h₁ : ((biprod.inl ⊗ₘ biprod.inl) ⊗ₘ biprod.inl) ≫ f =
      ((biprod.inl ⊗ₘ biprod.inl) ⊗ₘ biprod.inl) ≫ g)
    (h₂ : ((biprod.inl ⊗ₘ biprod.inl) ⊗ₘ biprod.inr) ≫ f =
      ((biprod.inl ⊗ₘ biprod.inl) ⊗ₘ biprod.inr) ≫ g)
    (h₃ : ((biprod.inl ⊗ₘ biprod.inr) ⊗ₘ biprod.inl) ≫ f =
      ((biprod.inl ⊗ₘ biprod.inr) ⊗ₘ biprod.inl) ≫ g)
    (h₄ : ((biprod.inl ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫ f =
      ((biprod.inl ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫ g)
    (h₅ : ((biprod.inr ⊗ₘ biprod.inl) ⊗ₘ biprod.inl) ≫ f =
      ((biprod.inr ⊗ₘ biprod.inl) ⊗ₘ biprod.inl) ≫ g)
    (h₆ : ((biprod.inr ⊗ₘ biprod.inl) ⊗ₘ biprod.inr) ≫ f =
      ((biprod.inr ⊗ₘ biprod.inl) ⊗ₘ biprod.inr) ≫ g)
    (h₇ : ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inl) ≫ f =
      ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inl) ≫ g)
    (h₈ : ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫ f =
      ((biprod.inr ⊗ₘ biprod.inr) ⊗ₘ biprod.inr) ≫ g) : f = g := by
  have h : 𝟙 ((X ⊞ Y) ⊗ (X' ⊞ Y')) = (biprod.fst ⊗ₘ biprod.fst) ≫ (biprod.inl ⊗ₘ biprod.inl) +
      (biprod.fst ⊗ₘ biprod.snd) ≫ (biprod.inl ⊗ₘ biprod.inr) +
      (biprod.snd ⊗ₘ biprod.fst) ≫ (biprod.inr ⊗ₘ biprod.inl) +
      (biprod.snd ⊗ₘ biprod.snd) ≫ (biprod.inr ⊗ₘ biprod.inr) := by
    refine tensor_biprod_ext ?_ ?_ ?_ ?_ <;> simp
  have key : ∀ {K : C} {F G : ((X ⊞ Y) ⊗ (X' ⊞ Y')) ⊗ K ⟶ Z},
      (biprod.inl ⊗ₘ biprod.inl) ▷ K ≫ F = (biprod.inl ⊗ₘ biprod.inl) ▷ K ≫ G →
      (biprod.inl ⊗ₘ biprod.inr) ▷ K ≫ F = (biprod.inl ⊗ₘ biprod.inr) ▷ K ≫ G →
      (biprod.inr ⊗ₘ biprod.inl) ▷ K ≫ F = (biprod.inr ⊗ₘ biprod.inl) ▷ K ≫ G →
      (biprod.inr ⊗ₘ biprod.inr) ▷ K ≫ F = (biprod.inr ⊗ₘ biprod.inr) ▷ K ≫ G → F = G := by
    intro K F G k₁ k₂ k₃ k₄
    have h' := congrArg (· ▷ K) h
    simp only [id_whiskerRight, MonoidalPreadditive.add_whiskerRight, comp_whiskerRight] at h'
    rw [← Category.id_comp F, ← Category.id_comp G, h']
    simp only [Preadditive.add_comp, Category.assoc, k₁, k₂, k₃, k₄]
  refine whiskerLeft_biprod_ext (key ?_ ?_ ?_ ?_) (key ?_ ?_ ?_ ?_) <;>
    rw [← tensorHom_def_assoc, ← tensorHom_def_assoc] <;> assumption

end Published3

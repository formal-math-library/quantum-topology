import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Crossing pairs with a unit entry

For a braided category with the tensor product monoidal on pairs by the interchange of the middle
factors, an object placed in one of two slots next to the unit crosses a pair by braidings with
each entry.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The passage of an object from the first slot to the second is monoidal. -/
theorem unitPair_tensor (a b : C) :
    tensorμ a (𝟙_ C) b (𝟙_ C) ≫ (a ⊗ b) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (a ⊗ b)).hom ≫
        (λ_ (a ⊗ b)).inv =
      ((ρ_ a).hom ≫ (λ_ a).inv ⊗ₘ (ρ_ b).hom ≫ (λ_ b).inv) ≫ tensorμ (𝟙_ C) a (𝟙_ C) b ≫
        (λ_ (𝟙_ C)).hom ▷ (a ⊗ b) := by
  rw [← rightUnitor_monoidal_assoc, ← cancel_mono (λ_ (a ⊗ b)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← leftUnitor_monoidal, tensorHom_comp_tensorHom]
  simp

/-- Crossing the first entry of a pair by the braiding from the first slot agrees with crossing
the second entry by the inverse braiding from the second slot. -/
theorem unitPair_middle_crossing (b p q : C) :
    tensorμ b (𝟙_ C) p q ≫ ((β_ b p).hom ⊗ₘ ((λ_ q).hom ≫ (ρ_ q).inv)) ≫ tensorδ p q b (𝟙_ C) ≫
        (p ⊗ q) ◁ ((ρ_ b).hom ≫ (λ_ b).inv) =
      ((ρ_ b).hom ≫ (λ_ b).inv) ▷ (p ⊗ q) ≫ tensorμ (𝟙_ C) b p q ≫
        (((λ_ p).hom ≫ (ρ_ p).inv) ⊗ₘ (β_ q b).inv) ≫ tensorδ p q (𝟙_ C) b := by
  simp [tensorμ, tensorδ, braiding_tensorUnit_left, tensorHom_def]
  monoidal

/-- From the first slot the inverse braiding crosses a pair. -/
theorem unitPair_left_crossing (a p q : C) :
    (β_ (p ⊗ q) a).inv ≫ (p ⊗ q) ◁ (ρ_ a).inv =
      (ρ_ a).inv ▷ (p ⊗ q) ≫ tensorμ a (𝟙_ C) p q ≫
        ((β_ p a).inv ⊗ₘ ((λ_ q).hom ≫ (ρ_ q).inv)) ≫ tensorδ p q a (𝟙_ C) := by
  simp [tensorμ, tensorδ, braiding_tensorUnit_left, tensorHom_def]
  monoidal

/-- From the second slot the braiding crosses a pair. -/
theorem unitPair_right_crossing (a p q : C) :
    (β_ a (p ⊗ q)).hom ≫ (p ⊗ q) ◁ (λ_ a).inv =
      (λ_ a).inv ▷ (p ⊗ q) ≫ tensorμ (𝟙_ C) a p q ≫
        (((λ_ p).hom ≫ (ρ_ p).inv) ⊗ₘ (β_ a q).hom) ≫ tensorδ p q (𝟙_ C) a := by
  simp [tensorμ, tensorδ, tensorHom_def]
  monoidal

end Canon

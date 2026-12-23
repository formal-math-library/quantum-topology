/-
A criterion for the separability of an algebra.
-/
import Canon.TensorCat.SeparableAlgebra

/-!
# Separability from a copairing

* `TensorCat.isSeparableAlgebra_of_copairing`: an algebra with a central normalised copairing is
  separable.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace TensorCat

/-- An algebra with a central normalised copairing `b` is separable: `a ↦ a b` is a section of
the multiplication by morphisms of bimodules. -/
theorem isSeparableAlgebra_of_copairing {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {B : C} [MonObj B] (b : 𝟙_ C ⟶ B ⊗ B)
    (hc : (λ_ B).inv ≫ b ▷ B ≫ (α_ B B B).hom ≫ B ◁ μ[B] =
      (ρ_ B).inv ≫ B ◁ b ≫ (α_ B B B).inv ≫ μ[B] ▷ B)
    (hd : b ≫ μ[B] = η[B]) : IsSeparableAlgebra B := by
  refine ⟨(ρ_ B).inv ≫ B ◁ b ≫ (α_ B B B).inv ≫ μ[B] ▷ B, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc, mul_assoc, Iso.inv_hom_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, hd, mul_one, Iso.inv_hom_id]
  · rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight, mul_assoc]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
    monoidal
  · rw [← hc, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp]
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp, mul_assoc]
    monoidal

end TensorCat

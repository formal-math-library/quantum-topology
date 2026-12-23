import Canon.Other.Proofs.Category.BraidedModuleCategory

/-!
# First properties of braided module categories

A braided monoidal category is a braided module category over itself by the double braiding, and
the loop of the unit object is trivial.

## Main definitions

* `Canon.BraidedModuleCategory.regular`: the structure of `A` over itself.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon

universe v u v' u'

variable (A : Type u) [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]

namespace BraidedModuleCategory

/-- A braided monoidal category is a braided module category over itself by the double
braiding. -/
@[instance_reducible]
def regular : BraidedModuleCategory A A where
  loop X m := β_ X m ≪≫ β_ m X
  loop_naturality_left f m := by simp [← BraidedCategory.braiding_naturality_right]
  loop_naturality_right X {_ _} g := by simp [← BraidedCategory.braiding_naturality_left]
  loop_action X Y m := by
    simp
  loop_tensor X Y m := by
    change (β_ (X ⊗ Y) m).hom ≫ (β_ m (X ⊗ Y)).hom =
      ((β_ Y X).inv ≫ (β_ X Y).inv) ▷ m ≫ (α_ X Y m).hom ≫
        X ◁ ((β_ Y m).hom ≫ (β_ m Y).hom) ≫
        ((β_ X (Y ⊗ m)).hom ≫ (β_ (Y ⊗ m) X).hom) ≫ (α_ X Y m).inv
    rw [Category.assoc (β_ X (Y ⊗ m)).hom,
      BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left_assoc]
    simp only [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom,
      comp_whiskerRight, whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc,
      inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]
    rw [← BraidedCategory.yang_baxter_assoc Y m X, ← cancel_epi ((β_ Y X).hom ▷ m)]
    simp only [hom_inv_whiskerRight_assoc]
    rw [← cancel_epi (α_ Y X m).inv]
    simp only [Iso.inv_hom_id_assoc]
    have h := BraidedCategory.yang_baxter_assoc Y X m
      (h := (α_ m X Y).inv ≫ (β_ m X).hom ▷ Y ≫ (α_ X m Y).hom ≫ X ◁ (β_ m Y).hom ≫
        (α_ X Y m).inv)
    simp only [Iso.hom_inv_id_assoc] at h
    exact h

variable {A} {M : Type u'} [Category.{v'} M] [MonoidalLeftAction A M]

/-- The loop of the unit object is trivial. -/
theorem loop_unit [BraidedModuleCategory A M] (m : M) :
    (loop (𝟙_ A) m).hom = 𝟙 _ := by
  have h₁ := loop_naturality_left (λ_ (𝟙_ A)).hom m
  rw [loop_tensor, loop_action] at h₁
  simp [braiding_tensorUnit_right] at h₁
  have hl : (λ_ (𝟙_ A)).inv ⊵ₗ m ≫ (αₗ (𝟙_ A) (𝟙_ A) m).hom ≫ (λₗ (𝟙_ A ⊙ₗ m)).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.leftUnitor_actionHom, ← comp_actionHomLeft, Iso.inv_hom_id,
      id_actionHomLeft]
  have hr : (ρ_ (𝟙_ A)).inv ⊵ₗ m ≫ (αₗ (𝟙_ A) (𝟙_ A) m).hom ≫ (λₗ (𝟙_ A ⊙ₗ m)).hom = 𝟙 _ := by
    rw [← MonoidalLeftAction.leftUnitor_actionHom, ← comp_actionHomLeft,
      show (ρ_ (𝟙_ A)).inv = (λ_ (𝟙_ A)).inv by monoidal, Iso.inv_hom_id, id_actionHomLeft]
  rw [hl, Category.comp_id, reassoc_of% hr, reassoc_of% hr, reassoc_of% hl] at h₁
  exact ((cancel_epi (loop (𝟙_ A) m).hom).1 ((Category.comp_id _).trans h₁)).symm

end BraidedModuleCategory

end Canon

end

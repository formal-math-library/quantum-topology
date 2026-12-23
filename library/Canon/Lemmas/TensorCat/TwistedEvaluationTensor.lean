import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The twisted evaluation of a product

For endomorphisms related as the values of a twist and morphisms `a : A' ⊗ A ⟶ 𝟙`, `b : U' ⊗ U ⟶ 𝟙`, the nested morphism of
`U' ⊗ A'` with `A ⊗ U`, turned round by the twisted braiding of `A ⊗ U`, is the nest of the two
turned morphisms.

* `TensorCat.tensor_twistedEvaluation`: that identity.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of a product with a product, followed by nested morphisms to the unit. -/
theorem braiding_comp_nested {A U A' U' : C} (a : A' ⊗ A ⟶ 𝟙_ C) (b : U' ⊗ U ⟶ 𝟙_ C) :
    (β_ (A ⊗ U) (U' ⊗ A')).hom ≫ 𝟙 _ ⊗≫ U' ◁ a ▷ U ⊗≫ b =
      ((β_ U A).inv ≫ (β_ A U).inv) ▷ (U' ⊗ A') ⊗≫
        A ◁ ((β_ U U').hom ≫ b) ▷ A' ⊗≫ ((β_ A A').hom ≫ a) := by
  have ea : A ◁ (β_ U A').hom ≫ (α_ A A' U).inv ≫ ((β_ A A').hom ≫ a) ▷ U =
      (α_ A U A').inv ≫ (β_ U A).inv ▷ A' ≫ (α_ U A A').hom ≫
        U ◁ ((β_ A A').hom ≫ a) ⊗≫ 𝟙 (𝟙_ C ⊗ U) := by
    have n := braiding_naturality_right U ((β_ A A').hom ≫ a)
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at n
    rw [← cancel_epi (((α_ U A A').inv ≫ (β_ U A).hom ▷ A' ≫ (α_ A U A').hom))]
    simp only [Category.assoc, monoidalComp, MonoidalCoherence.iso]
    simpa using n.symm
  have eb : U ◁ (β_ A U').hom ≫ (α_ U U' A).inv ≫ ((β_ U U').hom ≫ b) ▷ A =
      (α_ U A U').inv ≫ (β_ A U).inv ▷ U' ≫ (α_ A U U').hom ≫
        A ◁ ((β_ U U').hom ≫ b) ⊗≫ 𝟙 (𝟙_ C ⊗ A) := by
    have n := braiding_naturality_right A ((β_ U U').hom ≫ b)
    rw [braiding_tensorUnit_right, braiding_tensor_right_hom] at n
    rw [← cancel_epi (((α_ A U U').inv ≫ (β_ A U).hom ▷ U' ≫ (α_ U A U').hom))]
    simp only [Category.assoc, monoidalComp, MonoidalCoherence.iso]
    simpa using n.symm
  calc _ = 𝟙 _ ⊗≫ A ◁ (β_ U U').hom ▷ A' ⊗≫ A ◁ U' ◁ (β_ U A').hom ⊗≫
          (β_ A U').hom ▷ (A' ⊗ U) ⊗≫ U' ◁ ((β_ A A').hom ≫ a) ▷ U ⊗≫ b := by
        rw [braiding_tensor_left_hom, braiding_tensor_right_hom U, braiding_tensor_right_hom A]
        simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ U U').hom ▷ A' ⊗≫
          ((A ⊗ U') ◁ (β_ U A').hom ≫ (β_ A U').hom ▷ (A' ⊗ U)) ⊗≫
          U' ◁ ((β_ A A').hom ≫ a) ▷ U ⊗≫ b := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ U U').hom ▷ A' ⊗≫ (β_ A U').hom ▷ (U ⊗ A') ⊗≫
          U' ◁ (A ◁ (β_ U A').hom ≫ (α_ A A' U).inv ≫ ((β_ A A').hom ≫ a) ▷ U) ⊗≫ b := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ (A ⊗ U) U').hom ≫ U' ◁ (β_ U A).inv) ▷ A' ⊗≫
          ((U' ⊗ U) ◁ ((β_ A A').hom ≫ a) ≫ b ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [ea, braiding_tensor_left_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ U A).inv ▷ (U' ⊗ A') ⊗≫
          ((U ◁ (β_ A U').hom) ⊗≫ ((β_ U U').hom ≫ b) ▷ A) ▷ A' ⊗≫ ((β_ A A').hom ≫ a) := by
        rw [← braiding_naturality_left, whisker_exchange, braiding_tensor_left_hom]
        monoidal
    _ = 𝟙 _ ⊗≫ (β_ U A).inv ▷ (U' ⊗ A') ⊗≫
          (U ◁ (β_ A U').hom ≫ (α_ U U' A).inv ≫ ((β_ U U').hom ≫ b) ▷ A) ▷ A' ⊗≫
          ((β_ A A').hom ≫ a) := by monoidal
    _ = _ := by rw [eb]; monoidal

/-- The twisted evaluation of a product is the nest of the twisted evaluations of the factors,
for endomorphisms related as the values of a twist. -/
theorem tensor_twistedEvaluation {A U A' U' : C} {t : A ⊗ U ⟶ A ⊗ U} {tA : A ⟶ A} {tU : U ⟶ U}
    (hr : t = (β_ A U).hom ≫ (β_ U A).hom ≫ (tA ⊗ₘ tU))
    (a : A' ⊗ A ⟶ 𝟙_ C) (b : U' ⊗ U ⟶ 𝟙_ C) :
    t ▷ (U' ⊗ A') ≫ (β_ (A ⊗ U) (U' ⊗ A')).hom ≫ 𝟙 _ ⊗≫ U' ◁ a ▷ U ⊗≫ b =
      𝟙 _ ⊗≫ A ◁ (tU ▷ U' ≫ (β_ U U').hom ≫ b) ▷ A' ⊗≫
        (tA ▷ A' ≫ (β_ A A').hom ≫ a) := by
  have hm : (tA ⊗ₘ tU) ≫ (β_ U A).inv ≫ (β_ A U).inv =
      ((β_ U A).inv ≫ (β_ A U).inv) ≫ (tA ⊗ₘ tU) := by
    rw [reassoc_of% braiding_inv_naturality tA tU, braiding_inv_naturality, Category.assoc]
  rw [braiding_comp_nested]
  calc _ = (t ≫ (β_ U A).inv ≫ (β_ A U).inv) ▷ (U' ⊗ A') ⊗≫
        A ◁ ((β_ U U').hom ≫ b) ▷ A' ⊗≫ ((β_ A A').hom ≫ a) := by monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (tU ▷ U') ▷ A' ⊗≫ (tA ▷ (U ⊗ U') ≫
        A ◁ ((β_ U U').hom ≫ b)) ▷ A' ⊗≫ ((β_ A A').hom ≫ a) := by
      rw [hr, Category.assoc, Category.assoc, hm]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [MonoidalCategory.tensorHom_def']
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

end TensorCat

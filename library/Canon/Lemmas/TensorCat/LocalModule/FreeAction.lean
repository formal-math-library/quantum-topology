import Canon.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The action of an algebra on a free module, and sums of module maps

For an algebra `A` of a monoidal category and an object `X`, the object `X ⊗ A` carries the
action `(X ⊗ A) ⊗ A ⟶ X ⊗ (A ⊗ A) ⟶ X ⊗ A` by multiplication.  This file proves its laws: it
is unital and associative, and in a braided category it is unchanged by the double braiding
with `A` when `A` is commutative and `X` centralizes `A`.  It also proves that the morphisms
commuting with two given actions are closed under the additive and the linear operations of a
preadditive, respectively linear, monoidal category.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj BraidedCategory

namespace TensorCat

namespace LocalMod

section Free

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A] (X : C)

/-- The unit of `A` acts trivially on `X ⊗ A`. -/
theorem free_act_one :
    (X ⊗ A) ◁ η[A] ≫ (α_ X A A).hom ≫ X ◁ μ[A] = (ρ_ (X ⊗ A)).hom := by
  rw [tensor_whiskerLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp, MonObj.mul_one, MonoidalCategory.whiskerLeft_rightUnitor,
    Iso.hom_inv_id_assoc]

/-- The action of `A` on `X ⊗ A` is associative. -/
theorem free_act_mul :
    (X ⊗ A) ◁ μ[A] ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (α_ (X ⊗ A) A A).inv ≫ ((α_ X A A).hom ≫ X ◁ μ[A]) ▷ A ≫
        (α_ X A A).hom ≫ X ◁ μ[A] := by
  rw [tensor_whiskerLeft, comp_whiskerRight, whisker_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp, ← whiskerLeft_comp X, MonObj.mul_assoc, whiskerLeft_comp,
    whiskerLeft_comp, whiskerLeft_comp, pentagon_assoc, Iso.inv_hom_id_assoc]

variable [BraidedCategory C] [IsCommMonObj A]

/-- The double braiding with `A` does not change the action of `A` on `X ⊗ A` when `X`
centralizes `A`. -/
theorem free_act_local (h : Centralize X A) :
    (β_ (X ⊗ A) A).hom ≫ (β_ A (X ⊗ A)).hom ≫ (α_ X A A).hom ≫ X ◁ μ[A] =
      (α_ X A A).hom ≫ X ◁ μ[A] := by
  have h' : (β_ X A).hom ≫ (β_ A X).hom = 𝟙 (X ⊗ A) := h
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
  rw [← comp_whiskerRight_assoc, h', id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp, ← whiskerLeft_comp, IsCommMonObj.mul_comm, IsCommMonObj.mul_comm]

end Free

section Additive

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] {A X Y : C} (a : X ⊗ A ⟶ X) (b : Y ⊗ A ⟶ Y)

/-- The zero morphism commutes with any two actions. -/
theorem intertwine_zero : a ≫ (0 : X ⟶ Y) = (0 : X ⟶ Y) ▷ A ≫ b := by
  rw [Limits.comp_zero, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

variable {a b}

/-- A sum of morphisms commuting with two actions commutes with them. -/
theorem intertwine_add {f g : X ⟶ Y} (hf : a ≫ f = f ▷ A ≫ b) (hg : a ≫ g = g ▷ A ≫ b) :
    a ≫ (f + g) = (f + g) ▷ A ≫ b := by
  rw [Preadditive.comp_add, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, hf, hg]

/-- The negative of a morphism commuting with two actions commutes with them. -/
theorem intertwine_neg {f : X ⟶ Y} (hf : a ≫ f = f ▷ A ≫ b) : a ≫ (-f) = (-f) ▷ A ≫ b := by
  have h := ((tensoringRight C).obj A).map_neg (f := f)
  dsimp at h
  rw [h, Preadditive.comp_neg, Preadditive.neg_comp, hf]

/-- A scalar multiple of a morphism commuting with two actions commutes with them. -/
theorem intertwine_smul {k : Type w} [Semiring k] [Linear k C] [MonoidalLinear k C] (r : k)
    {f : X ⟶ Y} (hf : a ≫ f = f ▷ A ≫ b) : a ≫ (r • f) = (r • f) ▷ A ≫ b := by
  rw [Linear.comp_smul, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, hf]

end Additive

end LocalMod

end TensorCat

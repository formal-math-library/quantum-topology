import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Putting the second of two objects in front

The transition between two objects which jump one after the other: the second comes to the front
beneath the first when the first is in front of it, and otherwise the first goes back beneath it.

## Main definitions

* `Canon.passToFront`: the braiding which puts the second of two objects in front.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The second object is put in front: beneath the first, if the first really is in front of it,
and otherwise by letting the first go back beneath it. -/
def passToFront (s : Prop) [Decidable s] (x y : C) : x ⊗ y ≅ y ⊗ x :=
  if s then (β_ y x).symm else β_ x y

theorem passToFront_pos {s : Prop} [Decidable s] (h : s) (x y : C) :
    passToFront s x y = (β_ y x).symm :=
  if_pos h

theorem passToFront_neg {s : Prop} [Decidable s] (h : ¬s) (x y : C) :
    passToFront s x y = β_ x y :=
  if_neg h

theorem passToFront_hom_natural (s : Prop) [Decidable s] {x x' y y' : C} (f : x ⟶ x')
    (f' : y ⟶ y') :
    (f ⊗ₘ f') ≫ (passToFront s x' y').hom = (passToFront s x y).hom ≫ (f' ⊗ₘ f) := by
  unfold passToFront
  split
  · exact BraidedCategory.braiding_inv_naturality f f'
  · exact BraidedCategory.braiding_naturality f f'

theorem passToFront_inv_natural (s : Prop) [Decidable s] {x x' y y' : C} (f : x ⟶ x')
    (f' : y ⟶ y') :
    (f' ⊗ₘ f) ≫ (passToFront s x' y').inv = (passToFront s x y).inv ≫ (f ⊗ₘ f') := by
  rw [Iso.comp_inv_eq, Category.assoc, passToFront_hom_natural, Iso.inv_hom_id_assoc]

end Canon

end

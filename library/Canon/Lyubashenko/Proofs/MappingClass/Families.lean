/-
Groups of automorphisms beside other objects.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Moves
import Mathlib.CategoryTheory.Conj
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Automorphisms beside other objects

The group of automorphisms of an object acts beside others.

## Main definitions

* `Lyubashenko.MappingClass.onLeft`, `Lyubashenko.MappingClass.onRight`: an automorphism beside an
  object.
* `Lyubashenko.MappingClass.carry`: an automorphism carried along an isomorphism.
-/

universe v u

namespace Lyubashenko.MappingClass

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An automorphism of `X`, on the left of `Z`. -/
def onLeft (X Z : C) : (End X)ˣ →* (End (X ⊗ Z))ˣ :=
  Units.map
    { toFun := fun f => End.of (f.asHom ▷ Z)
      map_one' := id_whiskerRight X Z
      map_mul' := fun f g => comp_whiskerRight g.asHom f.asHom Z }

/-- An automorphism of `X`, on the right of `U`. -/
def onRight (U X : C) : (End X)ˣ →* (End (U ⊗ X))ˣ :=
  Units.map
    { toFun := fun f => End.of (U ◁ f.asHom)
      map_one' := MonoidalCategory.whiskerLeft_id U X
      map_mul' := fun f g => MonoidalCategory.whiskerLeft_comp U g.asHom f.asHom }

/-- An automorphism of `X`, carried along an isomorphism. -/
def carry {X Y : C} (e : X ≅ Y) : (End X)ˣ →* (End Y)ˣ :=
  Units.map e.conj.toMonoidHom

/-- An automorphism as a unit of the endomorphisms. -/
def unitOfIso {X : C} (e : X ≅ X) : (End X)ˣ :=
  ⟨e.hom, e.inv, e.inv_hom_id, e.hom_inv_id⟩

theorem onLeft_val {X Z : C} (x : (End X)ˣ) : (onLeft X Z x).1.asHom = x.1.asHom ▷ Z := rfl

theorem onRight_val {U X : C} (x : (End X)ˣ) : (onRight U X x).1.asHom = U ◁ x.1.asHom := rfl

omit [MonoidalCategory C] in
theorem carry_val {X Y : C} (e : X ≅ Y) (x : (End X)ˣ) :
    (carry e x).1.asHom = e.inv ≫ x.1.asHom ≫ e.hom := rfl

omit [MonoidalCategory C] in
/-- Units with the same morphism are equal. -/
theorem units_ext {X : C} {x y : (End X)ˣ} (h : x.1.asHom = y.1.asHom) : x = y :=
  Units.ext h

omit [MonoidalCategory C] in
/-- Units whose morphisms commute commute. -/
theorem commute_of_asHom {X : C} {x y : (End X)ˣ}
    (h : x.1.asHom ≫ y.1.asHom = y.1.asHom ≫ x.1.asHom) : Commute x y :=
  Units.ext h.symm

omit [MonoidalCategory C] in
/-- Units whose morphisms braid braid. -/
theorem braids_of_asHom {X : C} {x y : (End X)ˣ}
    (h : x.1.asHom ≫ y.1.asHom ≫ x.1.asHom = y.1.asHom ≫ x.1.asHom ≫ y.1.asHom) : Braids x y :=
  Units.ext h

/-- Automorphisms of separate factors commute. -/
theorem commute_onLeft_onRight {X Y : C} (x : (End X)ˣ) (y : (End Y)ˣ) :
    Commute (onLeft X Y x) (onRight X Y y) :=
  commute_of_asHom (whisker_exchange _ _).symm

end Lyubashenko.MappingClass

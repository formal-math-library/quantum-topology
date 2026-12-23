import Canon.Other.Proofs.Category.Fusion.Component
import Canon.TensorCat.ComponentCategory

/-!
# The monoidal category of a component of the unit object

For an indecomposable direct summand `U` of the unit object of an abelian monoidal category, the
proofs make the category of the objects that `U` fixes a monoidal category with unit object `U`.  It
is the official one of `U` as a retract of the unit object.

## Main definitions

* `Published3.Links.ComponentUnitors.equivalence`: the isomorphism of the two categories.
* `Published3.Links.ComponentUnitors.monoidal`: it is monoidal, with identities as constraints.

## Main results

* `Published3.Links.ComponentUnitors.leftUnitorIso_eq`, `rightUnitorIso_eq`: the two monoidal
  categories have the same unit constraints.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published3.Links.ComponentUnitors

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] (U : Canon.UnitComponent C)

/-- An indecomposable direct summand of the unit object as a retract of it. -/
noncomputable def retract : Retract U.obj (𝟙_ C) :=
  ⟨U.ι, U.retraction, U.ι_retraction⟩

/-- The official category of the objects on which the idempotent of a direct summand of the unit
object acts as the identity. -/
abbrev Component : Type _ :=
  (componentSubcategory ((retract U).r ≫ (retract U).i)
    ((retract U).r ≫ (retract U).i)).FullSubcategory

/-- The two categories of objects that a direct summand of the unit object fixes are isomorphic,
with the same objects and morphisms of `C`. -/
noncomputable def equivalence : U.prop.FullSubcategory ≌ Component U where
  functor := ObjectProperty.ιOfLE fun X hX => (U.prop_iff X).1 hX
  inverse := ObjectProperty.ιOfLE fun X hX => (U.prop_iff X).2 hX
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The isomorphism of the two categories is monoidal, with identities as constraints. -/
noncomputable def monoidal : (equivalence U).functor.CoreMonoidal where
  εIso := Iso.refl _
  μIso _ _ := Iso.refl _
  μIso_hom_natural_left f X := (Category.comp_id _).trans (Category.id_comp _).symm
  μIso_hom_natural_right X f := (Category.comp_id _).trans (Category.id_comp _).symm
  associativity X Y Z := ObjectProperty.hom_ext _ <| by
    change 𝟙 (X.obj ⊗ Y.obj) ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 _ ≫ 𝟙 _
    simp
  left_unitality X := ObjectProperty.hom_ext _ <| by
    change (U.leftUnitorIso X).hom = 𝟙 U.obj ▷ X.obj ≫ 𝟙 _ ≫ (U.leftUnitorIso X).hom
    simp
  right_unitality X := ObjectProperty.hom_ext _ <| by
    change (U.rightUnitorIso X).hom = X.obj ◁ 𝟙 U.obj ≫ 𝟙 _ ≫ (U.rightUnitorIso X).hom
    simp

variable (X : U.prop.FullSubcategory)

/-- **The left unit constraint** of the proofs is that of the official monoidal category. -/
theorem leftUnitorIso_eq :
    (U.leftUnitorIso X).hom = (λ_ ((equivalence U).functor.obj X)).hom.hom :=
  rfl

/-- **The right unit constraint** of the proofs is that of the official monoidal category. -/
theorem rightUnitorIso_eq :
    (U.rightUnitorIso X).hom = (ρ_ ((equivalence U).functor.obj X)).hom.hom :=
  rfl

end Published3.Links.ComponentUnitors

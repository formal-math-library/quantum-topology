/-
Concrete 2-categories as strict 2-categories over the 2-category of categories.
-/
import Canon.FieldTheoryResults.ConcreteTwoCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
import Mathlib.CategoryTheory.Category.Cat

/-!
# Concrete 2-categories over the 2-category of categories

A concrete 2-category is a strict 2-category in Mathlib's sense, with a strict 2-functor to the
2-category of categories that is faithful on 2-morphisms.

## Main definitions

* `FurtherNotions.ConcreteTwoCategory.bicategory`: the 2-category.
* `FurtherNotions.ConcreteTwoCategory.forget`: the forgetful 2-functor.
-/

noncomputable section

namespace FurtherNotions.ConcreteTwoCategory

universe u v

open CategoryTheory Bicategory FieldTheoryResults

variable (K : FieldTheoryResults.ConcreteTwoCategory.{u, v})

/-- The 2-morphisms between two morphisms, as a category. -/
@[instance_reducible]
def homCategory (X Y : K.Obj) : Category (X ⟶ Y) where
  Hom f g := { α : f.toFunctor ⟶ g.toFunctor // K.IsTwoCell f.str g.str α }
  id f := ⟨𝟙 f.toFunctor, K.twoCell_id f.str⟩
  comp α β := ⟨α.1 ≫ β.1, K.twoCell_comp α.2 β.2⟩

attribute [local instance] homCategory

/-- Equal structures are related by the identity. -/
theorem isTwoCell_of_eq {C D : Type u} [Category.{v} C] [Category.{v} D] {S : K.Str C}
    {T : K.Str D} {F : C ⥤ D} {a b : K.MapStr S T F} (h : a = b) : K.IsTwoCell a b (𝟙 F) := by
  subst h
  exact K.twoCell_id a

/-- A concrete 2-category as a bicategory. -/
@[instance_reducible]
def bicategory : Bicategory K.Obj where
  toCategoryStruct := inferInstance
  homCategory X Y := homCategory K X Y
  whiskerLeft f _ _ η := ⟨f.toFunctor.whiskerLeft η.1, K.twoCell_whiskerLeft f.str η.2⟩
  whiskerRight η h := ⟨Functor.whiskerRight η.1 h.toFunctor, K.twoCell_whiskerRight η.2 h.str⟩
  associator f g h :=
    { hom := ⟨𝟙 _, isTwoCell_of_eq K (K.compStr_assoc f.str g.str h.str)⟩
      inv := ⟨𝟙 _, isTwoCell_of_eq K (K.compStr_assoc f.str g.str h.str).symm⟩
      hom_inv_id := Subtype.ext (Category.id_comp _)
      inv_hom_id := Subtype.ext (Category.id_comp _) }
  leftUnitor f :=
    { hom := ⟨𝟙 _, isTwoCell_of_eq K (K.id_compStr f.str)⟩
      inv := ⟨𝟙 _, isTwoCell_of_eq K (K.id_compStr f.str).symm⟩
      hom_inv_id := Subtype.ext (Category.id_comp _)
      inv_hom_id := Subtype.ext (Category.id_comp _) }
  rightUnitor f :=
    { hom := ⟨𝟙 _, isTwoCell_of_eq K (K.compStr_id f.str)⟩
      inv := ⟨𝟙 _, isTwoCell_of_eq K (K.compStr_id f.str).symm⟩
      hom_inv_id := Subtype.ext (Category.id_comp _)
      inv_hom_id := Subtype.ext (Category.id_comp _) }
  whiskerLeft_id _ _ := Subtype.ext (by ext; rfl)
  whiskerLeft_comp _ _ _ _ _ _ := Subtype.ext (by ext; rfl)
  id_whiskerLeft _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp; rfl)
  comp_whiskerLeft _ _ _ _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)
  id_whiskerRight _ g := Subtype.ext (by ext x; exact g.toFunctor.map_id _)
  comp_whiskerRight _ _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)
  whiskerRight_id _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp; rfl)
  whiskerRight_comp _ _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)
  whisker_assoc _ _ _ _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)
  whisker_exchange _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)
  pentagon _ _ _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)
  triangle _ _ := Subtype.ext (by ext x; dsimp only [CategoryStruct.comp]; simp)

attribute [local instance] bicategory

/-- A 2-morphism from an equality is the identity transformation. -/
theorem eqToHom_val {X Y : K.Obj} {f g : X ⟶ Y} (h : f = g) :
    (eqToHom h : f ⟶ g).1 = eqToHom (congrArg FieldTheoryResults.ConcreteTwoCategory.Hom.toFunctor h) := by
  subst h
  rfl

/-- **A concrete 2-category is a strict 2-category.** -/
theorem strict : Bicategory.Strict K.Obj where
  id_comp f := Category.id_comp f
  comp_id f := Category.comp_id f
  assoc f g h := Category.assoc f g h
  leftUnitor_eqToIso f := Iso.ext (Subtype.ext (by
    rw [eqToIso.hom, eqToHom_val]; rfl))
  rightUnitor_eqToIso f := Iso.ext (Subtype.ext (by
    rw [eqToIso.hom, eqToHom_val]; rfl))
  associator_eqToIso f g h := Iso.ext (Subtype.ext (by
    rw [eqToIso.hom, eqToHom_val]; rfl))

/-- The forgetful 2-functor to the 2-category of categories. -/
def forget : StrictPseudofunctor K.Obj Cat.{v, u} :=
  haveI := strict K
  .mk'' {
    obj X := Cat.of X.carrier
    map f := f.toFunctor.toCatHom
    map₂ α := α.1.toCatHom₂
    map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
    map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm }

end FurtherNotions.ConcreteTwoCategory

end

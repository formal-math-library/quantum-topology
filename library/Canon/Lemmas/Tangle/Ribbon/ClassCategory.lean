import Canon.Lemmas.Tangle.Ribbon.StackingComp
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The monoidal category of classes of framed tangles

The classes of framed tangles between sign words are the morphisms of a category on the sign
words: the composition is `TangleB.FramedHom.comp` and the identities are the classes of the
vertical strands (`TangleB.FramedHom.category`).  With the concatenation of words and the tensor
product `TangleB.FramedHom.tensor` of classes it is a monoidal category
(`TangleB.FramedHom.monoidal`), whose associators and unitors are identities up to the equalities
between the words.  The identity map on classes is then a class map
(`TangleB.FramedHom.isClassMap_id`), so the property `TangleB.FramedHom.IsClassMap` holds for some
monoidal category (`TangleB.FramedHom.exists_isClassMap`).
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FramedHom

/-- The category of classes of framed tangles: the objects are the sign words, the morphisms
from `v` to `w` are the classes of framed tangles from `v` to `w`, the composition is the
composition of classes and the identities are the classes of the vertical strands. -/
@[reducible] noncomputable def category : Category.{0} (List Bool) where
  Hom v w := FramedHom v w
  id v := strands v
  comp f g := comp f g
  id_comp := strands_comp
  comp_id := comp_strands
  assoc := comp_assoc

attribute [local instance] category

/-- The morphism of the category of classes that an equality of two words gives is the class
of the vertical strands on the first word. -/
theorem eqToHom_eq_mk {x y : List Bool} (h : x = y) :
    (eqToHom h : x ⟶ y) = mk (FramedTangleB.strands x)
      ⟨TangleB.strands_botWord x, (TangleB.strands_topWord x).trans h⟩ := by
  subst h
  rfl

/-- The morphism of the category of classes that an equality of two words gives is the class
of the vertical strands on the second word. -/
theorem eqToHom_eq_mk' {x y : List Bool} (h : x = y) :
    (eqToHom h : x ⟶ y) = mk (FramedTangleB.strands y)
      ⟨(TangleB.strands_botWord y).trans h.symm, TangleB.strands_topWord y⟩ := by
  subst h
  rfl

/-- Morphisms of the category of classes between words that are equal, but not by definition,
are equal up to these equalities as soon as they are heterogeneously equal. -/
theorem comp_eqToHom_of_heq {x y x' y' : List Bool} {f : FramedHom x y} {g : FramedHom x' y'}
    (h : HEq f g) (hx : x = x') (hy : y = y') :
    (f : x ⟶ y) ≫ eqToHom hy = eqToHom hx ≫ (g : x' ⟶ y') := by
  subst hx hy
  rw [eq_of_heq h, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The tensor product of the morphism of an equality of words with vertical strands is the
morphism of an equality of words. -/
theorem tensor_eqToHom_strands {x y : List Bool} (h : x = y) (z : List Bool) :
    tensor (eqToHom h : x ⟶ y) (strands z) =
      (eqToHom (congrArg (· ++ z) h) : x ++ z ⟶ y ++ z) := by
  subst h
  exact tensor_strands x z

/-- The tensor product of vertical strands with the morphism of an equality of words is the
morphism of an equality of words. -/
theorem tensor_strands_eqToHom (z : List Bool) {x y : List Bool} (h : x = y) :
    tensor (strands z) (eqToHom h : x ⟶ y) =
      (eqToHom (congrArg (z ++ ·) h) : z ++ x ⟶ z ++ y) := by
  subst h
  exact tensor_strands z x

/-- The tensor product of the category of classes of framed tangles: concatenation of sign
words and the tensor product of classes, with the empty word as unit; the associators and the
unitors are the morphisms of the equalities between the words. -/
@[reducible] noncomputable def monoidalStruct : MonoidalCategoryStruct (List Bool) where
  tensorObj v w := v ++ w
  tensorHom f g := tensor f g
  whiskerLeft v _ _ f := tensor (strands v) f
  whiskerRight f w := tensor f (strands w)
  tensorUnit := []
  associator u v w := eqToIso (List.append_assoc u v w)
  leftUnitor v := Iso.refl v
  rightUnitor v := eqToIso (List.append_nil v)

attribute [local instance] monoidalStruct

/-- The classes of framed tangles form a monoidal category on the sign words. -/
@[reducible] noncomputable def monoidal : MonoidalCategory (List Bool) :=
  MonoidalCategory.ofTensorHom (C := List Bool)
    (id_tensorHom_id := tensor_strands)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (tensor_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := fun f₁ f₂ f₃ =>
      comp_eqToHom_of_heq (tensor_assoc f₁ f₂ f₃) (List.append_assoc _ _ _)
        (List.append_assoc _ _ _))
    (leftUnitor_naturality := fun f =>
      (Category.comp_id _).trans ((strands_nil_tensor f).trans (Category.id_comp _).symm))
    (rightUnitor_naturality := fun f =>
      comp_eqToHom_of_heq (tensor_strands_nil f) (List.append_nil _) (List.append_nil _))
    (pentagon := fun W X Y Z => by
      show tensor (eqToHom (List.append_assoc W X Y)) (strands Z) ≫
          eqToHom (List.append_assoc W (X ++ Y) Z) ≫
            tensor (strands W) (eqToHom (List.append_assoc X Y Z)) =
        eqToHom (List.append_assoc (W ++ X) Y Z) ≫ eqToHom (List.append_assoc W X (Y ++ Z))
      rw [tensor_eqToHom_strands, tensor_strands_eqToHom, eqToHom_trans, eqToHom_trans,
        eqToHom_trans])
    (triangle := fun X Y => by
      show eqToHom (List.append_assoc X [] Y) ≫ tensor (strands X) (strands Y) =
        tensor (eqToHom (List.append_nil X)) (strands Y)
      rw [tensor_eqToHom_strands]
      exact (congrArg (eqToHom (List.append_assoc X [] Y) ≫ ·) (tensor_strands X Y)).trans
        (Category.comp_id _))

attribute [local instance] monoidal

/-- On the monoidal category of classes of framed tangles, the identity map on classes is a
class map. -/
theorem isClassMap_id : IsClassMap fun {v w : List Bool} (f : v ⟶ w) => (f : FramedHom v w) :=
  ⟨fun _ _ => rfl, rfl, fun _ _ => Function.bijective_id, fun _ => isClassOf_mk _ _,
    fun f g h => isComp_iff f g h, fun f g h => isTensor_iff f g h,
    fun u v w => ⟨_, eqToHom_eq_mk (List.append_assoc u v w)⟩, fun _ => isClassOf_mk _ _,
    fun v => ⟨_, eqToHom_eq_mk' (List.append_nil v)⟩⟩

/-- **The classes of framed tangles are the morphisms of a monoidal category.**  Some category
structure on the sign words, with a monoidal structure, has a class map: its morphisms are the
classes of framed tangles, its composition is stacking, its tensor product is juxtaposition, and
its identities, associators and unitors are the classes of vertical strands. -/
theorem exists_isClassMap :
    ∃ (_ : Category.{0} (List Bool)) (_ : MonoidalCategory (List Bool))
      (cls : ∀ {v w : List Bool}, (v ⟶ w) → FramedHom v w), IsClassMap cls :=
  ⟨category, monoidal, _, isClassMap_id⟩

end FramedHom

end TangleB

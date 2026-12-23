/-
The indiscrete monoidal category on the integers, acting trivially on a category with one
object whose automorphisms are the two signs.
-/
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# An action with many isomorphisms between different objects

`IndiscreteInt` is the category on the integers with exactly one morphism between any two
objects, monoidal under addition.  It acts trivially, on the left and on the right, on the
category `SignObj` with one object and endomorphisms `ℤˣ`.  As any two objects of
`IndiscreteInt` are isomorphic, a natural family of morphisms indexed by them is constant.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The objects of the indiscrete monoidal category on the integers. -/
structure IndiscreteInt where
  /-- The underlying integer. -/
  val : ℤ

/-- The category with one object whose endomorphisms are the two signs. -/
inductive SignObj
  | star

namespace IndiscreteInt

instance instCategory : Category IndiscreteInt where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()

instance instSubsingletonHom (a b : IndiscreteInt) : Subsingleton (a ⟶ b) :=
  inferInstanceAs (Subsingleton Unit)

/-- The unique morphism between two objects. -/
def hom (a b : IndiscreteInt) : a ⟶ b := ()

/-- The unique isomorphism between two objects. -/
def iso (a b : IndiscreteInt) : a ≅ b where
  hom := hom a b
  inv := hom b a

instance instMonoidalCategoryStruct : MonoidalCategoryStruct IndiscreteInt where
  tensorObj a b := ⟨a.val + b.val⟩
  whiskerLeft _ _ _ _ := ()
  whiskerRight _ _ := ()
  tensorUnit := ⟨0⟩
  associator _ _ _ := iso _ _
  leftUnitor _ := iso _ _
  rightUnitor _ := iso _ _

/-- The tensor product adds the underlying integers. -/
@[simp]
theorem val_tensorObj (a b : IndiscreteInt) : (a ⊗ b).val = a.val + b.val :=
  rfl

/-- The unit object is zero. -/
@[simp]
theorem val_tensorUnit : (𝟙_ IndiscreteInt).val = 0 :=
  rfl

instance instMonoidalCategory : MonoidalCategory IndiscreteInt where
  tensorHom_def _ _ := Subsingleton.elim _ _
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

end IndiscreteInt

namespace SignObj

open IndiscreteInt

instance instCategory : Category SignObj where
  Hom _ _ := ℤˣ
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

/-- The endomorphism of the object given by a sign. -/
def ofSign (s : ℤˣ) : star ⟶ star := s

/-- The sign of a morphism. -/
def sign {a b : SignObj} (f : a ⟶ b) : ℤˣ := f

/-- A morphism is determined by its sign. -/
theorem hom_ext {a b : SignObj} {f g : a ⟶ b} (h : sign f = sign g) : f = g := h

/-- The sign of a composite is the product of the signs. -/
@[simp]
theorem sign_comp {a b c : SignObj} (f : a ⟶ b) (g : b ⟶ c) :
    sign (f ≫ g) = sign f * sign g :=
  rfl

/-- The sign of an identity is `1`. -/
@[simp]
theorem sign_id (a : SignObj) : sign (𝟙 a) = 1 := rfl

/-- The automorphism of the object given by a sign. -/
def isoOfSign (s : ℤˣ) : star ≅ star where
  hom := ofSign s
  inv := ofSign s
  hom_inv_id := by rcases Int.units_eq_one_or s with rfl | rfl <;> rfl
  inv_hom_id := by rcases Int.units_eq_one_or s with rfl | rfl <;> rfl

/-- The sign of the automorphism given by a sign. -/
@[simp]
theorem sign_isoOfSign (s : ℤˣ) : sign (isoOfSign s).hom = s := rfl

instance instMonoidalLeftAction : MonoidalLeftAction IndiscreteInt SignObj where
  actionObj _ m := m
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ g := g
  actionAssocIso _ _ m := Iso.refl m
  actionUnitIso m := Iso.refl m
  actionHom_def := by intros; simp
  actionAssocIso_hom_naturality := by intros; simp

instance instMonoidalRightAction : MonoidalRightAction IndiscreteInt SignObj where
  actionObj m _ := m
  actionHomLeft g _ := g
  actionHomRight m _ _ _ := 𝟙 m
  actionAssocIso m _ _ := Iso.refl m
  actionUnitIso m := Iso.refl m
  actionHom_def := by intros; simp
  actionAssocIso_hom_naturality := by intros; simp

end SignObj

end TensorCat

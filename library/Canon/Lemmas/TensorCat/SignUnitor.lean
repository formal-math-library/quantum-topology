/-
A monoidal category with one object whose unit isomorphisms are not identities.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Tactic.Ring

/-!
# A monoidal category with unit isomorphisms `-1`

`TensorCat.SignUnitor` has one object; its endomorphisms are the integers, composed by
multiplication.  The tensor product of morphisms is multiplication as well, the associator is
the identity, and the two unit isomorphisms are the integer `-1`.  The triangle identity
reads `-1 = -1` and the pentagon `1 = 1`, so this is a monoidal category.  Its tensor product
of objects is associative and unital on the nose, there being one object, and its associator
is an identity, but its unit isomorphisms are not identities.
-/

namespace TensorCat

open CategoryTheory

/-- The one object of the monoidal category whose unit isomorphisms are `-1`. -/
structure SignUnitor : Type where

namespace SignUnitor

instance : Category.{0} SignUnitor where
  Hom _ _ := ℤ
  id _ := 1
  comp f g := f * g
  id_comp f := one_mul f
  comp_id f := mul_one f
  assoc f g h := mul_assoc f g h

/-- The integer of a morphism. -/
def scalar {x y : SignUnitor} (f : x ⟶ y) : ℤ :=
  f

@[simp] theorem scalar_id (x : SignUnitor) : scalar (𝟙 x) = 1 := rfl

@[simp] theorem scalar_comp {x y z : SignUnitor} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

@[simp] theorem scalar_eqToHom {x y : SignUnitor} (h : x = y) : scalar (eqToHom h) = 1 := by
  subst h
  rfl

/-- The isomorphism `-1` between two objects. -/
def negIso (x y : SignUnitor) : x ≅ y where
  hom := (-1 : ℤ)
  inv := (-1 : ℤ)
  hom_inv_id := show (-1 : ℤ) * (-1) = 1 by decide
  inv_hom_id := show (-1 : ℤ) * (-1) = 1 by decide

instance : MonoidalCategory SignUnitor where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := f
  whiskerRight f _ := f
  tensorHom f g := scalar f * scalar g
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor x := negIso _ x
  rightUnitor x := negIso _ x
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := show (1 : ℤ) * 1 = 1 by decide
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    show scalar f₁ * scalar f₂ * (scalar g₁ * scalar g₂) =
      scalar f₁ * scalar g₁ * (scalar f₂ * scalar g₂) by ring
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    show scalar f₁ * scalar f₂ * scalar f₃ * 1 = 1 * (scalar f₁ * (scalar f₂ * scalar f₃)) by
      ring
  leftUnitor_naturality f := show scalar f * (-1) = (-1) * scalar f by ring
  rightUnitor_naturality f := show scalar f * (-1) = (-1) * scalar f by ring
  pentagon _ _ _ _ := show (1 : ℤ) * 1 * 1 = 1 * 1 by decide
  triangle _ _ := show (1 : ℤ) * (-1) = -1 by decide

open MonoidalCategory

@[simp] theorem scalar_associator_hom (x y z : SignUnitor) : scalar (α_ x y z).hom = 1 := rfl

@[simp] theorem scalar_leftUnitor_hom (x : SignUnitor) : scalar (λ_ x).hom = -1 := rfl

@[simp] theorem scalar_rightUnitor_hom (x : SignUnitor) : scalar (ρ_ x).hom = -1 := rfl

end SignUnitor

end TensorCat

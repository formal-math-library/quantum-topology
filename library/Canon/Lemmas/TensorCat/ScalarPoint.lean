import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The linear monoidal category with one object and scalar endomorphisms

For a commutative ring `k`, the category `TensorCat.ScalarPoint k` has a single object, whose
endomorphisms are the elements of `k`, composed and tensored by multiplication.  It is a
`k`-linear monoidal category, the smallest in which the unit object has `k` as its endomorphisms.
The functor from the discrete monoidal category of a monoid to it, which sends every object to the
one object, is monoidal; the Davydov-Yetter complex of this functor is the complex of
inhomogeneous cochains of the monoid with values in `k`.

## Main definitions

* `TensorCat.ScalarPoint k`: the category.
* `TensorCat.ScalarPoint.scalar`: the endomorphisms are the scalars.
* `TensorCat.ScalarPoint.unitFunctor k M`: the monoidal functor from `Discrete M`.
-/

universe w u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The type with one element, as the type of objects of the monoidal category whose one object
has the elements of the commutative ring `k` as its endomorphisms. -/
structure ScalarPoint (k : Type w) : Type where

namespace ScalarPoint

variable (k : Type w) [CommRing k]

instance : Category.{w} (ScalarPoint k) where
  Hom _ _ := k
  id _ := (1 : k)
  comp f g := (f * g : k)
  id_comp f := one_mul (f : k)
  comp_id f := mul_one (f : k)
  assoc f g h := mul_assoc (f : k) g h

variable {k}

/-- The morphisms of `TensorCat.ScalarPoint k` are the elements of `k`. -/
def scalar {P Q : ScalarPoint k} : (P ⟶ Q) ≃ k := Equiv.refl k

/-- Morphisms with the same scalar are equal. -/
theorem hom_ext {P Q : ScalarPoint k} {f g : P ⟶ Q} (h : scalar f = scalar g) : f = g := h

/-- The identity is the scalar one.  As all objects are equal, the source and the target of the
morphism whose scalar is taken are left free in this and the following statements. -/
@[simp]
theorem scalar_id {P Q : ScalarPoint k} (A : ScalarPoint k) :
    scalar (P := P) (Q := Q) (𝟙 A) = 1 := rfl

/-- Composition is multiplication of scalars. -/
@[simp]
theorem scalar_comp {P Q A B E : ScalarPoint k} (f : A ⟶ B) (g : B ⟶ E) :
    scalar (P := P) (Q := Q) (f ≫ g) = scalar f * scalar g := rfl

instance : MonoidalCategory (ScalarPoint k) where
  tensorObj _ _ := ⟨⟩
  whiskerLeft _ _ _ f := (f : k)
  whiskerRight f _ := (f : k)
  tensorHom f g := (f * g : k)
  tensorUnit := ⟨⟩
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := mul_one (1 : k)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := mul_mul_mul_comm (f₁ : k) f₂ g₁ g₂
  whiskerLeft_id _ _ := rfl
  id_whiskerRight _ _ := rfl
  associator_naturality f₁ f₂ f₃ :=
    (mul_one ((f₁ * f₂ : k) * f₃)).trans ((mul_assoc (f₁ : k) f₂ f₃).trans (one_mul _).symm)
  leftUnitor_naturality f := (mul_one (f : k)).trans (one_mul (f : k)).symm
  rightUnitor_naturality f := (mul_one (f : k)).trans (one_mul (f : k)).symm
  pentagon _ _ _ _ := congrArg (fun x : k => (1 : k) * x) (mul_one (1 : k))
  triangle _ _ := mul_one (1 : k)

/-- Whiskering on the left keeps the scalar. -/
@[simp]
theorem scalar_whiskerLeft {P Q : ScalarPoint k} (A : ScalarPoint k) {B E : ScalarPoint k}
    (f : B ⟶ E) : scalar (P := P) (Q := Q) (A ◁ f) = scalar f := rfl

/-- Whiskering on the right keeps the scalar. -/
@[simp]
theorem scalar_whiskerRight {P Q A B : ScalarPoint k} (f : A ⟶ B) (E : ScalarPoint k) :
    scalar (P := P) (Q := Q) (f ▷ E) = scalar f := rfl

/-- The tensor product of morphisms is the product of scalars. -/
@[simp]
theorem scalar_tensorHom {P Q A B A' B' : ScalarPoint k} (f : A ⟶ B) (g : A' ⟶ B') :
    scalar (P := P) (Q := Q) (f ⊗ₘ g) = scalar f * scalar g := rfl

/-- The associativity constraint is the scalar one. -/
@[simp]
theorem scalar_associator_hom {P Q : ScalarPoint k} (A B E : ScalarPoint k) :
    scalar (P := P) (Q := Q) (α_ A B E).hom = 1 := rfl

/-- The inverse of the associativity constraint is the scalar one. -/
@[simp]
theorem scalar_associator_inv {P Q : ScalarPoint k} (A B E : ScalarPoint k) :
    scalar (P := P) (Q := Q) (α_ A B E).inv = 1 := rfl

/-- The left unit constraint is the scalar one. -/
@[simp]
theorem scalar_leftUnitor_hom {P Q : ScalarPoint k} (A : ScalarPoint k) :
    scalar (P := P) (Q := Q) (λ_ A).hom = 1 := rfl

/-- The inverse of the left unit constraint is the scalar one. -/
@[simp]
theorem scalar_leftUnitor_inv {P Q : ScalarPoint k} (A : ScalarPoint k) :
    scalar (P := P) (Q := Q) (λ_ A).inv = 1 := rfl

/-- The right unit constraint is the scalar one. -/
@[simp]
theorem scalar_rightUnitor_hom {P Q : ScalarPoint k} (A : ScalarPoint k) :
    scalar (P := P) (Q := Q) (ρ_ A).hom = 1 := rfl

/-- The inverse of the right unit constraint is the scalar one. -/
@[simp]
theorem scalar_rightUnitor_inv {P Q : ScalarPoint k} (A : ScalarPoint k) :
    scalar (P := P) (Q := Q) (ρ_ A).inv = 1 := rfl

instance : Preadditive (ScalarPoint k) where
  homGroup _ _ := inferInstanceAs (AddCommGroup k)
  add_comp _ _ _ f f' g := add_mul (f : k) f' g
  comp_add _ _ _ f g g' := mul_add (f : k) g g'

instance : Linear k (ScalarPoint k) where
  homModule _ _ := inferInstanceAs (Module k k)
  smul_comp _ _ _ r f g := mul_assoc (r : k) f g
  comp_smul _ _ _ f r g := mul_left_comm (f : k) r g

instance : MonoidalPreadditive (ScalarPoint k) where
  whiskerLeft_zero := rfl
  zero_whiskerRight := rfl
  whiskerLeft_add _ _ := rfl
  add_whiskerRight _ _ := rfl

instance : MonoidalLinear k (ScalarPoint k) where
  whiskerLeft_smul _ _ _ _ _ := rfl
  smul_whiskerRight _ _ _ _ _ := rfl

/-- The scalar of a sum is the sum of the scalars. -/
@[simp]
theorem scalar_add {P Q : ScalarPoint k} (f g : P ⟶ Q) :
    scalar (f + g) = scalar f + scalar g := rfl

/-- The scalar of a difference is the difference of the scalars. -/
@[simp]
theorem scalar_sub {P Q : ScalarPoint k} (f g : P ⟶ Q) :
    scalar (f - g) = scalar f - scalar g := rfl

/-- The scalar of the zero morphism is zero. -/
@[simp]
theorem scalar_zero {P Q : ScalarPoint k} : scalar (0 : P ⟶ Q) = 0 := rfl

/-- The scalar of a multiple is the multiple of the scalar. -/
@[simp]
theorem scalar_smul {P Q : ScalarPoint k} (c : k) (f : P ⟶ Q) :
    scalar (c • f) = c * scalar f := rfl

/-- The scalar of a finite sum is the sum of the scalars. -/
@[simp]
theorem scalar_sum {P Q : ScalarPoint k} {ι : Type*} (s : Finset ι) (f : ι → (P ⟶ Q)) :
    scalar (∑ i ∈ s, f i) = ∑ i ∈ s, scalar (f i) :=
  map_sum (AddMonoidHom.id k) f s

variable (k) (M : Type u)

/-- The functor from the discrete category of a monoid to `TensorCat.ScalarPoint k` that sends
every object to the one object. -/
def unitFunctor : Discrete M ⥤ ScalarPoint k where
  obj _ := ⟨⟩
  map _ := (1 : k)
  map_id _ := rfl
  map_comp _ _ := (mul_one (1 : k)).symm

/-- The functor `TensorCat.ScalarPoint.unitFunctor` sends every morphism to the scalar one. -/
@[simp]
theorem scalar_unitFunctor_map {P Q : ScalarPoint k} {X Y : Discrete M} (f : X ⟶ Y) :
    scalar (P := P) (Q := Q) ((unitFunctor k M).map f) = 1 := rfl

variable [Monoid M]

/-- The functor `TensorCat.ScalarPoint.unitFunctor` is monoidal, with the scalar one as its
tensor structure. -/
instance : (unitFunctor k M).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => rfl
      μIso_hom_natural_right := fun _ _ => rfl
      associativity := fun _ _ _ => rfl
      left_unitality := fun _ => by
        change (1 : k) = (1 : k) * ((1 : k) * (1 : k))
        rw [mul_one, mul_one]
      right_unitality := fun _ => by
        change (1 : k) = (1 : k) * ((1 : k) * (1 : k))
        rw [mul_one, mul_one] }

/-- The tensor structure of `TensorCat.ScalarPoint.unitFunctor` is the scalar one. -/
@[simp]
theorem scalar_unitFunctor_μIso_hom {P Q : ScalarPoint k} (X Y : Discrete M) :
    scalar (P := P) (Q := Q) (Functor.Monoidal.μIso (unitFunctor k M) X Y).hom = 1 := rfl

/-- The inverse of the tensor structure of `TensorCat.ScalarPoint.unitFunctor` is the scalar
one. -/
@[simp]
theorem scalar_unitFunctor_μIso_inv {P Q : ScalarPoint k} (X Y : Discrete M) :
    scalar (P := P) (Q := Q) (Functor.Monoidal.μIso (unitFunctor k M) X Y).inv = 1 := rfl

end ScalarPoint

end TensorCat

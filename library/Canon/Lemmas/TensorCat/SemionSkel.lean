/-
The skeletal category of lines graded by `ℤ/2` with the non-trivial associator.
-/
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# The skeletal semion category

`TensorCat.SemionSkel` has the two elements of `ℤ/2` as objects; the morphisms between two
objects are the integers when the objects agree and only `0` otherwise, and composition is
multiplication.  The tensor product adds the objects and multiplies the scalars.  The
associator of three objects is the sign `ω(x, y, z)`, which is `-1` when `x = y = z = 1` and
`1` otherwise; the unit isomorphisms have scalar `1`.  The sign `ω` is the non-trivial
3-cocycle on `ℤ/2`: the pentagon is its cocycle identity.

The tensor product of objects is associative and unital on the nose, but the associator of
the object `1` with itself three times is not an identity: the category is skeletal and not
strict.
-/

namespace TensorCat

open CategoryTheory

/-- The objects of the skeletal semion category: the two elements of `ℤ/2`. -/
structure SemionSkel where
  /-- The degree of the object. -/
  deg : ZMod 2

namespace SemionSkel

/-- The sign `ω(x, y, z)`: `-1` when `x = y = z = 1`, and `1` otherwise. -/
def sign (x y z : ZMod 2) : ℤˣ :=
  if x = 1 ∧ y = 1 ∧ z = 1 then -1 else 1

/-- The category structure: the morphisms between two objects are the integers when the objects
agree and only `0` otherwise, and composition is multiplication. -/
instance : Category.{0} SemionSkel where
  Hom x y := {c : ℤ // x.deg ≠ y.deg → c = 0}
  id x := ⟨1, fun h => absurd rfl h⟩
  comp {x y z} f g := ⟨f.1 * g.1, fun h => by
    by_cases hxy : x.deg = y.deg
    · rw [g.2 (hxy ▸ h), mul_zero]
    · rw [f.2 hxy, zero_mul]⟩
  id_comp f := Subtype.ext (one_mul _)
  comp_id f := Subtype.ext (mul_one _)
  assoc f g h := Subtype.ext (mul_assoc _ _ _)

/-- The scalar of a morphism. -/
def scalar {x y : SemionSkel} (f : x ⟶ y) : ℤ :=
  f.1

/-- Two parallel morphisms with the same scalar are equal. -/
@[ext] theorem hom_ext {x y : SemionSkel} {f g : x ⟶ y} (h : scalar f = scalar g) : f = g :=
  Subtype.ext h

/-- The scalar of an identity is `1`. -/
@[simp] theorem scalar_id (x : SemionSkel) : scalar (𝟙 x) = 1 := rfl

/-- The scalar of a composite is the product of the scalars. -/
@[simp] theorem scalar_comp {x y z : SemionSkel} (f : x ⟶ y) (g : y ⟶ z) :
    scalar (f ≫ g) = scalar f * scalar g := rfl

/-- A morphism between objects of different degrees has the scalar `0`. -/
theorem scalar_eq_zero {x y : SemionSkel} (f : x ⟶ y) (h : x.deg ≠ y.deg) : scalar f = 0 :=
  f.2 h

/-- The morphism of an equality of objects has the scalar `1`. -/
@[simp] theorem scalar_eqToHom {x y : SemionSkel} (h : x = y) : scalar (eqToHom h) = 1 := by
  subst h
  rfl

/-- The isomorphism with a given unit scalar between objects of equal degree. -/
def isoOfUnit {x y : SemionSkel} (c : ℤˣ) (h : x.deg = y.deg) : x ≅ y where
  hom := ⟨c, fun h' => absurd h h'⟩
  inv := ⟨↑c⁻¹, fun h' => absurd h.symm h'⟩
  hom_inv_id := hom_ext (show ((c : ℤˣ) : ℤ) * ((c⁻¹ : ℤˣ) : ℤ) = 1 by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  inv_hom_id := hom_ext (show ((c⁻¹ : ℤˣ) : ℤ) * ((c : ℤˣ) : ℤ) = 1 by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one])

/-- The isomorphism with the unit scalar `c` has the scalar `c`. -/
@[simp] theorem scalar_isoOfUnit_hom {x y : SemionSkel} (c : ℤˣ) (h : x.deg = y.deg) :
    scalar (isoOfUnit c h : x ≅ y).hom = c := rfl

/-- The tensor product adds the degrees and multiplies the scalars; the associator is the sign `ω`,
and the unit isomorphisms have the scalar `1`. -/
instance : MonoidalCategoryStruct SemionSkel where
  tensorObj x y := ⟨x.deg + y.deg⟩
  whiskerLeft x {y₁ y₂} f := ⟨scalar f, fun h => scalar_eq_zero f fun h' => h (by
    show x.deg + y₁.deg = x.deg + y₂.deg
    rw [h'])⟩
  whiskerRight {x₁ x₂} f y := ⟨scalar f, fun h => scalar_eq_zero f fun h' => h (by
    show x₁.deg + y.deg = x₂.deg + y.deg
    rw [h'])⟩
  tensorHom {x₁ y₁ x₂ y₂} f g := ⟨scalar f * scalar g, fun h => by
    by_cases h₁ : x₁.deg = y₁.deg
    · by_cases h₂ : x₂.deg = y₂.deg
      · exact absurd (show x₁.deg + x₂.deg = y₁.deg + y₂.deg by rw [h₁, h₂]) h
      · rw [scalar_eq_zero g h₂, mul_zero]
    · rw [scalar_eq_zero f h₁, zero_mul]⟩
  tensorUnit := ⟨0⟩
  associator x y z := isoOfUnit (sign x.deg y.deg z.deg) (add_assoc _ _ _)
  leftUnitor x := isoOfUnit 1 (zero_add _)
  rightUnitor x := isoOfUnit 1 (add_zero _)

open MonoidalCategory

/-- The degree of a tensor product is the sum of the degrees. -/
@[simp] theorem deg_tensorObj (x y : SemionSkel) : (x ⊗ y).deg = x.deg + y.deg := rfl

/-- The unit object has degree `0`. -/
@[simp] theorem deg_tensorUnit : (𝟙_ SemionSkel).deg = 0 := rfl

/-- Whiskering on the left keeps the scalar of a morphism. -/
@[simp] theorem scalar_whiskerLeft (x : SemionSkel) {y₁ y₂ : SemionSkel} (f : y₁ ⟶ y₂) :
    scalar (x ◁ f) = scalar f := rfl

/-- Whiskering on the right keeps the scalar of a morphism. -/
@[simp] theorem scalar_whiskerRight {x₁ x₂ : SemionSkel} (f : x₁ ⟶ x₂) (y : SemionSkel) :
    scalar (f ▷ y) = scalar f := rfl

/-- The scalar of a tensor product of morphisms is the product of the scalars. -/
@[simp] theorem scalar_tensorHom {x₁ y₁ x₂ y₂ : SemionSkel} (f : x₁ ⟶ y₁) (g : x₂ ⟶ y₂) :
    scalar (f ⊗ₘ g) = scalar f * scalar g := rfl

/-- The associator of three objects has the scalar `ω(x, y, z)`. -/
@[simp] theorem scalar_associator_hom (x y z : SemionSkel) :
    scalar (α_ x y z).hom = sign x.deg y.deg z.deg := rfl

/-- The left unit isomorphism has the scalar `1`. -/
@[simp] theorem scalar_leftUnitor_hom (x : SemionSkel) : scalar (λ_ x).hom = 1 := rfl

/-- The right unit isomorphism has the scalar `1`. -/
@[simp] theorem scalar_rightUnitor_hom (x : SemionSkel) : scalar (ρ_ x).hom = 1 := rfl

/-- The cocycle identity of the sign, in the form of the pentagon. -/
theorem sign_pentagon (w x y z : ZMod 2) :
    ((sign w x y : ℤˣ) : ℤ) * (sign w (x + y) z * sign x y z) =
      sign (w + x) y z * sign w x (y + z) := by
  revert w x y z
  decide

/-- The sign is `1` when the middle argument is `0`. -/
theorem sign_zero_middle (x y : ZMod 2) : sign x 0 y = 1 := by
  revert x y
  decide

/-- The skeletal semion category is monoidal: the pentagon is the cocycle identity of the sign. -/
instance : MonoidalCategory SemionSkel where
  tensorHom_def f g := hom_ext (by simp)
  id_tensorHom_id x y := hom_ext (by simp)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := hom_ext (by simp; ring)
  whiskerLeft_id x y := hom_ext (by simp)
  id_whiskerRight x y := hom_ext (by simp)
  associator_naturality {x₁ x₂ x₃ y₁ y₂ y₃} f₁ f₂ f₃ := hom_ext (by
    simp only [scalar_comp, scalar_tensorHom, scalar_associator_hom]
    by_cases h₁ : x₁.deg = y₁.deg
    · by_cases h₂ : x₂.deg = y₂.deg
      · by_cases h₃ : x₃.deg = y₃.deg
        · rw [h₁, h₂, h₃]
          ring
        · rw [scalar_eq_zero f₃ h₃]
          ring
      · rw [scalar_eq_zero f₂ h₂]
        ring
    · rw [scalar_eq_zero f₁ h₁]
      ring)
  leftUnitor_naturality f := hom_ext (by simp)
  rightUnitor_naturality f := hom_ext (by simp)
  pentagon w x y z := hom_ext (by
    simp only [scalar_comp, scalar_whiskerRight, scalar_whiskerLeft, scalar_associator_hom,
      deg_tensorObj]
    exact sign_pentagon w.deg x.deg y.deg z.deg)
  triangle x y := hom_ext (by
    simp only [scalar_comp, scalar_whiskerRight, scalar_whiskerLeft, scalar_associator_hom,
      scalar_leftUnitor_hom, scalar_rightUnitor_hom, deg_tensorUnit, sign_zero_middle]
    simp)

/-- The tensor product of objects is associative on the nose. -/
theorem tensorObj_assoc (x y z : SemionSkel) : (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z) :=
  congrArg SemionSkel.mk (add_assoc x.deg y.deg z.deg)

/-- The unit object is a right unit on the nose. -/
theorem tensorObj_unit (x : SemionSkel) : x ⊗ 𝟙_ SemionSkel = x :=
  congrArg SemionSkel.mk (add_zero x.deg)

/-- The unit object is a left unit on the nose. -/
theorem unit_tensorObj (x : SemionSkel) : 𝟙_ SemionSkel ⊗ x = x :=
  congrArg SemionSkel.mk (zero_add x.deg)

/-- The associator of the object of degree `1` with itself three times has scalar `-1`: it is
not an identity. -/
theorem scalar_associator_one : scalar (α_ (⟨1⟩ : SemionSkel) ⟨1⟩ ⟨1⟩).hom = -1 := by
  rw [scalar_associator_hom]
  decide

end SemionSkel

end TensorCat

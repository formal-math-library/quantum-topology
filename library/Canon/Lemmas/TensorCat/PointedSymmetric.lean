import Canon.Lemmas.TensorCat.Pointed

/-!
# Symmetric pointed categories

The pointed braided category `TensorCat.Pointed b` of a bicharacter `b` is symmetric as soon as
`b x y * b y x = 1` for all `x` and `y`. Two cases on `ℤ/2` with rational scalars are recorded:
the trivial bicharacter, whose category is that of `ℤ/2`-graded lines with the plain flip, and
the sign bicharacter `b x y = (-1) ^ (x * y)`, whose category is that of super lines with the
Koszul sign rule.
-/

universe u v

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace Pointed

variable {G : Type u} {R : Type v} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

/-- A morphism of a pointed category that comes from an equality of objects has scalar `1`. -/
@[simp] theorem scalar_eqToHom {x y : Pointed b} (h : x = y) : scalar (eqToHom h) = 1 := by
  subst h
  rfl

/-- The braiding of the pointed category of a bicharacter with `b x y * b y x = 1` is a
symmetry. -/
@[instance_reducible]
def symmetricOfSymm (h : ∀ x y, b.toFun x y * b.toFun y x = 1) :
    SymmetricCategory (Pointed b) where
  symmetry x y := hom_ext (by
    simp only [scalar_comp, scalar_braiding_hom, scalar_id]
    rw [← Units.val_mul, h, Units.val_one])

/-- The trivial bicharacter on `ℤ/2` with rational values. -/
def trivialTwo : Bicharacter (ZMod 2) ℚ where
  toFun _ _ := 1
  map_add_left _ _ _ := (one_mul 1).symm
  map_add_right _ _ _ := (one_mul 1).symm

/-- The sign `(-1) ^ (x * y)` of two elements of `ℤ/2`, as an integer unit. -/
def signInt (x y : ZMod 2) : ℤˣ := (-1) ^ (x.val * y.val)

/-- The sign bicharacter on `ℤ/2` with rational values: `b x y = (-1) ^ (x * y)`. -/
def signTwo : Bicharacter (ZMod 2) ℚ where
  toFun x y := Units.map (Int.castRingHom ℚ).toMonoidHom (signInt x y)
  map_add_left x y z := by
    rw [← map_mul]
    exact congrArg _ (by revert x y z; decide)
  map_add_right x y z := by
    rw [← map_mul]
    exact congrArg _ (by revert x y z; decide)

/-- The bicharacter `trivialTwo` satisfies `b x y * b y x = 1`. -/
theorem trivialTwo_symm (x y : ZMod 2) : trivialTwo.toFun x y * trivialTwo.toFun y x = 1 :=
  one_mul 1

/-- The bicharacter `signTwo` satisfies `b x y * b y x = 1`. -/
theorem signTwo_symm (x y : ZMod 2) : signTwo.toFun x y * signTwo.toFun y x = 1 := by
  show Units.map _ (signInt x y) * Units.map _ (signInt y x) = 1
  rw [← map_mul, show signInt x y * signInt y x = 1 by revert x y; decide, map_one]

/-- The sign bicharacter takes the value `-1` on the pair of odd elements. -/
theorem signTwo_one_one : ((signTwo.toFun 1 1 : ℚˣ) : ℚ) = -1 := by
  show ((Units.map (Int.castRingHom ℚ).toMonoidHom (signInt 1 1) : ℚˣ) : ℚ) = -1
  rw [show signInt 1 1 = -1 by decide]
  simp

end Pointed

end TensorCat

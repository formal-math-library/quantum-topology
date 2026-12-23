import Canon.Lemmas.TensorCat.PointedRibbonCategory
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The pointed ribbon category of a cyclic group over the complex numbers

The bicharacter `b(x, y) = e^{2πi xy/N}` on `ℤ/N` with values in `ℂ` gives a pointed ribbon
category with `N` classes of simple objects.  The square of its `S`-matrix is computed: the
entry at the classes of `g` and `h` is `N` when `2 (g + h) = 0` and `0` otherwise, so that for
odd `N` the `S`-matrix is invertible and its square is `N` times the matrix of the duality
`g ↦ -g` of classes.

* `TensorCat.Bicharacter.ofAddChar`: the bicharacter `(x, y) ↦ ψ(xy)` of an additive
  character `ψ` of a commutative ring.
* `TensorCat.stdBicharacter`: the bicharacter `e^{2πi xy/N}` on `ℤ/N`.
* `TensorCat.Pointed.sMatrix_stdBicharacter`, `TensorCat.Pointed.sMatrix_mul_self_label`: the
  `S`-matrix and its square.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- The bicharacter `(x, y) ↦ ψ(x y)` on the additive group of a commutative ring `A`, for an
additive character `ψ` of `A`. -/
noncomputable def Bicharacter.ofAddChar {A : Type u} {R : Type v} [CommRing A] [CommRing R]
    (ψ : AddChar A R) : Bicharacter A R where
  toFun x y := (ψ.val_isUnit (x * y)).unit
  map_add_left x y z := Units.ext (by
    simp only [IsUnit.unit_spec, Units.val_mul, add_mul, AddChar.map_add_eq_mul])
  map_add_right x y z := Units.ext (by
    simp only [IsUnit.unit_spec, Units.val_mul, mul_add, AddChar.map_add_eq_mul])

/-- The value of the bicharacter of an additive character `ψ` at `(x, y)` is `ψ(x y)`. -/
theorem Bicharacter.ofAddChar_apply {A : Type u} {R : Type v} [CommRing A] [CommRing R]
    (ψ : AddChar A R) (x y : A) : ((Bicharacter.ofAddChar ψ).toFun x y : R) = ψ (x * y) :=
  rfl

/-- The bicharacter `b(x, y) = e^{2πi xy/N}` on `ℤ/N` with values in `ℂ`. -/
noncomputable def stdBicharacter (N : ℕ) [NeZero N] : Bicharacter (ZMod N) ℂ :=
  Bicharacter.ofAddChar ZMod.stdAddChar

/-- The value of the standard bicharacter on `ℤ/N` at `(x, y)` is the value of the standard
additive character at `x y`. -/
theorem stdBicharacter_apply (N : ℕ) [NeZero N] (x y : ZMod N) :
    ((stdBicharacter N).toFun x y : ℂ) = ZMod.stdAddChar (x * y) :=
  rfl

/-- Orthogonality: the values of the standard additive character of `ℤ/N` at the multiples
of `g` add up to `N` when `g = 0` and to `0` otherwise. -/
theorem sum_stdAddChar_mul (N : ℕ) [NeZero N] (g : ZMod N) :
    ∑ k : ZMod N, (ZMod.stdAddChar (k * g) : ℂ) = if g = 0 then (N : ℂ) else 0 := by
  rw [AddChar.sum_mulShift g (ZMod.isPrimitive_stdAddChar N), ZMod.card]
  split_ifs <;> simp

namespace Pointed

attribute [local instance] ribbonCategory

variable (N : ℕ) [NeZero N]

/-- The entry of the `S`-matrix of the pointed category of the standard bicharacter on `ℤ/N`
at the classes of degrees `g` and `h` is `e^{-2πi 2gh/N}`. -/
theorem sMatrix_stdBicharacter (g h : ZMod N) :
    RibbonCategory.sMatrix (Pointed (stdBicharacter N)) (label _ g) (label _ h) =
      ZMod.stdAddChar (-(2 * g * h)) := by
  rw [sMatrix_label, stdBicharacter_apply, stdBicharacter_apply, ← AddChar.map_add_eq_mul]
  congr 1
  ring

/-- The square of the `S`-matrix of the pointed category of the standard bicharacter on
`ℤ/N`: its entry at the classes of degrees `g` and `h` is `N` when `2 (g + h) = 0` and `0`
otherwise. -/
theorem sMatrix_mul_self_label (g h : ZMod N) :
    (RibbonCategory.sMatrix (Pointed (stdBicharacter N)) *
        RibbonCategory.sMatrix (Pointed (stdBicharacter N))) (label _ g) (label _ h) =
      if 2 * (g + h) = 0 then (N : ℂ) else 0 := by
  rw [Matrix.mul_apply, sum_label]
  simp only [sMatrix_stdBicharacter, ← AddChar.map_add_eq_mul]
  have key : ∀ k : ZMod N, -(2 * g * k) + -(2 * k * h) = k * -(2 * (g + h)) := fun k => by ring
  simp only [key]
  rw [sum_stdAddChar_mul]
  simp only [neg_eq_zero]

end Pointed

end TensorCat

import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.Operators
import Canon.Other.Proofs.Lemmas.Skein.Slide.SolidShell

/-!
# The pairing of a collar with the coloured core

A linear form on the skein module of the solid torus pairs a skein of the shell about the core
with the core of colour `n - 1`, the sign being that of the coloured Jones function. Whatever the
form, this is a peripheral pairing: outside the coloured core a meridian is a multiple of it and
a longitude moves it to its neighbours.

## Main results

* `Canon.KnotPolynomial.isPeripheralPairing_collarPairing`
* `Canon.KnotPolynomial.collarPairing_one`
-/

noncomputable section

open Polynomial Canon.Skein Canon.Skein.Torus Canon.Skein.Torus.Vacuum
open Canon.SolidTorus (shearedCurve filling_shellMap shellMap_mul outerUnion)

namespace Canon.KnotPolynomial

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The sign `(-1) ^ (n - 1)` with which the colour `n` enters the coloured Jones function. -/
def colourSign (n : ℤ) : R := (((-1 : Rˣ) ^ (n - 1) : Rˣ) : R)

lemma colourSign_add_one (n : ℤ) : (colourSign (n + 1) : R) = -colourSign n := by
  simp only [colourSign]
  rw [show n + 1 - 1 = n - 1 + 1 by ring, zpow_add_one]
  simp

lemma colourSign_sub_one (n : ℤ) : (colourSign (n - 1) : R) = -colourSign n := by
  have h := colourSign_add_one (R := R) (n - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

variable (A) in
/-- The colour `m` of the core as an element of the skein algebra of the torus. -/
def coreElement (m : ℤ) : SkeinAlgebra Torus.orientation R A :=
  Polynomial.aeval (threaded A 1 0) (Chebyshev.S R m)

lemma coreElement_eq (m : ℤ) :
    coreElement A m = Polynomial.aeval (shearedCurve A 0 (1, 0)) (Chebyshev.S R m) := by
  simp [coreElement, shearedCurve]

lemma coreElement_mul_longitude (m : ℤ) :
    coreElement A m * threaded A 1 0 = coreElement A (m + 1) + coreElement A (m - 1) := by
  have e := Chebyshev.S_add_two R (m - 1)
  rw [show m - 1 + 2 = m + 1 by ring, sub_add_cancel] at e
  have hm : Chebyshev.S R m * Polynomial.X =
      Chebyshev.S R (m + 1) + Chebyshev.S R (m - 1) := by
    linear_combination -e
  rw [coreElement, coreElement, coreElement, ← map_add, ← hm, map_mul, aeval_X]

/-- A meridian outside the coloured core multiplies it by its eigenvalue. -/
lemma shellMap_coreElement_mul_meridian (m : ℤ) (y : SkeinAlgebra Torus.orientation R A) :
    LensSpace.shellMap R A (coreElement A m * threaded A 0 1 * y) =
      (-((A ^ (2 * m + 2) : Rˣ) : R) - ((A ^ (-(2 * m + 2)) : Rˣ) : R)) •
        LensSpace.shellMap R A (coreElement A m * y) := by
  have h := (filling_shellMap (R := R) (A := A) 0).meridian m
  rw [ProductToSum.coreColour, ← coreElement_eq,
    show shearedCurve A 0 (0, 1) = threaded A 0 1 by simp [shearedCurve]] at h
  rw [shellMap_mul, h, map_smul, LinearMap.smul_apply, ← shellMap_mul]

/-- The pairing of the shell with the coloured core through a linear form on the solid torus. -/
def collarPairing (G : SkeinModule SolidTorus.orientation R A →ₗ[R] R) :
    SkeinAlgebra Torus.orientation R A →ₗ[R] ℤ → R :=
  LinearMap.pi fun n => (colourSign n : R) •
    G ∘ₗ LensSpace.shellMap R A ∘ₗ LinearMap.mulLeft R (coreElement A (n - 1))

lemma collarPairing_apply (G : SkeinModule SolidTorus.orientation R A →ₗ[R] R)
    (y : SkeinAlgebra Torus.orientation R A) (n : ℤ) :
    collarPairing G y n =
      colourSign n * G (LensSpace.shellMap R A (coreElement A (n - 1) * y)) := rfl

/-- On the empty link the pairing is the value of the coloured core. -/
lemma collarPairing_one (G : SkeinModule SolidTorus.orientation R A →ₗ[R] R) (n : ℤ) :
    collarPairing G 1 n =
      colourSign n * G (LensSpace.shellMap R A (coreElement A (n - 1))) := by
  rw [collarPairing_apply, mul_one]

/-- Every linear form on the solid torus gives a peripheral pairing. -/
theorem isPeripheralPairing_collarPairing (G : SkeinModule SolidTorus.orientation R A →ₗ[R] R) :
    IsPeripheralPairing (collarPairing G) where
  meridian_mul y := by
    funext n
    rw [collarPairing_apply, ← mul_assoc (coreElement A (n - 1)),
      shellMap_coreElement_mul_meridian, map_smul, smul_eq_mul, symm_longitude_apply,
      collarPairing_apply, show 2 * (n - 1) + 2 = 2 * n by ring, zpow_one, mul_one]
    simp only [Units.val_mul, Units.val_neg, Units.val_one]
    ring
  longitude_mul y := by
    funext n
    rw [collarPairing_apply, ← mul_assoc (coreElement A (n - 1)), coreElement_mul_longitude,
      add_mul, map_add, map_add, symm_apply, factor_zero_one, factor_zero_neg_one,
      collarPairing_apply, collarPairing_apply, colourSign_add_one, colourSign_sub_one,
      show n + 1 - 1 = n - 1 + 1 by ring]
    ring

end Canon.KnotPolynomial

end

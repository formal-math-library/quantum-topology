import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Elimination of `z` from the trace equations of the `(-2, 3, 2n + 1)` pretzel knots

For consecutive Chebyshev values `p`, `q` with `p ^ 2 - y * p * q + q ^ 2 = 1`, the ideal of the
two trace equations holds a polynomial `linear₁ * z + linear₀` linear in `z`, and the discriminant
of the plane model as a quadratic in `x ^ 2` is a square times `q ^ 2 + 4`.
-/

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R]

/-- The coefficient of `z ^ 2` in the second trace equation. -/
def quadraticCoeff (p q y : R) : R := p - q * (y + 1)

/-- The coefficient of `z` in the second trace equation. -/
def linearCoeff (p q x y : R) : R := x * ((y ^ 2 + y - 1) * q - y * p)

/-- The constant coefficient in `z` of the second trace equation. -/
def constantCoeff (p q x y : R) : R :=
  p * (y ^ 2 + y - 2) - q * ((y + 1) * (y ^ 2 - 2) - y + x ^ 2)

/-- The root of the square part of the discriminant of the plane model. -/
def discriminantRoot (p q y : R) : R :=
  (y - 1) * p ^ 2 + (1 - y ^ 2) * (p * q) + y * q ^ 2

/-- The coefficient of `z` in the linear element of the ideal of the two equations. -/
def linear₁ (p q x y : R) : R :=
  quadraticCoeff p q y ^ 2 * (x ^ 2 + y ^ 2 - 3) - quadraticCoeff p q y * constantCoeff p q x y +
    x * y * linearCoeff p q x y * quadraticCoeff p q y + linearCoeff p q x y ^ 2

/-- The constant coefficient of the linear element of the ideal of the two equations. -/
def linear₀ (p q x y : R) : R :=
  quadraticCoeff p q y ^ 2 * (x - x * y) +
    constantCoeff p q x y * (x * y * quadraticCoeff p q y + linearCoeff p q x y)

theorem relationForm_eq (p q x y z : R) :
    relationForm p q x y z =
      quadraticCoeff p q y * z ^ 2 + linearCoeff p q x y * z + constantCoeff p q x y := by
  simp only [relationForm, quadraticCoeff, linearCoeff, constantCoeff]
  ring

/-- The discriminant of the plane model. -/
theorem squareForm_sq_sub (p q y : R) (h : p ^ 2 - y * p * q + q ^ 2 = 1) :
    squareForm p q y ^ 2 - 4 * q * constantForm p q y =
      discriminantRoot p q y ^ 2 * (q ^ 2 + 4) := by
  linear_combination (norm := (simp only [squareForm, constantForm, discriminantRoot]; ring))
    (4 * q * constantForm p q y + 4 * discriminantRoot p q y ^ 2) * h

/-- The linear element is a combination of the two equations. -/
theorem linear_eq (p q x y z : R) :
    linear₁ p q x y * z + linear₀ p q x y = quadraticCoeff p q y ^ 2 * surfacePoly x y z -
      (quadraticCoeff p q y * z - x * y * quadraticCoeff p q y - linearCoeff p q x y) *
        relationForm p q x y z := by
  simp only [relationForm_eq, linear₁, linear₀, surfacePoly]
  ring

/-- The second equation at the root of the linear element gives the eliminant. -/
theorem quadraticCoeff_sq_mul_eliminant (p q x y : R) (h : p ^ 2 - y * p * q + q ^ 2 = 1) :
    quadraticCoeff p q y * linear₀ p q x y ^ 2 -
        linearCoeff p q x y * linear₀ p q x y * linear₁ p q x y +
        constantCoeff p q x y * linear₁ p q x y ^ 2 =
      quadraticCoeff p q y ^ 2 * ((y + 2 - x ^ 2) *
        (constantForm p q y + squareForm p q y * x ^ 2 + q * x ^ 4)) := by
  simp only [linear₀, linear₁, quadraticCoeff, linearCoeff, constantCoeff, constantForm,
    squareForm]
  linear_combination ((p - q * (y + 1)) ^ 2 * (y + 2 - x ^ 2) * q * x ^ 4) * h

end Canon.PretzelTwoThree

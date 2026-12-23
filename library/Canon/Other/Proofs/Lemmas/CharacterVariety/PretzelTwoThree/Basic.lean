import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The trace equations of the pretzel knots `(-2, 3, 2 n + 1)`

The group of the pretzel knot `(-2, 3, 2 n + 1)` has two generators `a` and `w` and the one
relation `w ^ n * E = F * w ^ n` in two words `E` and `F`. In the traces `x`, `y`, `z` of `a`, `w`
and `a * w` its characters are cut out by the cubic `surfacePoly` and by `relationPoly n`. With
`p` and `q` the values at `y` of the Chebyshev polynomials `S (n - 1)` and `S (n - 2)`, the
elimination of `z` leaves the product of `y + 2 - x ^ 2`, the equation of the abelian characters,
and of `planeModel n`.

## Main results

* `Canon.PretzelTwoThree.eliminant_eq`: the eliminant is a combination of the two equations;
* `Canon.PretzelTwoThree.eliminant_mem_relationIdeal`: so it lies in their ideal.
-/

noncomputable section

open Polynomial.Chebyshev

namespace Canon.PretzelTwoThree

variable {R : Type*} [CommRing R]

/-- The difference of the traces of `E` and `F`, in the traces `x`, `y`, `z` of `a`, `w`, `a w`. -/
def surfacePoly (x y z : R) : R := x - x * y + (x ^ 2 + y ^ 2 - 3) * z - x * y * z ^ 2 + z ^ 3

/-- The difference of the traces of `w ^ n E a` and `F w ^ n a`, with `p` and `q` the values at
`y` of `S (n - 1)` and `S (n - 2)`. -/
def relationForm (p q x y z : R) : R :=
  p * (y ^ 2 + z ^ 2 - x * y * z - 2 + y) -
    q * ((y + 1) * (y ^ 2 + z ^ 2 - x * y * z - 2) - y + x * z + x ^ 2)

/-- The difference of the traces of `w ^ n E a` and `F w ^ n a`. -/
def relationPoly (n : ℤ) (x y z : R) : R :=
  relationForm ((S R (n - 1)).eval y) ((S R (n - 2)).eval y) x y z

/-- The coefficient of `x ^ 0` of the plane model, as a cubic form in `p` and `q`. -/
def constantForm (p q y : R) : R :=
  (y ^ 3 + y ^ 2 - y - 1) * p ^ 3 + (-y ^ 4 - y ^ 3 + 3 * y + 3) * (p ^ 2 * q) +
    (2 * y ^ 3 - 3 * y - 3) * (p * q ^ 2) + (-y ^ 2 + y + 1) * q ^ 3

/-- The coefficient of `x ^ 2` of the plane model, as a cubic form in `p` and `q`. -/
def squareForm (p q y : R) : R :=
  (2 - 2 * y) * p ^ 3 + (2 * y ^ 2 - 3 * y - 3) * (p ^ 2 * q) +
    (y ^ 2 + 3) * (p * q ^ 2) + (-y - 2) * q ^ 3

/-- The plane model of the non-abelian characters: an equation of degree four in `x`, with only
even powers. -/
def planeModel (n : ℤ) (x y : R) : R :=
  constantForm ((S R (n - 1)).eval y) ((S R (n - 2)).eval y) y +
    squareForm ((S R (n - 1)).eval y) ((S R (n - 2)).eval y) y * x ^ 2 +
    (S R (n - 2)).eval y * x ^ 4

/-- The eliminant of `z`: the abelian equation times the plane model. -/
def eliminant (n : ℤ) (x y : R) : R := (y + 2 - x ^ 2) * planeModel n x y

/-- The values at a point of two consecutive Chebyshev polynomials satisfy their quadratic
relation. -/
theorem sq_add_sq_sub_eq_one (n : ℤ) (y : R) :
    ((S R (n - 1)).eval y) ^ 2 - y * ((S R (n - 1)).eval y) * ((S R (n - 2)).eval y) +
      ((S R (n - 2)).eval y) ^ 2 = 1 := by
  have h := congrArg (Polynomial.eval y) (S_sq_add_S_sq R (n - 2))
  rw [show n - 2 + 1 = n - 1 by ring] at h
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_one] at h
  linear_combination h

/-- The eliminant is a combination of the two equations. -/
theorem eliminant_eq (n : ℤ) (x y z : R) :
    ∃ u v : R, eliminant n x y = u * surfacePoly x y z + v * relationPoly n x y z := by
  have hpq := sq_add_sq_sub_eq_one n y
  simp only [eliminant, planeModel, relationPoly]
  generalize (S R (n - 1)).eval y = p at hpq ⊢
  generalize (S R (n - 2)).eval y = q at hpq ⊢
  refine ⟨
      (x ^ 3 * y ^ 3 * p * q ^ 2 - 2 * x ^ 3 * y ^ 2 * p ^ 2 * q + 2 * x ^ 3 * y ^ 2 * p * q ^
      2 - x ^ 3 * y ^ 2 * q ^ 3 + x ^ 3 * y * p ^ 3 - 2 * x ^ 3 * y * p ^ 2 * q + x ^ 3 * y * p
      * q ^ 2 - 2 * x ^ 3 * y * q ^ 3 + x ^ 3 * p ^ 2 * q - x * y ^ 4 * p * q ^ 2 + 2 * x * y ^
      3 * p ^ 2 * q - 4 * x * y ^ 3 * p * q ^ 2 + x * y ^ 3 * q ^ 3 - x * y ^ 2 * p ^ 3 + 6 * x
      * y ^ 2 * p ^ 2 * q - 4 * x * y ^ 2 * p * q ^ 2 + 4 * x * y ^ 2 * q ^ 3 - 2 * x * y * p ^
      3 + x * y * p ^ 2 * q - 2 * x * y * p * q ^ 2 + 3 * x * y * q ^ 3 + x * p ^ 3 - 2 * x * p
      ^ 2 * q + x * p * q ^ 2) + (-x ^ 2 * y ^ 2 * p * q ^ 2 + 2 * x ^ 2 * y * p ^ 2 * q - 2 *
      x ^ 2 * y * p * q ^ 2 + x ^ 2 * y * q ^ 3 - x ^ 2 * p ^ 3 + 2 * x ^ 2 * p ^ 2 * q - 2 * x
      ^ 2 * p * q ^ 2 + x ^ 2 * q ^ 3 + y ^ 3 * p * q ^ 2 - 2 * y ^ 2 * p ^ 2 * q + 3 * y ^ 2 *
      p * q ^ 2 - y ^ 2 * q ^ 3 + y * p ^ 3 - 4 * y * p ^ 2 * q + 5 * y * p * q ^ 2 - 2 * y * q
      ^ 3 + p ^ 3 - 3 * p ^ 2 * q + 3 * p * q ^ 2 - q ^ 3) * z,
      (-x ^ 4 * y * p * q + x ^ 4 * p ^ 2 + x ^ 4 * q ^ 2 + x ^ 2 * y ^ 2 * p * q - 2 * x ^ 2 *
      y * p ^ 2 + 2 * x ^ 2 * y * p * q - x ^ 2 * y * q ^ 2 - 2 * x ^ 2 * p ^ 2 + x ^ 2 * p * q
      - 2 * x ^ 2 * q ^ 2 + y ^ 2 * p ^ 2 + 2 * y * p ^ 2 - 2 * y * p * q + p ^ 2 - 2 * p * q +
      q ^ 2) + (x ^ 3 * y ^ 2 * p * q - x ^ 3 * y * p ^ 2 + x ^ 3 * y * p * q - x ^ 3 * y * q ^
      2 - x ^ 3 * q ^ 2 - x * y ^ 3 * p * q + x * y ^ 2 * p ^ 2 - 3 * x * y ^ 2 * p * q + x * y
      ^ 2 * q ^ 2 + 2 * x * y * p ^ 2 - x * y * p * q + 3 * x * y * q ^ 2 - x * p ^ 2 + x * q ^
      2) * z + (-x ^ 2 * y * p * q + x ^ 2 * p ^ 2 - x ^ 2 * p * q + x ^ 2 * q ^ 2 + y ^ 2 * p
      * q - y * p ^ 2 + 2 * y * p * q - y * q ^ 2 - p ^ 2 + 2 * p * q - q ^ 2) * z ^ 2, ?_⟩
  simp only [constantForm, squareForm, surfacePoly, relationForm]
  linear_combination (-(y + 2 - x ^ 2) * q * x ^ 4) * hpq

/-- The ideal of the two trace equations. -/
def relationIdeal (n : ℤ) : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {surfacePoly (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2),
    relationPoly n (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2)}

/-- The eliminant lies in the ideal of the two trace equations. -/
theorem eliminant_mem_relationIdeal (n : ℤ) :
    eliminant n (MvPolynomial.X 0) (MvPolynomial.X 1) ∈ relationIdeal n := by
  obtain ⟨u, v, h⟩ := eliminant_eq n (MvPolynomial.X (R := ℂ) (0 : Fin 3)) (MvPolynomial.X 1)
    (MvPolynomial.X 2)
  exact h ▸ Ideal.mem_span_pair.2 ⟨u, v, rfl⟩

variable {R' : Type*} [CommRing R'] (f : R →+* R')

/-- The value of a Chebyshev polynomial commutes with ring homomorphisms. -/
theorem map_eval_S (n : ℤ) (y : R) : f ((S R n).eval y) = (S R' n).eval (f y) := by
  rw [← Polynomial.eval_map_apply, map_S]

/-- The cubic equation commutes with ring homomorphisms. -/
theorem map_surfacePoly (x y z : R) :
    f (surfacePoly x y z) = surfacePoly (f x) (f y) (f z) := by
  simp [surfacePoly, map_ofNat]

/-- The second equation commutes with ring homomorphisms. -/
theorem map_relationPoly (n : ℤ) (x y z : R) :
    f (relationPoly n x y z) = relationPoly n (f x) (f y) (f z) := by
  simp [relationPoly, relationForm, map_ofNat, map_eval_S]

/-- The plane model commutes with ring homomorphisms. -/
theorem map_planeModel (n : ℤ) (x y : R) :
    f (planeModel n x y) = planeModel n (f x) (f y) := by
  simp [planeModel, constantForm, squareForm, map_ofNat, map_eval_S]

/-- The eliminant commutes with ring homomorphisms. -/
theorem map_eliminant (n : ℤ) (x y : R) : f (eliminant n x y) = eliminant n (f x) (f y) := by
  simp [eliminant, map_planeModel, map_ofNat]

end Canon.PretzelTwoThree

end

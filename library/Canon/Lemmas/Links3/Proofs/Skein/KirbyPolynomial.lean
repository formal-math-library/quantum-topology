import Canon.Other.Proofs.Lemmas.Skein.Slide.SlideValue
import Canon.WRT.KirbyColor

/-!
# The Kirby colour as a polynomial in a curve

The proofs on slides write the Kirby colour of level `r` with the weights `(-1) ^ j [j + 1]`, given
by a recursion; the official Kirby colour takes the values of the Chebyshev polynomials at
`-A² - A⁻²`. They are the same polynomial.

## Main result

* `Published3.Links.kirbyPolynomial_eq_kirbyColor`
-/

namespace Published3.Links

/-- **Kirby colour.** The two Kirby colours of level `r` are the same polynomial, over every
commutative ring with a unit `A` and for every level. -/
theorem kirbyPolynomial_eq_kirbyColor {R : Type*} [CommRing R] (A : Rˣ) (r : ℕ) :
    Canon.Skein.Slide.kirbyPolynomial A r = WRT.kirbyColor A r := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Canon.Skein.Slide.kirbyWeight_eq_circleWeight, Polynomial.smul_eq_C_mul]
  rfl

end Published3.Links

import Canon.Bridge.Proofs.Export.TQFT.KirbyColour
import Canon.Export.Invariant.EvenKirbyColouring
import Canon.Export.TQFT.LevelConstants

/-!
# Kirby colours

The Kirby colours of `Canon.ProductToSum` and `Canon.Skein`, polynomials over any ring with a unit
`A`, agree with the published even Kirby colouring, over `ℤ[T;T⁻¹]`, and with the published Kirby
colour of a level, over `ℂ`.

## Main results

* `Published3.Links.evenKirbyColour_eq_map`: the even Kirby colour is the even Kirby colouring of
  the odd level `2 M + 1` at `T = A`.
* `Published3.Links.levelKirbyColour_eq`: the Kirby colours of a level are equal.
-/

open Polynomial
open scoped LaurentPolynomial

noncomputable section

namespace Published3.Links

/-- **The even Kirby colour.**  Over any commutative ring with a unit `A`, the colour
`Canon.ProductToSum.evenKirbyColour A M` is the published even Kirby colouring of the level
`2 M + 1` with `A` put for the variable of its coefficients. -/
theorem evenKirbyColour_eq_map {R : Type*} [CommRing R] (A : Rˣ) (M : ℕ) :
    Canon.ProductToSum.evenKirbyColour A M =
      (Export.evenKirbyColouring (2 * M + 1)).map
        (LaurentPolynomial.eval₂ (Int.castRingHom R) A) := by
  have hT : LaurentPolynomial.eval₂ (Int.castRingHom R) A
      (-LaurentPolynomial.T 2 - LaurentPolynomial.T (-2)) =
        -((A ^ (2 : ℤ) : Rˣ) : R) - ((A ^ (-2 : ℤ) : Rˣ) : R) := by
    simp
  rw [Export.evenKirbyColouring, show (2 * M + 1 - 1) / 2 = M by omega, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, map_C, Canon.ProductToSum.circleWeight, ← hT,
    ← Chebyshev.map_S (LaurentPolynomial.eval₂ (Int.castRingHom R) A), eval_map_apply,
    Nat.cast_mul, Nat.cast_ofNat]

/-- **The Kirby colour of a level.**  At a non-zero complex number the two Kirby colours of every
level are equal. -/
theorem levelKirbyColour_eq (A : ℂˣ) (p : ℕ) :
    Canon.Skein.levelKirbyColour A p = Export.levelKirbyColour p A :=
  Export.levelKirbyColour_eq_twistedColor p A

end Published3.Links

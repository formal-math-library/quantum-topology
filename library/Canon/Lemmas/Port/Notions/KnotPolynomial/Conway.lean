import Canon.Lemmas.Port.Notions.KnotPolynomial.Skein
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# The Conway polynomial

The Conway polynomial is characterised by its skein relation and its value on the unknot. The
substitution `z = t^(1/2) - t^(-1/2)` turns it into the Alexander polynomial in Conway's
normalisation.
-/

noncomputable section

namespace Port

open Polynomial

/-- A Conway invariant: a function from nonempty oriented link types to `ℤ[z]` that is `1` on the
unknot and satisfies `∇(L₊) - ∇(L₋) = z ∇(L₀)` on every skein triple.

-/
structure IsConwayInvariant (C : NonemptyLinkType → ℤ[X]) : Prop where
  /-- The value on the unknot is `1`. -/
  unknot : ∀ (L : Link) (h : L.numComponents ≠ 0), L.IsUnknot → C (.of L h) = 1
  /-- The skein relation. -/
  skein : ∀ (Lp Lm L₀ : Link) (hp : Lp.numComponents ≠ 0) (hm : Lm.numComponents ≠ 0)
    (h₀ : L₀.numComponents ≠ 0), Lp.IsSkeinTriple Lm L₀ →
    C (.of Lp hp) - C (.of Lm hm) = X * C (.of L₀ h₀)

/-- The change of variable from the Conway to the Alexander polynomial: `z` goes to
`t^(1/2) - t^(-1/2)`.

-/
def conwayToAlexander : ℤ[X] →ₐ[ℤ] LaurentPolynomial ℤ :=
  aeval (LaurentPolynomial.T 1 - LaurentPolynomial.T (-1))

end Port

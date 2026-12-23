/-
The twisted Alexander modules and polynomials of groups.
-/
import Canon.Lemmas.TwistedAlexander.Group
import Canon.Published3.TwistedAlexander.Group

/-!
# Twisted Alexander modules of groups

The proofs that compute with groups have their own names for the twisted homology of a group with
coefficients in `V[t^{±1}]` and for its orders.  These are the official twisted Alexander modules
and polynomials, for every group, homomorphism to the integers, representation and degree.

## Main results

* `Published3.Links.GroupAlexander.groupModule_eq`: the modules are equal.
* `Published3.Links.GroupAlexander.isGroupPolynomial_iff`: the polynomials are the same.
-/

namespace Published3.Links.GroupAlexander

open TwistedAlexanderB
open scoped LaurentPolynomial

variable {G R V : Type} [Group G] [CommRing R] [AddCommGroup V] [Module R V]
  (φ : G →* Multiplicative ℤ) (α : Representation R G V) (i : ℕ)

/-- The homology of the group with coefficients in `V[t^{±1}]` is its twisted Alexander module. -/
theorem groupModule_eq : groupModule φ α i = groupAlexanderModule φ α i :=
  rfl

/-- An order of that homology is a twisted Alexander polynomial of the group. -/
theorem isGroupPolynomial_iff (Δ : R[T;T⁻¹]) :
    IsGroupPolynomial φ α i Δ ↔ IsGroupTwistedAlexanderPolynomial φ α i Δ :=
  Iff.rfl

end Published3.Links.GroupAlexander

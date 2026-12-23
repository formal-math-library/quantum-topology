import Canon.Lemmas.TwistedAlexander.Space
import Canon.Published3.TwistedHomology.LowDegree

/-!
# Twisted Alexander modules in low degrees

In the degrees zero and one the proofs on twisted Alexander polynomials identify the twisted
Alexander module of a space with the homology of its fundamental group.  This is the inverse of the
official isomorphism between the homology of the fundamental group and the homology of the space
with local coefficients, for the coefficients of the twisted Alexander module.
-/

open scoped LaurentPolynomial

namespace Published3.Links.LowDegree

open TwistedAlexanderB

/-- The isomorphism of the twisted Alexander module with the homology of the fundamental group is
the inverse of the official one. -/
theorem moduleLinearEquivGroupModule_eq {N : Type} [TopologicalSpace N] {x₀ : N} {R V : Type}
    [CommRing R] [AddCommGroup V] [Module R V] (φ : FundamentalGroup N x₀ →* Multiplicative ℤ)
    (α : Representation R (FundamentalGroup N x₀) V) (i : ℕ) (hi : i ≤ 1) :
    moduleLinearEquivGroupModule φ α i hi =
      (lowDegreeHomologyIso (Rep.of (coefficientRep φ α)) i hi).symm.toLinearEquiv := by
  have h : AlgebraicTopology.groupHomologyIsoUniversalCoverHomology R[T;T⁻¹]
      (Rep.of (coefficientRep φ α)) i hi = lowDegreeHomologyIso (Rep.of (coefficientRep φ α)) i hi :=
    CategoryTheory.Iso.ext_inv
      (TwistedHomology.groupHomologyIsoUniversalCoverHomology_inv _ i hi)
  rw [← h]
  rfl

end Published3.Links.LowDegree

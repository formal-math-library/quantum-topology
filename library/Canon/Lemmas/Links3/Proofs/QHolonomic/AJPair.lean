import Canon.Lemmas.Links3.Proofs.CharacterVariety.APolynomial
import Canon.Lemmas.Links3.Proofs.QHolonomic.AJProperty
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Recurrence.Reduction
import Canon.Published3.QHolonomic.AJPair

/-!
# The relation of the AJ conjecture: two versions that agree

Some proofs compare a sequence `J` of Laurent polynomials with a polynomial `A` in `M` and `L` by
`Canon.IsAJPair`, which takes recurrence polynomials over `ℂ[t, t⁻¹]` with integer coefficients,
and a knot in space with its A-polynomial by `Canon.Knot.HasAJPropertyWith`. They agree with the
official `Published3.IsAJPair` and `Published3.HasAJPropertyWith`.

## Main results

* `Published3.Links.isAJPair_iff`: for all sequences and polynomials.
* `Published3.Links.hasAJPropertyWith_iff`: for all knots in space.
-/

open scoped Manifold LaurentPolynomial
open Polynomial

namespace Published3.Links

/-- **AJ pairs.** A sequence of Laurent polynomials and a polynomial form an AJ pair in the sense of
the proofs exactly when they form an official one. -/
theorem isAJPair_iff {J : ℤ → ℤ[T;T⁻¹]} {A : ℂ[X][X]} :
    Canon.IsAJPair J A ↔ IsAJPair J A := by
  refine exists_congr fun α => ?_
  rw [isRecurrencePolynomial_int_iff, Recurrence.mEssentiallyEqual_iff]
  exact and_congr_right fun h => and_iff_right (Canon.reduceAtNegOne_ne_zero h.2.1)

/-- **The AJ property with a given A-polynomial.** A knot in space has the AJ property with the
polynomial `B` in the sense of the proofs exactly when it has the official one with a polynomial
with integer coefficients which, read as a polynomial in `L` over the polynomials in `M`, is `B`. -/
theorem hasAJPropertyWith_iff {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {B : ℂ[X][X]} :
    K.toPeriodOneKnot.HasAJPropertyWith B ↔ ∃ A : MvPolynomial (Fin 2) ℤ,
      HasAJPropertyWith K.toSphere A ∧ (MvPolynomial.aeval ![X, C X] A : ℂ[X][X]) = B := by
  have hK : Canon.CharacterVariety.IsKnotAPolynomial K.toPeriodOneKnot.1.sphereImage B ↔
      ∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K.toSphere A ∧
        (MvPolynomial.aeval ![X, C X] A : ℂ[X][X]) = B := by
    simp only [APolynomial.aeval_eq_toIterated_map, ← APolynomials.isKnotAPolynomial_iff,
      ← Knot.Link.sphereImage_toPeriodOne]
    rfl
  have hJ : (∃ D : Canon.LinkDiagram,
        D.Represents K.toPeriodOne ∧ Canon.IsAJPair D.coloredJones B) ↔
      ∃ J : ℤ → ℤ[T;T⁻¹], ColoredJones.IsJonesFunction K.toSphere J ∧ IsAJPair J B := by
    simp only [isAJPair_iff]
    constructor
    · rintro ⟨D, hD, h⟩
      obtain ⟨J, hJ⟩ := ColoredJones.exists_isJonesFunction ℤ K.toSphere
      exact ⟨_, hJ.eq_coloredJones (.refl _) hD ▸ hJ, h⟩
    · rintro ⟨J, hJ, h⟩
      obtain ⟨D, hD⟩ := K.toPeriodOne.exists_represents
      exact ⟨D, hD, hJ.eq_coloredJones (.refl _) hD ▸ h⟩
  refine (and_congr hK hJ).trans ⟨?_, ?_⟩
  · rintro ⟨⟨A, hA, rfl⟩, h⟩
    exact ⟨A, ⟨hA, h⟩, rfl⟩
  · rintro ⟨A, ⟨hA, h⟩, rfl⟩
    exact ⟨⟨A, hA, rfl⟩, h⟩

end Published3.Links

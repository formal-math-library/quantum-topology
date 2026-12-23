/-
The grading of forms in dimension four whose index is the signature.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.Coefficients

/-!
# The signature grading in dimension four

On the coefficients of forms of all degrees in dimension four the signature grading takes degree
`k` to degree `4 - k`: it is the star up to a sign that depends on the degree, the star itself on
degree two.  In Clifford terms it is minus the product with the volume element.

## Main definition

* `FormCoeff.signatureGrading`.

## Main results

* `FormCoeff.signatureGrading_two`: on degree two it is the star.
* `FormCoeff.signatureGrading_signatureGrading`: it is an involution.
-/

open Finset

noncomputable section

namespace FormCoeff

/-- The sign of the signature grading at a set `S`: minus the sign of the square of a word in
`4 - S.card` letters times the sign of `S` followed by its complement. -/
def gradingSign (S : Finset (Fin 4)) : ℝ := -(-1) ^ (Sᶜ.card * (Sᶜ.card + 1) / 2) * starSign S

/-- The signature grading of the coefficients in dimension four. -/
def signatureGrading : Coeff 4 →L[ℝ] Coeff 4 := signedReindex gradingSign (·ᶜ)

/-- The coefficients of the signature grading. -/
theorem signatureGrading_apply (u : Coeff 4) (S : Finset (Fin 4)) :
    signatureGrading u S = gradingSign S * u Sᶜ := rfl

/-- A set and its complement carry the same sign. -/
theorem gradingSign_mul_compl (S : Finset (Fin 4)) : gradingSign S * gradingSign Sᶜ = 1 := by
  have h := starSign_mul_starSign_compl S
  have hc : Sᶜ.card = 4 - S.card := by rw [card_compl, Fintype.card_fin]
  have hS : S.card ≤ 4 := card_le_univ S
  simp only [gradingSign, compl_compl, mul_mul_mul_comm _ (starSign S), neg_mul_neg, h, hc]
  interval_cases S.card <;> norm_num

/-- **The signature grading is an involution.** -/
theorem signatureGrading_signatureGrading (u : Coeff 4) :
    signatureGrading (signatureGrading u) = u := by
  ext S
  rw [signatureGrading_apply, signatureGrading_apply, ← mul_assoc, gradingSign_mul_compl, one_mul,
    compl_compl]

/-- **On degree two the signature grading is the star.** -/
theorem signatureGrading_two (u : Coeff 4) {S : Finset (Fin 4)} (hS : S.card = 2) :
    signatureGrading u S = star u S := by
  have hc : Sᶜ.card = 2 := by rw [card_compl, Fintype.card_fin, hS]
  have h := starSign_mul_starSign_compl S
  rw [hS, hc] at h
  have h2 : starSign S = starSign Sᶜ := by
    calc starSign S = starSign S * (starSign Sᶜ * starSign Sᶜ) := by
          rw [starSign_mul_self, mul_one]
      _ = _ := by rw [← mul_assoc, h]; norm_num
  rw [signatureGrading_apply, star_apply, gradingSign, hc, h2]
  norm_num

end FormCoeff

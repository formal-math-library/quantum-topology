/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.RowChart
import Mathlib.RingTheory.MvPolynomial.Localization

/-!
# The functions on the row space where a function of rank `n + 1` is invertible

Inverting a function of rank `n + 1` in the functions on the row space gives the polynomials in
the free entries over the localised functions of rank `n + 1`.  Where the function of a chart is
invertible so is the word matrix of the chart.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `OblomkovRozansky.Markov.isLocalization_rowRing`: the localisation.
* `OblomkovRozansky.Markov.isChartRing_of_isUnit`: the charts.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The function of a chart of rank `n + 1` is the product of the corner minors of the generic
word matrix. -/
theorem closureCover_fn_eq_cornerMinors (w : ChartIndex (n + 1)) :
    (⟨_, ((closureCover (n + 1)).fn w).2.1.1⟩ : restrictedRing (n + 1)) =
      cornerMinors (wordMatrix (baseFamily n) (baseVec n) (ofLex w.1)) := by
  apply Subtype.ext
  funext z
  show ((closureCover (n + 1)).fn w : RestrictedPoint (n + 1) → ℂ) z = baseEval n z _
  have h := cornerMinors_wordMatrix_map (Z := baseFamily n) (v := baseVec n)
    (baseEval n z).toRingHom (ofLex w.1)
  have h₁ : (fun a => (baseFamily n a).map (baseEval n z).toRingHom) = z.triple.pair := by
    funext a; ext i k; rfl
  have h₂ : (baseEval n z).toRingHom ∘ baseVec n = z.triple.v := by funext i; rfl
  rw [h₁, h₂] at h
  rw [closureCover_fn_apply, chartFunction, evalAt_chartMinor]
  exact h

/-- **Where the function of a chart is invertible so is its word matrix.** -/
theorem isChartRing_of_isUnit {A : Type*} [CommRing A] {φ : restrictedRing (n + 1) →+* A}
    (w : ChartIndex (n + 1))
    (h : IsUnit (φ ⟨_, ((closureCover (n + 1)).fn w).2.1.1⟩)) :
    IsChartRing φ (ofLex w.1) ∧ IsSuffixClosed (ofLex w.1) := by
  refine ⟨isUnit_det_of_cornerMinors ?_, isSuffixClosed_of_mem_chartWords w.2⟩
  rw [closureCover_fn_eq_cornerMinors, ← cornerMinors_wordMatrix_map] at h
  exact h

variable (n) in
/-- A function on the row space as a polynomial over a ring to which those of rank `n + 1` map. -/
def rowLocalisation {A : Type*} [CommRing A] (φ : restrictedRing (n + 1) →+* A) :
    rowRing n →+* MvPolynomial (RowIndex n) A :=
  (MvPolynomial.map φ).comp ((rowRingEquiv n).symm : rowRing n →+* _)

/-- **Inverting a function of rank `n + 1` in the functions on the row space.** -/
theorem isLocalization_rowRing (a : restrictedRing (n + 1)) {A : Type*} [CommRing A]
    [Algebra (restrictedRing (n + 1)) A] [IsLocalization.Away a A] :
    @IsLocalization _ _ (Submonoid.powers (pullRow n a)) (MvPolynomial (RowIndex n) A) _
      (rowLocalisation n (algebraMap (restrictedRing (n + 1)) A)).toAlgebra := by
  let := MvPolynomial.algebraMvPolynomial (σ := RowIndex n) (R := restrictedRing (n + 1)) (S := A)
  have h : IsLocalization ((Submonoid.powers a).map (C (σ := RowIndex n)))
      (MvPolynomial (RowIndex n) A) := MvPolynomial.isLocalization _ _
  convert IsLocalization.isLocalization_of_base_ringEquiv
    ((Submonoid.powers a).map (C (σ := RowIndex n))) (MvPolynomial (RowIndex n) A)
    (rowRingEquiv n).toRingEquiv using 1
  rw [Submonoid.map_powers, Submonoid.map_powers]
  · exact congrArg Submonoid.powers (rowPolynomial_C a).symm
  · exact congrArg RingHom.toAlgebra (RingHom.ext fun _ => rfl)

end OblomkovRozansky.Markov

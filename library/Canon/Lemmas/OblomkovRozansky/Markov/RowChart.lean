/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FreeHilbertFibreMinors
import Canon.Lemmas.OblomkovRozansky.Markov.RowCover

/-!
# The covers of the row space over a chart of one rank less

Over a ring `A` to which the functions of rank `n + 1` map so that the word matrix of a chart `w₀`
becomes invertible, the polynomials in the free entries are those in translation coordinates over
the polynomials in the homogeneous coordinates.  The members of the cover of the triples become
constants times linear forms in the homogeneous coordinates, the members with `w₀` behind one more
word units times these coordinates, and the roots of the first row partial derivatives.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.rowChartEquiv`: the coordinates over the chart.

## Main results

* `OblomkovRozansky.Markov.exists_map_memberPolynomial_eq`,
  `OblomkovRozansky.Markov.map_memberPolynomial_free`: the members.
* `OblomkovRozansky.Markov.map_translation_eq_pderiv`: the translations.
-/

noncomputable section

open Matrix MvPolynomial

namespace OblomkovRozansky.Markov

variable {n : ℕ} {A : Type*} [CommRing A] (φ : restrictedRing (n + 1) →+* A)
  (w₀ : Fin (n + 1) → List (Fin 2))

/-- The word matrix of the chart over `A` is invertible. -/
abbrev IsChartRing : Prop :=
  IsUnit (wordMatrix (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n) w₀).det

variable {φ w₀} [DecidablePred (· ∈ Set.range w₀)]

/-- **The free entries over a chart**: polynomials in translation coordinates over those in the
homogeneous coordinates. -/
def rowChartEquiv (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀) :
    MvPolynomial (Fin (n + 1)) (MvPolynomial (FreeWord w₀) A) ≃ₐ[A] MvPolynomial (RowIndex n) A :=
  chartEquiv (φ ∘ baseCorner n) hw hsuf

theorem map_memberPolynomial (l : List (Fin 2)) (w : Fin (n + 1) → List (Fin 2)) :
    MvPolynomial.map φ (memberPolynomial l w) =
      (wordMatrix
        (extendFamily (fun a => ((baseFamily n a).map φ).map C) (C ∘ (φ ∘ baseCorner n))
          (universalRow A (Fin 2) (n + 1)))
        (extendVec (C ∘ (φ ∘ baseVec n)) (universalRow A (Fin 2) (n + 1)))
        (Fin.cons l w)).det := by
  unfold memberPolynomial
  refine (map_det_wordMatrix (R := MvPolynomial (RowIndex n) (restrictedRing (n + 1)))
    (S := MvPolynomial (RowIndex n) A) (MvPolynomial.map φ) _ _ _).trans (congrArg Matrix.det ?_)
  congr 1
  · funext a
    ext i k
    induction i using Fin.cases <;> induction k using Fin.cases <;>
      simp [extendFamily, universalRow]
  · funext i
    induction i using Fin.cases <;> simp [extendVec, universalRow]

/-- **The member of any tuple is a linear form in the homogeneous coordinates.** -/
theorem exists_map_memberPolynomial_eq (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (l : List (Fin 2)) (w : Fin (n + 1) → List (Fin 2)) :
    ∃ c : FreeWord w₀ → A,
      MvPolynomial.map φ (memberPolynomial l w) = rowChartEquiv hw hsuf (C (∑ p, C (c p) * X p)) :=
  (exists_det_universalRow_eq hw hsuf (Fin.cons l w)).imp fun _ h =>
    (map_memberPolynomial l w).trans h

/-- **The member of a free word before the chart is a unit times its coordinate.** -/
theorem map_memberPolynomial_free (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (p : FreeWord w₀) :
    MvPolynomial.map φ (memberPolynomial (p.1.1 :: w₀ p.1.2) w₀) =
      C (wordMatrix (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n) w₀).det *
        rowChartEquiv hw hsuf (C (X p)) :=
  (map_memberPolynomial _ _).trans (det_wordMatrix_universalRow hw hsuf p)

omit [DecidablePred (· ∈ Set.range w₀)] in
theorem comp_translationVector (j : Fin (n + 1)) :
    (fun o => φ (translationVector j o)) = rowEquiv.symm
      (translate (fun a => (baseFamily n a).map φ) (φ ∘ baseVec n) (φ ∘ baseCorner n)
        (Pi.single j 1) 0) := by
  funext o
  rcases o with _ | ⟨a, i⟩
  · simp [translationVector, translate, dotProduct, Pi.single_apply, apply_ite]
  · simp [translationVector, translate, dotProduct, Pi.single_apply, apply_ite]
    split_ifs <;> simp_all

omit [DecidablePred (· ∈ Set.range w₀)] in
/-- The derivation of a root of the first row commutes with the map to `A`. -/
theorem map_translation (j : Fin (n + 1))
    (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) :
    MvPolynomial.map φ (mkDerivation _ (fun o => C (σ := RowIndex n) (translationVector j o)) p) =
      mkDerivation A (fun o => C (φ (translationVector j o))) (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    simp only [Derivation.leibniz, mkDerivation_X, smul_eq_mul, map_add, map_mul, hp, map_X, map_C]

/-- **The roots of the first row are the partial derivatives in the translation coordinates.** -/
theorem map_translation_eq_pderiv (hw : IsChartRing φ w₀) (hsuf : IsSuffixClosed w₀)
    (j : Fin (n + 1)) (p : MvPolynomial (RowIndex n) (restrictedRing (n + 1))) :
    (rowChartEquiv hw hsuf).symm (MvPolynomial.map φ (mkDerivation _ (fun o => C (translationVector j o)) p)) =
      pderiv j ((rowChartEquiv hw hsuf).symm (MvPolynomial.map φ p)) := by
  obtain ⟨q, hq⟩ := (rowChartEquiv hw hsuf).surjective (MvPolynomial.map φ p)
  rw [map_translation, ← hq, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_eq]
  simp only [congrFun (comp_translationVector (φ := φ) j)]
  exact chartEquiv_pderiv hw hsuf j q

end OblomkovRozansky.Markov

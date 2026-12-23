/-
Translations with gauge fields and a chiral field on the plane, as a local L∞ algebra.
-/
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedRelations
import Canon.Lemmas.RefinedNotions.LocalConstancy.GaugedTableFields
import Canon.Lemmas.RefinedNotions.LocalConstancy.Partial

/-!
# Gauged translations of the plane

The differential forms on the plane with values in the translations, a chiral field on which they
act, and the duals of both make a classical field theory. The constant ghosts are the translations
of the plane, so these are homotopic to zero on observables, but the chiral field keeps the
observables from being locally constant.

## Main definitions

* `RefinedNotions.LocalConstancy.gaugedTranslations`: the theory.
-/

open BVTheory FurtherTheory.BVExamples MeasureTheory
open scoped ContDiff

noncomputable section

namespace RefinedNotions.LocalConstancy

/-- The fields with their pairing. -/
def pairedFields : PairedBundle 2 (EuclideanSpace ℝ (Fin 2)) where
  bundle := euclideanBundle 2 degree
  density := volume
  isSmoothPositiveDensity x := ⟨fun _ => 1, contDiffOn_const, fun _ _ => one_pos, by
    simp [chartAt_self_eq]⟩
  pairing _ := Matrix.of fun a b => (dualPairing a b : ℝ)
  coevaluation _ := Matrix.of fun a b => (-1 : ℝ) ^ degree a * dualPairing b a
  contMDiff_pairing _ _ := contMDiff_const
  contMDiff_coevaluation _ _ := contMDiff_const
  pairing_eq _ := by simp
  coevaluation_eq _ := by simp
  pairing_eq_zero _ a b h := by
    have : ∀ a b : Fin 24, degree a + degree b ≠ 1 → dualPairing a b = 0 := by decide +kernel
    simp [this a b h]
  pairing_swap _ a b := by
    have h : ∀ a b : Fin 24, dualPairing b a = -dualPairing a b ∧
      (dualPairing a b = 0 ∨ degree a * degree b % 2 = 0) := by decide +kernel
    rcases (h a b).2 with h' | h'
    · simp [(h a b).1, h']
    · simp [(h a b).1, (Int.even_iff.2 h').neg_one_zpow]
  coevaluation_pairing _ a c := by
    have h : ∀ a c : Fin 24, ∑ b, dualPairing b a * dualPairing b c = if a = c then 1 else 0 := by
      decide +kernel
    have hs : (-1 : ℝ) ^ degree a * (-1 : ℝ) ^ degree a = 1 := by
      rw [← mul_zpow, neg_one_mul, neg_neg, one_zpow]
    refine (Finset.sum_congr rfl fun b _ => ?_).trans
      ((Int.cast_sum _ _).symm.trans ((congrArg Int.cast (h a c)).trans ?_))
    · simp only [Matrix.of_apply, Int.cast_mul]
      rw [← mul_assoc, hs, one_mul]
    · simp [Matrix.one_apply]

/-- **The gauged translations of the plane**, a theory with 24 fields. -/
def gaugedTranslations : LInfinityTheory 2 (EuclideanSpace ℝ (Fin 2)) where
  toPairedBundle := pairedFields
  bracket := tableBracket linearTable binaryTable
  bracket_zero := rfl
  isPolyDifferentialOperator := isPolyDifferentialOperator_tableBracket
  bracket_projectKernel _ s _ := congrArg _ (projectKernel_of_proj_eq_one (fun _ => rfl) s)
  projectField_bracket _ _ _ := projectField_euclideanBundle _ _
  bracket_eq_zero := tableBracket_eq_zero (by decide +kernel) (by decide +kernel)
  bracket_reindex := tableBracket_reindex (by decide +kernel)
  coderivationSquare_eq_zero := coderivationSquare_tableBracket derivativesCancel_one
    derivativesCancel_two derivativesCancel_three
  isEllipticComplex := isEllipticComplex_linearTable
  isSymmetric_pairing := isSymmetric_dualPairing

end RefinedNotions.LocalConstancy

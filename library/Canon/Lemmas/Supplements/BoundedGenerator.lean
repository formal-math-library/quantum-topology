/-
The functional calculus of a unitary group whose generator is a bounded operator.
-/
import Canon.Lemmas.Analysis.UnitaryGroup.Calculus
import Canon.Lemmas.TopologicalFour.LTwoSignature.SpectralMeasure
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Unitary groups with a bounded generator

A bounded self-adjoint operator `A` on a Hilbert space is the generator of the unitary group
`exp (i t A)`, and the functional calculus of this group is the continuous functional calculus
of `A`.

## Main results

* `Supplements.unitaryGroup_exp`: the operators `exp (i t A)` form a unitary group.
* `Supplements.calculus_eq_cfc`: the two functional calculi agree.
-/

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace

namespace Supplements

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : H →L[ℂ] H}

/-- The operators `exp (i t A)` of a bounded self-adjoint operator `A` form a unitary group. -/
theorem unitaryGroup_exp (hA : IsSelfAdjoint A) :
    UnitaryGroup fun t : ℝ => NormedSpace.exp ((t * Complex.I : ℂ) • A) where
  map_zero := by simp
  map_add s t := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    rw [← NormedSpace.exp_add_of_commute (((Commute.refl A).smul_left _).smul_right _), ← add_smul,
      ← add_mul, Complex.ofReal_add]
  norm_map t x := by
    have ht : IsSelfAdjoint ((t : ℂ) • A) :=
      IsSelfAdjoint.smul (isSelfAdjoint_iff.2 (Complex.conj_ofReal t)) hA
    have h := (selfAdjoint.expUnitary ⟨_, ht⟩).prop
    rw [selfAdjoint.expUnitary_coe, smul_smul, mul_comm Complex.I] at h
    exact ContinuousLinearMap.norm_map_of_mem_unitary h x
  continuous x := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (H →L[ℂ] H)
    exact (NormedSpace.exp_continuous.comp (by fun_prop)).clm_apply continuous_const

/-- A finite measure that integrates the real continuous functions of a bounded self-adjoint
operator at a vector integrates the bounded complex ones too. -/
theorem inner_cfc_eq_integral (hA : IsSelfAdjoint A) {v : H} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ g : ℝ → ℝ, Continuous g → ((∫ x, g x ∂μ : ℝ) : ℂ) = ⟪v, cfc g A v⟫_ℂ) (f : ℝ →ᵇ ℂ) :
    ⟪v, cfc (fun z : ℂ => f z.re) A v⟫_ℂ = ∫ x, f x ∂μ := by
  have hn : IsStarNormal A := hA.isStarNormal
  have hf : (fun z : ℂ => f z.re) =
      fun z => ((f z.re).re : ℂ) + Complex.I * ((f z.re).im : ℂ) := by
    funext z
    rw [mul_comm, Complex.re_add_im]
  rw [hf, cfc_add A _ _, cfc_const_mul _ _ A, ← cfc_real_eq_complex fun x => (f x).re,
    ← cfc_real_eq_complex fun x => (f x).im, add_apply, smul_apply, inner_add_right,
    inner_smul_right, ← hμ _ (by fun_prop), ← hμ _ (by fun_prop), mul_comm]
  exact integral_re_add_im (f.integrable μ)

/-- The functional calculus of the unitary group `exp (i t A)` of a bounded self-adjoint operator
`A` is the continuous functional calculus of `A`. -/
theorem calculus_eq_cfc {U : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U) (hA : IsSelfAdjoint A)
    (h : ∀ t : ℝ, U t = NormedSpace.exp ((t * Complex.I : ℂ) • A)) (f : ℝ →ᵇ ℂ) :
    hU.calculus f = cfc (fun z : ℂ => f z.re) A := by
  have hn : IsStarNormal A := hA.isStarNormal
  have hexp (t : ℝ) : U t = cfc (fun z : ℂ => TrigPoly.char t z.re) A := by
    rw [h, ← CFC.complex_exp_eq_normedSpace_exp (hn.smul _), ← cfc_comp_smul _ _ A]
    refine cfc_congr fun z hz => ?_
    simp only [TrigPoly.char_apply]
    rw [smul_eq_mul, hA.mem_spectrum_eq_re hz, Complex.ofReal_re, Complex.ofReal_mul,
      mul_right_comm]
  refine (hU.eq_calculus_of_inner fun v => ?_).symm
  obtain ⟨μ, _, -, hμ⟩ := TopologicalFour.LTwo.exists_spectralMeasure hA fun _ : Unit => v
  replace hμ : ∀ g : ℝ → ℝ, Continuous g → ((∫ x, g x ∂μ : ℝ) : ℂ) = ⟪v, cfc g A v⟫_ℂ :=
    fun g hg => by simpa using hμ g hg
  have hμv : hU.spectralMeasure v = μ := Measure.ext_of_charFun <| funext fun t => by
    rw [show charFun (hU.spectralMeasure v) t = _ from (hU.exists_spectralMeasure v).choose_spec.2 t,
      hexp, inner_cfc_eq_integral hA hμ, charFun_apply_real]
    simp [TrigPoly.char_apply]
  rw [inner_cfc_eq_integral hA hμ, hμv]

end Supplements

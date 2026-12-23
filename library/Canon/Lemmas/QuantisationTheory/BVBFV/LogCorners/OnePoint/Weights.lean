/-
Weights of logarithms on Euclidean space and the splitting off of one component.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Radial.LogPower
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integrals over the coordinates of one point

Products of powers of logarithms of some components, restricted to their positive values, are
integrable on bounded sets of `ℝⁿ`, and an integral over `ℝⁿ` is an integral over one component
followed by one over the others.

## Main definitions

* `QuantisationTheory.BVBFV.logWeight`: the product of powers of logarithms on a box.
* `QuantisationTheory.BVBFV.insertComp`: a component and the others.

## Main results

* `QuantisationTheory.BVBFV.integrable_logWeight`
* `QuantisationTheory.BVBFV.integral_eq_integral_insertComp`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set Function
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

open Classical in
/-- On the box of radius `R` the product over the components in `P` of powers of their logarithms
where they are positive; zero elsewhere. -/
def logWeight (P : Set (Fin n)) (e : Fin n → ℕ) (R : ℝ) (a : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∏ i, (if i ∈ P then (Ioc 0 R).indicator (fun t => Real.log t ^ e i) (a i)
    else (Icc (-R) R).indicator (fun _ => (1 : ℝ)) (a i))

/-- **The weight is integrable.** -/
theorem integrable_logWeight (P : Set (Fin n)) (e : Fin n → ℕ) (R : ℝ) :
    Integrable (logWeight P e R) := by
  classical
  have h : Integrable fun x : Fin n → ℝ => ∏ i,
      (if i ∈ P then (Ioc 0 R).indicator (fun t => Real.log t ^ e i)
        else (Icc (-R) R).indicator (fun _ => (1 : ℝ))) (x i) := by
    refine Integrable.fintype_prod fun i => ?_
    split_ifs
    · exact (integrableOn_log_pow_Ioc (e i) R).integrable_indicator measurableSet_Ioc
    · exact (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine (((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp
    h.aestronglyMeasurable).2 h).congr (Filter.Eventually.of_forall fun a => ?_)
  simp only [comp_apply, logWeight]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> rfl

/-- The weight lives in the box. -/
theorem logWeight_eq_zero (P : Set (Fin n)) (e : Fin n → ℕ) (R : ℝ)
    {a : EuclideanSpace ℝ (Fin n)} (ha : ¬ ∀ i, |a i| ≤ R) : logWeight P e R a = 0 := by
  push Not at ha
  obtain ⟨i, hi⟩ := ha
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  split_ifs
  · refine indicator_of_notMem (fun h => ?_) _
    rw [abs_of_pos h.1] at hi
    exact hi.not_ge h.2
  · exact indicator_of_notMem (fun h => hi.not_ge (abs_le.2 h)) (fun _ => (1 : ℝ))

/-- The box is compact. -/
theorem isCompact_box (R : ℝ) :
    IsCompact {a : EuclideanSpace ℝ (Fin n) | ∀ i, |a i| ≤ R} := by
  have h : {a : EuclideanSpace ℝ (Fin n) | ∀ i, |a i| ≤ R} =
      (PiLp.homeomorph 2 fun _ : Fin n => ℝ) ⁻¹' (univ.pi fun _ => Icc (-R) R) := by
    ext a
    simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
    rfl
  rw [h]
  exact (Homeomorph.isCompact_preimage _).2 (isCompact_univ_pi fun _ => isCompact_Icc)

variable {n' : ℕ}

/-- The vector with component `b` equal to `τ` and the others given. -/
def insertComp (b : Fin (n' + 1)) (τ : ℝ) (a : Fin n' → ℝ) : EuclideanSpace ℝ (Fin (n' + 1)) :=
  WithLp.toLp 2 (b.insertNth τ a)

theorem insertComp_self (b : Fin (n' + 1)) (τ : ℝ) (a : Fin n' → ℝ) : insertComp b τ a b = τ := by
  simp [insertComp]

/-- The vector is smooth in the component and the others. -/
theorem contDiff_insertComp (b : Fin (n' + 1)) :
    ContDiff ℝ ∞ fun p : ℝ × (Fin n' → ℝ) => insertComp b p.1 p.2 := by
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (n' + 1) => ℝ).symm.contDiff.comp
    (contDiff_pi.2 fun i => ?_)
  induction i using b.succAboveCases with
  | x => simpa using contDiff_fst
  | p i => simpa [Function.comp_def] using (contDiff_apply ℝ ℝ i).comp contDiff_snd

/-- **An integral over `ℝⁿ` is one over a component and one over the others.** -/
theorem integral_eq_integral_insertComp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (b : Fin (n' + 1)) {F : EuclideanSpace ℝ (Fin (n' + 1)) → W} (hF : Integrable F) :
    ∫ a, F a = ∫ τ, ∫ a, F (insertComp b τ a) := by
  let e : EuclideanSpace ℝ (Fin (n' + 1)) ≃ᵐ ℝ × (Fin n' → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin (n' + 1) → ℝ)).symm.trans
      (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) b)
  have he : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n' + 1))).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n' + 1) => ℝ) b)
  have h : ∀ p, F (e.symm p) = F (insertComp b p.1 p.2) := fun p => rfl
  have hint : Integrable (fun p => F (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [← he.symm.integral_comp e.symm.measurableEmbedding, Measure.volume_eq_prod,
    integral_prod _ hint]
  simp only [h]

end QuantisationTheory.BVBFV

end

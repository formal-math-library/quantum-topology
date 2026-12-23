import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Smearing.VolumeDegree
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# The measure of an image

A map of hyperbolic space with continuously differentiable lift to the cone of forms multiplies
the hyperbolic measure by at most its Jacobian.

## Main results

* `Canon.UpperHalfSpace3.hyperbolicMeasure_image_le_lintegral`
-/

noncomputable section

open MeasureTheory Set Topology Filter
open scoped ENNReal

namespace Canon.UpperHalfSpace3

variable {f : UpperHalfSpace3 → UpperHalfSpace3}

/-- A map with continuous lift is continuous. -/
theorem continuous_of_continuousOn_coneLift (hf : ContinuousOn (coneLift f) timelike) :
    Continuous f := by
  refine (continuousOn_rayPoint.comp_continuous
    (hf.comp_continuous continuous_lorentzPoint lorentzPoint_timelike)
    fun p => coneLift_mem f (lorentzPoint_timelike p)).congr fun p => ?_
  have h : rayPoint (lorentzPoint p) = p := by simpa using rayPoint_smul_lorentzPoint one_pos p
  simp only [Function.comp_apply]
  rw [rayPoint_coneLift f (lorentzPoint_timelike p), h]

/-- The forms below the shell of an image are images of such forms. -/
theorem coneSet_image_inter_belowShell_subset (A : Set UpperHalfSpace3) :
    coneSet (f '' A) ∩ belowShell ⊆ coneLift f '' (coneSet A ∩ belowShell) := by
  rintro x ⟨⟨hx, a, ha, hax⟩, -, hx1⟩
  have hc := Real.sqrt_pos.2 (formInner_self_pos hx)
  set y := √(formInner x x) • lorentzPoint a
  have hy : y ∈ timelike := smul_mem_timelike (lorentzPoint_timelike a) hc
  have hyx : coneLift f y = x := by
    rw [coneLift_smul_lorentzPoint f hc, hax, ← eq_smul_lorentzPoint hx]
  refine ⟨y, ⟨⟨hy, ?_⟩, hy, ?_⟩, hyx⟩
  · rwa [mem_preimage, rayPoint_smul_lorentzPoint hc]
  · rwa [mem_ofPred_eq, ← formInner_coneLift f hy, hyx]

/-- The image of a measurable set has at most the measure that the Jacobian gives the set. -/
theorem hyperbolicMeasure_image_le_lintegral (hf : ContDiffOn ℝ 1 (coneLift f) timelike)
    {A : Set UpperHalfSpace3} (hA : MeasurableSet A) :
    hyperbolicMeasure (f '' A) ≤
      ∫⁻ p in A, ENNReal.ofReal |liftJacobian f p| ∂hyperbolicMeasure := by
  classical
  have hfc := continuous_of_continuousOn_coneLift hf.continuousOn
  have hJc : Continuous fun p => |liftJacobian f p| := (continuous_liftJacobian hf).abs
  have hJ : Measurable fun p => ENNReal.ofReal |liftJacobian f p| := hJc.measurable.ennreal_ofReal
  -- for open sets the forms below the shell do it
  have hopen : ∀ O, IsOpen O → hyperbolicMeasure (f '' O) ≤
      ∫⁻ p in O, ENNReal.ofReal |liftJacobian f p| ∂hyperbolicMeasure := by
    intro O hO
    have him : MeasurableSet (f '' O) := by
      obtain ⟨F, hFc, -, hFO, -⟩ := hO.exists_iUnion_isClosed
      have hO' : O = ⋃ n, ⋃ k, F n ∩ compactCovering UpperHalfSpace3 k := by
        simp only [← inter_iUnion, iUnion_compactCovering, inter_univ, hFO]
      rw [hO', image_iUnion]
      simp only [image_iUnion]
      exact .iUnion fun n => .iUnion fun k =>
        (((isCompact_compactCovering _ k).inter_left (hFc n)).image hfc).measurableSet
    set r : (Fin 4 → ℝ) → UpperHalfSpace3 := timelike.piecewise rayPoint fun _ => default
    have hm : Measurable r :=
      continuousOn_rayPoint.measurable_piecewise continuousOn_const isOpen_timelike.measurableSet
    have hS : MeasurableSet (coneSet O ∩ belowShell) :=
      (measurableSet_coneSet hO.measurableSet).inter measurableSet_belowShell
    have hder : ∀ x ∈ coneSet O ∩ belowShell,
        HasFDerivWithinAt (coneLift f) (fderiv ℝ (coneLift f) x) (coneSet O ∩ belowShell) x :=
      fun x hx => (((hf.differentiableOn one_ne_zero).differentiableAt
        (isOpen_timelike.mem_nhds hx.1.1)).hasFDerivAt).hasFDerivWithinAt
    calc hyperbolicMeasure (f '' O)
        = 2 * volume (coneSet (f '' O) ∩ belowShell) := hyperbolicMeasure_eq_volume_coneSet him
      _ ≤ 2 * ∫⁻ x in coneSet O ∩ belowShell, ENNReal.ofReal |liftJacobian f (rayPoint x)| := by
          refine mul_le_mul_right ?_ _
          refine (measure_mono (coneSet_image_inter_belowShell_subset O)).trans
            ((addHaar_image_le_lintegral_abs_det_fderiv volume hS hder).trans (le_of_eq ?_))
          exact setLIntegral_congr_fun hS fun x hx => by
            simp only [det_fderiv_coneLift hf hx.1.1]
      _ = ∫⁻ p in O, ENNReal.ofReal |liftJacobian f p| ∂hyperbolicMeasure := by
          have hset : r ⁻¹' O ∩ belowShell = coneSet O ∩ belowShell := by
            ext x
            simp +contextual [coneSet, r, belowShell]
          rw [hyperbolicMeasure_eq_map, setLIntegral_map hO.measurableSet hJ hm,
            Measure.restrict_smul, lintegral_smul_measure,
            Measure.restrict_restrict (hm hO.measurableSet), hset, smul_eq_mul]
          exact congrArg _ (setLIntegral_congr_fun hS fun x hx => by simp [r, hx.1.1])
  -- open sets approximate from outside
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  have : IsLocallyFiniteMeasure hyperbolicMeasure := inferInstance
  set ν := hyperbolicMeasure.withDensity fun p => ENNReal.ofReal |liftJacobian f p|
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hJc
  rw [← withDensity_apply _ hA, Set.measure_eq_iInf_isOpen A ν]
  refine le_iInf₂ fun O hAO => le_iInf fun hO => ?_
  refine (measure_mono (image_mono hAO)).trans ((hopen O hO).trans ?_)
  rw [withDensity_apply _ hO.measurableSet]

end Canon.UpperHalfSpace3

end

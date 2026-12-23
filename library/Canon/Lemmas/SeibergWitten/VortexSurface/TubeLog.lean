/-
Logarithms of functions without zeros in a tube about a closed orbit.
-/
import Canon.Lemmas.EulerStructure.Locus.WindingLog
import Canon.Lemmas.Lasagna.CoreFilling.FramingPath
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Logarithms in a tube

A periodic continuous function without zeros in a tube about a closed orbit is, near the orbit, a
phase that turns along the orbit times an exponential, which is cut off near the boundary.

## Main result

* `SeibergWitten.VortexSurface.exists_log_tube`: the logarithm.
-/

open Complex Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Logarithms in a tube.** The quotient by the exponential is smooth where the function is. -/
theorem exists_log_tube {g : ℝ × ℂ → ℂ} {l R : ℝ} (hl : 0 < l) (hR : 0 < R)
    (hg : ContinuousOn g {p | ‖p.2‖ < R}) (h0 : ∀ p : ℝ × ℂ, ‖p.2‖ < R → g p ≠ 0)
    (hgl : ∀ t z, g (t + l, z) = g (t, z))
    (hs : ContDiffOn ℝ ∞ g {p | R / 3 < ‖p.2‖ ∧ ‖p.2‖ < R}) :
    ∃ (d : ℤ) (G : ℝ × ℂ → ℂ), Continuous G ∧ (∀ t z, G (t + l, z) = G (t, z)) ∧
      (∀ p : ℝ × ℂ, 3 * R / 4 ≤ ‖p.2‖ → G p = 0) ∧
      (∀ p : ℝ × ℂ, ‖p.2‖ < R / 2 → g p * exp (-G p) = exp (2 * Real.pi * I * d * p.1 / l)) ∧
      ContDiffOn ℝ ∞ (fun p => g p * exp (-G p)) {p | ‖p.2‖ < R} := by
  have hπ := Real.pi_pos
  obtain ⟨d, Φ, hΦ, hΦl, hgΦ⟩ := SmoothEulerStructure.Locus.exists_log_solid
    (h := fun p => g (p.1 * l / (2 * Real.pi), p.2)) (ρ := 7 * R / 8) (by positivity)
    (hg.comp (by fun_prop) fun p (hp : ‖p.2‖ ≤ 7 * R / 8) => show ‖p.2‖ < R by linarith)
    (fun p hp => h0 _ (show ‖p.2‖ < R by linarith)) fun t z => by
      have h2 : (t + 2 * Real.pi) * l / (2 * Real.pi) = t * l / (2 * Real.pi) + l := by field_simp
      simp only [h2, hgl]
  set F : ℝ × ℂ → ℂ := fun p => Φ (p.1 * (2 * Real.pi) / l, p.2)
  have hF (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ 7 * R / 8) :
      g p = exp (2 * Real.pi * I * d * p.1 / l) * exp (F p) := by
    have h3 := hgΦ (p.1 * (2 * Real.pi) / l, p.2) hp
    have h4 : p.1 * (2 * Real.pi) / l * l / (2 * Real.pi) = p.1 := by field_simp
    simp only [h4] at h3
    rw [h3]
    congr 2
    push_cast
    ring
  have hFc (p : ℝ × ℂ) (hp : ‖p.2‖ < 7 * R / 8) : ContinuousAt F p := by
    refine ContinuousAt.comp (f := fun p : ℝ × ℂ => (p.1 * (2 * Real.pi) / l, p.2))
      (hΦ.continuousAt ?_) (by fun_prop)
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds
      (show ‖((p.1 * (2 * Real.pi) / l, p.2) : ℝ × ℂ).2‖ < 7 * R / 8 from hp)] with q hq
      using le_of_lt hq
  set ψ : ℂ → ℝ := fun z => Real.smoothTransition ((9 * R ^ 2 / 16 - ‖z‖ ^ 2) / (5 * R ^ 2 / 16))
  have hψ : ContDiff ℝ ∞ ψ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)
  have hψ1 {z : ℂ} (hz : ‖z‖ ≤ R / 2) : ψ z = 1 := by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 ?_)
    nlinarith [norm_nonneg z]
  have hψ0 {z : ℂ} (hz : 3 * R / 4 ≤ ‖z‖) : ψ z = 0 := by
    refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
    nlinarith [norm_nonneg z]
  have hG0 {p : ℝ × ℂ} (hp : 3 * R / 4 < ‖p.2‖) : (fun p : ℝ × ℂ => (ψ p.2 : ℂ) * F p) =ᶠ[𝓝 p]
      fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hp] with q hq
    rw [hψ0 (le_of_lt hq), ofReal_zero, zero_mul]
  have h2 (p : ℝ × ℂ) (hp : ‖p.2‖ < R / 2) :
      g p * exp (-(ψ p.2 * F p)) = exp (2 * Real.pi * I * d * p.1 / l) := by
    rw [hF p (by linarith), hψ1 hp.le, ofReal_one, one_mul, mul_assoc, ← exp_add, add_neg_cancel,
      exp_zero, mul_one]
  refine ⟨d, fun p => ψ p.2 * F p, continuous_iff_continuousAt.2 fun p => ?_, fun t z => ?_,
    fun p hp => by simp only [hψ0 hp, ofReal_zero, zero_mul], h2, fun p hp => ?_⟩
  · rcases lt_or_ge ‖p.2‖ (7 * R / 8) with h | h
    · exact (continuous_ofReal.comp (hψ.continuous.comp continuous_snd)).continuousAt.mul (hFc p h)
    · exact continuousAt_const.congr (hG0 (by linarith)).symm
  · have h3 : (t + l) * (2 * Real.pi) / l = t * (2 * Real.pi) / l + 2 * Real.pi := by field_simp
    simp only [F, h3, hΦl]
  · refine ContDiffAt.contDiffWithinAt ?_
    rcases lt_or_ge ‖p.2‖ (R / 2) with h | h
    · refine ((contDiff_phase d l).comp contDiff_fst).contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h] with q hq
        using h2 q hq
    · have h3 : ContDiffAt ℝ ∞ g p := hs.contDiffAt
        (((isOpen_lt continuous_const continuous_snd.norm).inter
          (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
            ⟨(by linarith : R / 3 < ‖p.2‖), hp⟩)
      refine h3.mul (ContDiffAt.cexp (ContDiffAt.neg ?_))
      rcases lt_or_ge ‖p.2‖ (7 * R / 8) with h4 | h4
      · refine ((ofRealCLM.contDiff.comp hψ).comp contDiff_snd).contDiffAt.mul
          (Lasagna.contDiffAt_of_exp_eq
            (f := fun p => (exp (2 * Real.pi * I * d * p.1 / l))⁻¹ * g p) (hFc p h4)
            ((((contDiff_phase d l).comp contDiff_fst).contDiffAt.inv (exp_ne_zero _)).mul h3) ?_)
        filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds h4] with q hq
        rw [hF q (le_of_lt hq), inv_mul_cancel_left₀ (exp_ne_zero _)]
      · exact contDiffAt_const.congr_of_eventuallyEq (hG0 (by linarith))

end SeibergWitten.VortexSurface

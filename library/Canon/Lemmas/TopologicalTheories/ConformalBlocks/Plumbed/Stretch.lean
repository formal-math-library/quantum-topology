/-
Radial maps between the annuli of two parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Profile
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Radial maps between annuli

The annuli `t / δ < |z| < δ` of two parameters `t` below `ρ ^ 2`, where `ρ < δ`, are carried to one
another by a radial map which is the identity from the radius `ρ` on and multiplies by the quotient
of the parameters up to the radius `t / ρ`.

## Main results

* `FarTopology.ConformalBlocks.exists_annulusStretch`: such a map exists.
-/

open Set
open scoped ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

/-- **Annuli of two parameters** are carried to one another by a radial map that is the identity
near the outer circle and a dilation near the inner one. -/
theorem exists_annulusStretch {t₀ t ρ : ℝ} (ht₀ : 0 < t₀) (ht : 0 < t) (hρ : 0 < ρ)
    (h₀ : t₀ < ρ ^ 2) (h : t < ρ ^ 2) :
    ∃ F : ℂ → ℂ, (∀ z ≠ 0, ContDiffAt ℝ ∞ F z ∧ ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt F D z ∧ 0 < D.det) ∧
      (∀ z ≠ 0, ∃ k : ℝ, 0 < k ∧ F z = k * z) ∧ (∀ z, ρ ≤ ‖z‖ → F z = z) ∧
      (∀ z ≠ 0, ‖z‖ ≤ t₀ / ρ → F z = t / t₀ * z) ∧
      ∀ δ, ρ < δ → BijOn F {z | t₀ / δ < ‖z‖ ∧ ‖z‖ < δ} {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} := by
  have hq : 0 < t / t₀ := div_pos ht ht₀
  obtain ⟨M, hM, hM', hl, hr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (f := fun x => x + Real.log (t / t₀)) (g := fun x => x) (a := Real.log (t₀ / ρ))
    (b := Real.log ρ) (contDiff_id.add contDiff_const) contDiff_id (fun x => by simp)
    (fun x => by simp) (Real.log_lt_log (div_pos ht₀ hρ) (by rwa [div_lt_iff₀ hρ, ← sq])) (by
      rw [← Real.log_mul (div_pos ht₀ hρ).ne' hq.ne']
      refine Real.log_lt_log (by positivity) ?_
      rw [show t₀ / ρ * (t / t₀) = t / ρ by field_simp, div_lt_iff₀ hρ, ← sq]
      exact h)
  have hmono : StrictMono M := strictMono_of_deriv_pos hM'
  have hlow : ∀ x, 0 < x → x ≤ t₀ / ρ → M (Real.log x) = Real.log (x * (t / t₀)) := fun x hx h => by
    rw [hl _ (Real.log_le_log hx h), Real.log_mul hx.ne' hq.ne']
  have hhigh : ∀ x, ρ ≤ x → M (Real.log x) = Real.log x := fun x h => hr _ (Real.log_le_log hρ h)
  set F := radialMap (M ∘ Real.log) with hF
  have hFz : ∀ z, F z = (Real.exp (M (Real.log ‖z‖)) * ‖z‖⁻¹ : ℝ) * z := fun z => rfl
  have hnorm : ∀ z ≠ 0, ‖F z‖ = Real.exp (M (Real.log ‖z‖)) := fun z hz => norm_radialMap _ hz
  refine ⟨F, fun z hz => ⟨?_, ?_⟩, fun z hz => ⟨_, ?_, hFz z⟩, fun z hz => ?_, fun z hz hz' => ?_,
    fun δ hδ => ?_⟩
  · have hn : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_id.norm ℝ hz
    have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (((hM.contDiffAt.comp z (hn.log hn0)).exp).mul (hn.inv hn0))).mul contDiffAt_id
  · have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hd : HasDerivAt (M ∘ Real.log) (deriv M (Real.log ‖z‖) * ‖z‖⁻¹) ‖z‖ :=
      ((hM.differentiable (by simp)) _).hasDerivAt.comp _ (Real.hasDerivAt_log hn0.ne')
    obtain ⟨D, hD, hdet⟩ := det_fderiv_radialMap hz hd
    exact ⟨D, hD, hdet ▸ div_pos (mul_pos (mul_pos (hM' _) (inv_pos.2 hn0))
      (pow_pos (Real.exp_pos _) 2)) hn0⟩
  · exact mul_pos (Real.exp_pos _) (inv_pos.2 (norm_pos_iff.2 hz))
  · have hn0 : 0 < ‖z‖ := hρ.trans_le hz
    rw [hFz, hhigh _ hz, Real.exp_log hn0, mul_inv_cancel₀ hn0.ne', Complex.ofReal_one, one_mul]
  · have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz
    rw [hFz, hlow _ hn0 hz', Real.exp_log (mul_pos hn0 hq), mul_right_comm,
      mul_inv_cancel₀ hn0.ne', one_mul, Complex.ofReal_div]
  · have hδ0 : 0 < δ := hρ.trans hδ
    have h1 : M (Real.log (t₀ / δ)) = Real.log (t / δ) := by
      rw [hlow _ (div_pos ht₀ hδ0) (div_le_div_of_nonneg_left ht₀.le hρ hδ.le)]
      congr 1
      field_simp
    have h2 : M (Real.log δ) = Real.log δ := hhigh δ hδ.le
    have hne : ∀ {s : ℝ} {z : ℂ}, 0 < s → s / δ < ‖z‖ → z ≠ 0 := fun hs hz h => by
      rw [h, norm_zero] at hz
      exact (div_pos hs hδ0).not_gt hz
    refine ⟨fun z hz => ?_, fun z hz z' hz' e => ?_, fun ζ hζ => ?_⟩
    · have hz0 := hne ht₀ hz.1
      have hn0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have h3 := hmono (Real.log_lt_log (div_pos ht₀ hδ0) hz.1)
      have h4 := hmono (Real.log_lt_log hn0 hz.2)
      rw [h1] at h3
      rw [h2] at h4
      show t / δ < ‖F z‖ ∧ ‖F z‖ < δ
      rw [hnorm z hz0]
      exact ⟨(Real.log_lt_iff_lt_exp (div_pos ht hδ0)).1 h3, (Real.lt_log_iff_exp_lt hδ0).1 h4⟩
    · have hz0 := hne ht₀ hz.1
      have hz0' := hne ht₀ hz'.1
      have h3 := congrArg norm e
      rw [hnorm z hz0, hnorm z' hz0'] at h3
      have h4 : ‖z‖ = ‖z'‖ := Real.log_injOn_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 hz0')
        (hmono.injective (Real.exp_injective h3))
      rw [hFz, hFz, h4] at e
      refine mul_left_cancel₀ ?_ e
      exact_mod_cast (mul_pos (Real.exp_pos _) (inv_pos.2 (norm_pos_iff.2 hz0'))).ne'
    · have hζ0 := hne ht hζ.1
      have hn0 : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
      obtain ⟨x, hx, hxζ⟩ := intermediate_value_Ioo
        (Real.log_le_log (div_pos ht₀ hδ0) (by
          rw [div_le_iff₀ hδ0]; nlinarith : t₀ / δ ≤ δ)) hM.continuous.continuousOn
        (show Real.log ‖ζ‖ ∈ Ioo (M (Real.log (t₀ / δ))) (M (Real.log δ)) by
          rw [h1, h2]
          exact ⟨Real.log_lt_log (div_pos ht hδ0) hζ.1, Real.log_lt_log hn0 hζ.2⟩)
      have hz : ‖((Real.exp x * ‖ζ‖⁻¹ : ℝ) : ℂ) * ζ‖ = Real.exp x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc,
          inv_mul_cancel₀ hn0.ne', mul_one]
      refine ⟨((Real.exp x * ‖ζ‖⁻¹ : ℝ) : ℂ) * ζ, ⟨?_, ?_⟩, ?_⟩
      · rw [hz]; exact (Real.log_lt_iff_lt_exp (div_pos ht₀ hδ0)).1 hx.1
      · rw [hz]; exact (Real.lt_log_iff_exp_lt hδ0).1 hx.2
      · rw [hFz, hz, Real.log_exp, hxζ, Real.exp_log hn0, ← mul_assoc, ← Complex.ofReal_mul]
        rw [show ‖ζ‖ * (Real.exp x)⁻¹ * (Real.exp x * ‖ζ‖⁻¹) = 1 by
          field_simp, Complex.ofReal_one, one_mul]

end FarTopology.ConformalBlocks

end

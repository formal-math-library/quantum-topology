/-
Exponential decay of vortices on the plane.
-/
import Canon.Lemmas.Analysis.LaplacianDecay
import Canon.Lemmas.SeibergWitten.PlaneVortex.Gradient

/-!
# Exponential decay of vortices

Where a vortex `α` has no zero, `φ = -log |α|²` satisfies `Δφ = 2κ (1 - |α|²)`. As `φ` tends to
zero at infinity, comparison with an exponential gives its decay, and the equation that of its
derivatives.

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.isBigO_iteratedFDeriv`: all derivatives of `log |α|²` and of
  `1 - |α|²` decay exponentially.
* `SeibergWitten.PlaneVortex.IsVortex.exists_decay`: so does the covariant derivative.
-/

open Asymptotics Complex Filter InnerProductSpace Laplacian Metric StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α : ℂ → ℂ} {z : ℂ}

/-- The Laplacian of the logarithm of the squared norm, off the zeros. -/
theorem IsVortex.laplacian_log (h : IsVortex κ q α) (hz : α z ≠ 0) :
    Δ (fun w => Real.log (‖α w‖ ^ 2)) z = -(2 * κ * (1 - ‖α z‖ ^ 2)) := by
  have hα := h.contDiff_section
  have hβ := (contDiff_del h.contDiff_connection hα).1
  have hn (w : ℂ) (hw : α w ≠ 0) : ‖α w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw)
  have hl (w : ℂ) (hw : α w ≠ 0) : ContDiffAt ℝ ∞ (fun w => Real.log (‖α w‖ ^ 2)) w :=
    (hα.norm_sq ℝ).contDiffAt.log (hn w hw)
  set t : ℂ → ℂ := fun w => del q α w * (α w)⁻¹ with ht
  have h0 : ∀ᶠ w in 𝓝 z, α w ≠ 0 := hα.continuous.continuousAt.eventually_ne hz
  have h1 (w : ℂ) (hw : α w ≠ 0) :
      wirtinger (fun w => (Real.log (‖α w‖ ^ 2) : ℂ)) w = 2⁻¹ * t w := by
    refine (eq_wirtinger_of_fderiv_apply (b := 2⁻¹ * conj (t w)) fun v => ?_).1
    have h2 : HasFDerivAt (fun w => (Real.log (‖α w‖ ^ 2) : ℂ))
        (ofRealCLM.comp ((‖α w‖ ^ 2)⁻¹ • fderiv ℝ (fun w => ‖α w‖ ^ 2) w)) w :=
      ofRealCLM.hasFDerivAt.comp w
        ((((hα.norm_sq ℝ).differentiable (by simp)) w).hasFDerivAt.log (hn w hw))
    have h3 : conj (α w) ≠ 0 := (map_ne_zero _).2 hw
    rw [h2.fderiv, ContinuousLinearMap.comp_apply, smul_apply, h.fderiv_norm_sq, ofRealCLM_apply,
      smul_eq_mul, ofReal_mul, re_eq_add_conj, ofReal_inv, ofReal_pow, ← mul_conj', ht]
    simp only [map_mul, map_inv₀, conj_conj]
    field_simp
  have hts : ContDiffAt ℝ ∞ t z := hβ.contDiffAt.mul (hα.contDiffAt.inv hz)
  have h2 : 2 * wirtingerBar t z = -(2 * κ * (1 - ‖α z‖ ^ 2)) := by
    have h3 : del q α =ᶠ[𝓝 z] fun w => t w * α w := by
      filter_upwards [h0] with w hw
      rw [ht, inv_mul_cancel_right₀ hw]
    have h4 : dbar q (del q α) z = dbar q (fun w => t w * α w) z := by
      rw [dbar, dbar, (wirtinger_congr h3).2, h3.eq_of_nhds]
    rw [h.dbar_del, (del_mul (hts.differentiableAt (by simp)) (hα.differentiable (by simp) z)).2,
      h.dbar_eq_zero, mul_zero, add_zero] at h4
    exact (mul_right_cancel₀ hz h4).symm
  have h3 : wirtinger (fun w => (Real.log (‖α w‖ ^ 2) : ℂ)) =ᶠ[𝓝 z] fun w => 2⁻¹ * t w :=
    h0.mono h1
  have hl2 := contDiffAt_infty.1 (hl z hz) 2
  apply ofReal_injective
  calc ((Δ (fun w => Real.log (‖α w‖ ^ 2)) z : ℝ) : ℂ)
      = Δ (fun w => (Real.log (‖α w‖ ^ 2) : ℂ)) z :=
        (hl2.laplacian_CLM_comp_left (l := ofRealCLM)).symm
    _ = 4 * wirtingerBar (wirtinger fun w => (Real.log (‖α w‖ ^ 2) : ℂ)) z :=
        laplacian_eq_wirtinger (ofRealCLM.contDiff.contDiffAt.comp z hl2)
    _ = 2 * wirtingerBar t z := by
        rw [(wirtinger_congr h3).2, (wirtinger_const_mul _ (hts.differentiableAt (by simp))).2]
        ring
    _ = _ := by rw [h2]; push_cast; rfl

/-- Near infinity a vortex is the exponential of a smooth function that decays exponentially. -/
theorem IsVortex.exists_potential (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ (R : ℝ) (φ : ℂ → ℝ), ContDiff ℝ ∞ φ ∧ (∀ w, R < ‖w‖ → α w ≠ 0) ∧
      (∀ w, R < ‖w‖ → φ w = -Real.log (‖α w‖ ^ 2)) ∧
      (∀ w, R < ‖w‖ → Δ φ w = 2 * κ * (1 - ‖α w‖ ^ 2)) ∧
      φ =O[cocompact ℂ] fun z => Real.exp (-√κ * ‖z‖) := by
  have hα := h.contDiff_section
  have h0 : ∀ᶠ w in cocompact ℂ, 1 / 2 < ‖α w‖ ^ 2 :=
    ((h.tendsto_norm hκ).pow 2).eventually_const_lt (by norm_num)
  rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h0
  obtain ⟨R₀, -, hR₀⟩ := h0
  set R : ℝ := max R₀ 1 with hR
  have hR1 : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  set b : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR1, lt_add_one R⟩ with hb
  have hpos (w : ℂ) : 0 < ‖α w‖ ^ 2 + b w := by
    rcases le_total ‖w‖ R with hw | hw
    · rw [b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)]
      positivity
    · have := hR₀ (le_trans (le_max_left _ _) hw)
      linarith [b.nonneg (x := w)]
  have hbw (w : ℂ) (hw : R + 1 ≤ ‖w‖) : b w = 0 := b.zero_of_le_dist (by simpa using hw)
  have hw0 (w : ℂ) (hw : R + 1 ≤ ‖w‖) : 1 / 2 < ‖α w‖ ^ 2 :=
    hR₀ ((le_max_left R₀ 1).trans (by linarith))
  set φ : ℂ → ℝ := fun w => -Real.log (‖α w‖ ^ 2 + b w) with hφ
  have hφw (w : ℂ) (hw : R + 1 ≤ ‖w‖) : φ w = -Real.log (‖α w‖ ^ 2) := by
    rw [hφ]
    simp only [hbw w hw, add_zero]
  have hφs : ContDiff ℝ ∞ φ := ((hα.norm_sq ℝ).add b.contDiff).log (fun w => (hpos w).ne') |>.neg
  have hα0 (w : ℂ) (hw : R + 1 ≤ ‖w‖) : α w ≠ 0 := fun hz => by
    have := hw0 w hw
    norm_num [hz] at this
  have hφ0 (w : ℂ) (hw : R + 1 ≤ ‖w‖) : 0 ≤ φ w ∧ φ w ≤ 2 * (1 - ‖α w‖ ^ 2) := by
    have h1 := hw0 w hw
    have h2 : 0 < ‖α w‖ ^ 2 := by linarith
    have h3 : ‖α w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (h.norm_le_one w)
    have h4 := Real.one_sub_inv_le_log_of_pos h2
    have h5 : (‖α w‖ ^ 2)⁻¹ ≤ 3 - 2 * ‖α w‖ ^ 2 := by
      rw [inv_le_iff_one_le_mul₀ h2]
      linarith [mul_nonneg (sub_nonneg.2 h1.le) (sub_nonneg.2 h3)]
    rw [hφw w hw]
    exact ⟨neg_nonneg.2 (Real.log_nonpos h2.le h3), by linarith⟩
  have hlim : Tendsto φ (cocompact ℂ) (𝓝 0) := by
    have h1 := (((h.tendsto_norm hκ).pow 2).log (by norm_num)).neg
    rw [one_pow, Real.log_one, neg_zero] at h1
    refine h1.congr' ?_
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 1)] with w hw
    exact (hφw w hw).symm
  have hΔ (w : ℂ) (hw : R + 1 < ‖w‖) : Δ φ w = 2 * κ * (1 - ‖α w‖ ^ 2) := by
    have h1 : φ =ᶠ[𝓝 w] -fun w => Real.log (‖α w‖ ^ 2) :=
      (continuous_norm.continuousAt.eventually_const_lt hw).mono fun w hw => hφw w hw.le
    rw [(laplacian_congr_nhds h1).eq_of_nhds, laplacian_neg, Pi.neg_apply,
      h.laplacian_log (hα0 w hw.le), neg_neg]
  have hle (z : ℂ) (hz : R + 1 ≤ ‖z‖) : φ z ≤ Real.exp (-√κ * (‖z‖ - (R + 1))) := by
    refine LaplacianDecay.le_exp_of_le_laplacian (Real.sqrt_pos.2 hκ) (by positivity)
      (contDiff_infty.1 hφs 2) hlim (fun w hw => ?_) (fun w hw _ => ?_) hz
    · linarith [(hφ0 w hw).2, hw0 w hw]
    · rw [hΔ w hw, Real.sq_sqrt hκ.le]
      linarith [mul_le_mul_of_nonneg_left (hφ0 w hw.le).2 hκ.le]
  refine ⟨R + 1, φ, hφs, fun w hw => hα0 w hw.le, fun w hw => hφw w hw.le, hΔ,
    IsBigO.of_bound (Real.exp (√κ * (R + 1))) ?_⟩
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (R + 1)] with z hz
  rw [Real.norm_of_nonneg (hφ0 z hz).1, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  exact (hle z hz).trans_eq (by ring_nf)

/-- All derivatives of `log |α|²` and of `1 - |α|²` decay exponentially. -/
theorem IsVortex.isBigO_iteratedFDeriv (h : IsVortex κ q α) (hκ : 0 < κ) (n : ℕ) :
    iteratedFDeriv ℝ n (fun w => Real.log (‖α w‖ ^ 2)) =O[cocompact ℂ]
        (fun z => Real.exp (-√κ * ‖z‖)) ∧
      iteratedFDeriv ℝ n (fun w => 1 - ‖α w‖ ^ 2) =O[cocompact ℂ]
        fun z => Real.exp (-√κ * ‖z‖) := by
  obtain ⟨R, φ, hφ, hα0, hφw, hΔ, hφO⟩ := h.exists_potential hκ
  have hρ : ContDiff ℝ ∞ fun w => ‖α w‖ ^ 2 := h.contDiff_section.norm_sq ℝ
  set u : ℂ → ℝ := fun w => 1 - ‖α w‖ ^ 2 with hu
  have hus : ContDiff ℝ ∞ u := contDiff_const.sub hρ
  have huO : u =O[cocompact ℂ] fun z => Real.exp (-√κ * ‖z‖) := by
    refine (IsBigO.of_norm_eventuallyLE ?_).trans hφO
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with w hw
    have h1 : 0 < ‖α w‖ ^ 2 := by have := hα0 w hw; positivity
    have h2 : 0 ≤ u w := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) (h.norm_le_one w))
    rw [Real.norm_of_nonneg h2, hφw w hw]
    linarith [Real.log_le_sub_one_of_pos h1]
  have hdu (w : ℂ) (hw : R < ‖w‖) : fderiv ℝ u w = fderiv ℝ φ w - u w • fderiv ℝ φ w := by
    have h1 : ‖α w‖ ^ 2 ≠ 0 := by have := hα0 w hw; positivity
    have h2 : φ =ᶠ[𝓝 w] fun w => -Real.log (‖α w‖ ^ 2) :=
      (continuous_norm.continuousAt.eventually_const_lt hw).mono hφw
    have h3 := (((hρ.differentiable (by simp)) w).hasFDerivAt.log h1).fun_neg
    calc fderiv ℝ u w = ‖α w‖ ^ 2 • fderiv ℝ φ w := by
          rw [h2.fderiv_eq, h3.fderiv, hu, fderiv_const_sub, smul_neg, smul_inv_smul₀ h1]
      _ = _ := by rw [← one_smul ℝ (fderiv ℝ φ w), smul_smul, smul_smul, ← sub_smul]; simp [hu]
  have key : iteratedFDeriv ℝ n φ =O[cocompact ℂ] (fun z => Real.exp (-√κ * ‖z‖)) ∧
      iteratedFDeriv ℝ n u =O[cocompact ℂ] fun z => Real.exp (-√κ * ‖z‖) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        exact ⟨(isBigO_of_le _ fun _ => norm_iteratedFDeriv_zero.le).trans hφO,
          (isBigO_of_le _ fun _ => norm_iteratedFDeriv_zero.le).trans huO⟩
      | succ n =>
        have h1 : iteratedFDeriv ℝ (n + 1) φ =O[cocompact ℂ] fun z => Real.exp (-√κ * ‖z‖) := by
          refine LaplacianDecay.isBigO_iteratedFDeriv hφ hφO fun k hk => ?_
          have h2 : iteratedFDeriv ℝ k (Δ φ) =ᶠ[cocompact ℂ] (2 * κ) • iteratedFDeriv ℝ k u := by
            refine (LaplacianDecay.iteratedFDeriv_eventuallyEq (g := fun w => (2 * κ) • u w) hΔ
              k).trans (.of_forall fun w => ?_)
            exact iteratedFDeriv_const_smul_apply' (hus.of_le (mod_cast le_top)).contDiffAt
          exact h2.trans_isBigO ((ih k (by lia)).2.const_smul_left _)
        have h2 : ∀ k ≤ n, iteratedFDeriv ℝ k (fderiv ℝ φ) =O[cocompact ℂ]
            fun z => Real.exp (-√κ * ‖z‖) := fun k hk => by
          refine (isBigO_of_le _ fun _ => norm_iteratedFDeriv_fderiv.le).trans ?_
          rcases hk.lt_or_eq with hk | rfl
          · exact (ih (k + 1) (by lia)).1
          · exact h1
        have hφ' : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right le_rfl
        refine ⟨h1, (isBigO_of_le _ fun _ => norm_iteratedFDeriv_fderiv.ge).trans
          ((LaplacianDecay.iteratedFDeriv_eventuallyEq hdu n).trans_isBigO ?_)⟩
        rw [fun_iteratedFDeriv_sub (hφ'.of_le (mod_cast le_top))
          ((hus.fun_smul hφ').of_le (mod_cast le_top))]
        exact (h2 n le_rfl).sub (LaplacianDecay.isBigO_iteratedFDeriv_smul (Real.sqrt_nonneg κ) hus
          hφ' (fun k hk => (ih k (by lia)).2) h2)
  refine ⟨?_, key.2⟩
  have h1 : ∀ w, R < ‖w‖ → Real.log (‖α w‖ ^ 2) = (-φ) w := fun w hw => by
    rw [Pi.neg_apply, hφw w hw, neg_neg]
  refine (LaplacianDecay.iteratedFDeriv_eventuallyEq h1 n).trans_isBigO ?_
  rw [iteratedFDeriv_neg]
  exact key.1.neg_left

/-- **Exponential decay of vortices.** -/
theorem IsVortex.exists_decay (h : IsVortex κ q α) (hκ : 0 < κ) :
    ∃ c, 0 < c ∧ (∃ C, ∀ z, ‖del q α z‖ ≤ C * Real.exp (-c * ‖z‖)) ∧
      ∀ n : ℕ, ∃ C, ∀ z, ‖iteratedFDeriv ℝ n (fun w => 1 - ‖α w‖ ^ 2) z‖ ≤
        C * Real.exp (-c * ‖z‖) := by
  have hα := h.contDiff_section
  have hu : ContDiff ℝ ∞ fun w => 1 - ‖α w‖ ^ 2 := contDiff_const.sub (hα.norm_sq ℝ)
  refine ⟨√κ, Real.sqrt_pos.2 hκ, ?_, fun n => LaplacianDecay.exists_norm_le
    (hu.continuous_iteratedFDeriv (mod_cast le_top)) (h.isBigO_iteratedFDeriv hκ n).2⟩
  refine LaplacianDecay.exists_norm_le (contDiff_del h.contDiff_connection hα).1.continuous
    (IsBigO.trans (IsBigO.of_bound 2 ?_) (h.isBigO_iteratedFDeriv hκ 1).2)
  filter_upwards [(h.tendsto_norm hκ).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1)] with z hz
  rw [norm_iteratedFDeriv_one, fderiv_const_sub, norm_neg, h.norm_fderiv_norm_sq]
  linarith [mul_le_mul_of_nonneg_left hz (norm_nonneg (del q α z))]

end SeibergWitten.PlaneVortex

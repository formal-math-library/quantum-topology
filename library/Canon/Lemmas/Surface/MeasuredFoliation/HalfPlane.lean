/-
Functions on a half-plane with the level lines of the exponential function.
-/
import Canon.Lemmas.Surface.MeasuredFoliation.Heights
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Level lines of the exponential function

The half-plane `re ζ < R` is the universal covering of a punctured disc with the coordinate `exp ζ`.
A function on it with the level lines of `im (exp ζ)` has one value on all the lines
`im ζ ∈ ℤ π`, and this value is its limit at the puncture.

## Main results

* `Surface.exists_limit`: the limit.
-/

open Set Filter Complex
open scoped Topology Real

namespace Surface

theorem SameLevels.congr {X : Type*} [TopologicalSpace X] {u v u' v' : X → ℝ} {x : X}
    (h : SameLevels u v x) (hu : u =ᶠ[𝓝 x] u') (hv : v =ᶠ[𝓝 x] v') : SameLevels u' v' x := by
  filter_upwards [h, Eventually.prod_mk hu hu, Eventually.prod_mk hv hv] with p h1 h2 h3
  rw [← h2.1, ← h2.2, ← h3.1, ← h3.2, h1]

/-- On a convex set, a function with the level lines of a linear one near each point has them
altogether. -/
theorem SameLevels.eq_iff_of_convex {H : Set ℂ} (hH : Convex ℝ H) {f : ℂ → ℝ}
    (hf : ContinuousOn f H) (l : ℂ →L[ℝ] ℝ) (h : ∀ w ∈ H, SameLevels f l w) {w w' : ℂ}
    (hw : w ∈ H) (hw' : w' ∈ H) : f w = f w' ↔ l w = l w' := by
  let γ : unitInterval → ℂ := fun t => w + (t : ℝ) • (w' - w)
  have hγ : Continuous γ := by fun_prop
  have hγH : ∀ t, γ t ∈ H := fun t => hH.add_smul_sub_mem hw hw' t.2
  have hs : ∀ t, ∃ U ∈ 𝓝 t, ∀ s ∈ U, ∀ s' ∈ U, f (γ s) = f (γ s') ↔ l (γ s) = l (γ s') :=
    fun t => ((h _ (hγH t)).comp hγ.continuousAt).exists_mem_nhds
  have hl : ∀ t, l (γ t) = l w + t * (l w' - l w) := fun t => by
    show l (w + (t : ℝ) • (w' - w)) = _
    rw [map_add, map_smul, map_sub, smul_eq_mul]
  have h0 : γ 0 = w := by simp [γ]
  have h1 : γ 1 = w' := by simp [γ]
  by_cases e : l w = l w'
  · refine iff_of_true ?_ e
    have hloc : IsLocallyConstant fun t => f (γ t) := (IsLocallyConstant.iff_eventually_eq _).2
      fun t => by
        obtain ⟨U, hU, hUi⟩ := hs t
        filter_upwards [hU] with s hs'
        exact (hUi s hs' t (mem_of_mem_nhds hU)).2 (by rw [hl, hl, e, sub_self, mul_zero, mul_zero])
    simpa [h0, h1] using hloc.apply_eq_of_preconnectedSpace 0 1
  · refine iff_of_false (fun hff => zero_ne_one (α := unitInterval)
      (unitInterval.injective_of_injOn_nhds (hf.comp_continuous hγ hγH) (fun t => ?_)
        (by simpa [h0, h1] using hff))) e
    obtain ⟨U, hU, hUi⟩ := hs t
    refine ⟨U, hU, fun s hs' s' hs'' hss => Subtype.ext (mul_right_cancel₀
      (sub_ne_zero.2 (Ne.symm e)) (add_left_cancel (a := l w) ?_))⟩
    rw [← hl, ← hl]
    exact (hUi s hs' s' hs'').1 hss

variable {R : ℝ} {Y : ℂ → ℝ}

/-- The level lines in a strip of width less than `π`. -/
theorem eq_iff_of_abs_im_sub_lt (hY : ContinuousOn Y {ζ | ζ.re < R})
    (h : ∀ ζ : ℂ, ζ.re < R → SameLevels Y (fun ζ => (exp ζ).im) ζ) {ζ ζ' : ℂ} (hζ : ζ.re < R)
    (hζ' : ζ'.re < R) (hd : |ζ.im - ζ'.im| < π) :
    Y ζ = Y ζ' ↔ (exp ζ).im = (exp ζ').im := by
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  let μ : ℝ := (ζ.im + ζ'.im) / 2
  let H : Set ℂ := {w | 0 < w.re} ∩ Metric.ball 0 (Real.exp R)
  let g : ℂ → ℂ := fun w => log w + μ * I
  have hg0 : ∀ w ∈ H, w ∈ slitPlane := fun w hw => Or.inl hw.1
  have hgc : ∀ w ∈ H, ContinuousAt g w := fun w hw =>
    (continuousAt_clog (hg0 w hw)).add continuousAt_const
  have hgR : ∀ w ∈ H, (g w).re < R := fun w hw => by
    have : (g w).re = Real.log ‖w‖ := by simp [g, log_re]
    rw [this, Real.log_lt_iff_lt_exp (norm_pos_iff.2 (slitPlane_ne_zero (hg0 w hw)))]
    exact mem_ball_zero_iff.1 hw.2
  have hge : ∀ w ∈ H, exp (g w) = exp (μ * I) * w := fun w hw => by
    rw [exp_add, exp_log (slitPlane_ne_zero (hg0 w hw)), mul_comm]
  have hHo : IsOpen H := (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball
  have hHc : Convex ℝ H := (convex_halfSpace_re_gt 0).inter (convex_ball 0 _)
  let l : ℂ →L[ℝ] ℝ := imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (exp (μ * I)))
  have hP : IsOpen {ζ : ℂ | ζ.re < R} := isOpen_lt continuous_re continuous_const
  have key : ∀ ζ : ℂ, ζ.re < R → |ζ.im - μ| < π / 2 → exp (ζ - μ * I) ∈ H ∧
      g (exp (ζ - μ * I)) = ζ := fun ζ hζ hζμ => by
    obtain ⟨h1, h2⟩ := abs_lt.1 hζμ
    have him : (ζ - μ * I).im = ζ.im - μ := by simp
    have hre : (ζ - μ * I).re = ζ.re := by simp
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < (exp (ζ - μ * I)).re
      rw [exp_re, him]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩)
    · rw [mem_ball_zero_iff, norm_exp, hre]
      exact Real.exp_lt_exp.2 hζ
    · simp only [g]
      rw [log_exp (by rw [him]; linarith [Real.pi_pos]) (by rw [him]; linarith [Real.pi_pos]),
        sub_add_cancel]
  obtain ⟨hw, hgw⟩ := key ζ hζ (abs_lt.2 ⟨by simp only [μ]; linarith, by simp only [μ]; linarith⟩)
  obtain ⟨hw', hgw'⟩ := key ζ' hζ'
    (abs_lt.2 ⟨by simp only [μ]; linarith, by simp only [μ]; linarith⟩)
  have := SameLevels.eq_iff_of_convex hHc (f := Y ∘ g) (fun w hw => ((hY.continuousAt
    (hP.mem_nhds (hgR w hw))).comp (hgc w hw)).continuousWithinAt) l (fun w hw =>
      ((h _ (hgR w hw)).comp (hgc w hw)).congr .rfl (by
        filter_upwards [hHo.mem_nhds hw] with w' hw'
        show (exp (g w')).im = (exp (μ * I) * w').im
        rw [hge w' hw'])) hw hw'
  rw [Function.comp_apply, Function.comp_apply, hgw, hgw'] at this
  rw [this]
  show (exp (μ * I) * exp (ζ - μ * I)).im = (exp (μ * I) * exp (ζ' - μ * I)).im ↔ _
  rw [← exp_add, ← exp_add, add_sub_cancel, add_sub_cancel]

/-- **The limit at the puncture.** The function has one value on the lines `im ζ ∈ ℤ π`, and only
there, and tends to it at the end of the half-plane. -/
theorem exists_limit (hY : ContinuousOn Y {ζ | ζ.re < R})
    (h : ∀ ζ : ℂ, ζ.re < R → SameLevels Y (fun ζ => (exp ζ).im) ζ) :
    ∃ y₀, (∀ ζ : ℂ, ζ.re < R → (Y ζ = y₀ ↔ (exp ζ).im = 0)) ∧
      ∀ T : ℝ, ∀ ε > 0, ∃ M, ∀ ζ : ℂ, ζ.re < M → |ζ.im| ≤ T → |Y ζ - y₀| < ε := by
  have hP : IsOpen {ζ : ℂ | ζ.re < R} := isOpen_lt continuous_re continuous_const
  let p : ℝ → ℂ := fun t => (R - 1 : ℝ) + t * I
  have hpre : ∀ t, (p t).re = R - 1 := fun t => by simp [p]
  have hpR : ∀ t, (p t).re < R := fun t => by linarith [hpre t]
  have hpim : ∀ t, (p t).im = t := fun t => by simp [p]
  have hpc : Continuous p := by fun_prop
  have hYp : Continuous fun t => Y (p t) := continuous_iff_continuousAt.2 fun t =>
    (hY.continuousAt (hP.mem_nhds (hpR t))).comp hpc.continuousAt
  have hpe : ∀ t, (exp (p t)).im = Real.exp (R - 1) * Real.sin t := fun t => by
    rw [exp_im, hpre, hpim]
  -- neighbouring lines
  have hstep : ∀ j : ℤ, Y (p ((j + 1 : ℤ) * π)) = Y (p (j * π)) := fun j => by
    have h1 : Tendsto (fun t : ℝ => Y (p ((j + 1 : ℤ) * π - t))) (𝓝[>] 0)
        (𝓝 (Y (p ((j + 1 : ℤ) * π)))) :=
      ((hYp.comp (continuous_const.sub continuous_id)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => Y (p (j * π + t))) (𝓝[>] 0) (𝓝 (Y (p (j * π)))) :=
      ((hYp.comp (continuous_const.add continuous_id)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    refine (eq_iff_of_abs_im_sub_lt hY h (hpR _) (hpR _) ?_).2 ?_
    · rw [hpim, hpim, abs_lt]
      push_cast
      constructor <;> linarith [ht.1, ht.2]
    · rw [hpe, hpe, show ((j + 1 : ℤ) : ℝ) * π - t = π - t + j * π by push_cast; ring, add_comm,
        Real.sin_add_int_mul_pi, Real.sin_add_int_mul_pi, Real.sin_pi_sub]
  have hline : ∀ j : ℤ, Y (p (j * π)) = Y (p 0) := fun j => by
    have hper : Function.Periodic (fun j : ℤ => Y (p (j * π))) 1 := hstep
    simpa using hper.int_mul_eq j
  have hfloor : ∀ t : ℝ, ∃ j : ℤ, 0 ≤ t - j * π ∧ t - j * π < π := fun t => by
    refine ⟨⌊t / π⌋, ?_, ?_⟩
    · have := mul_le_mul_of_nonneg_right (Int.floor_le (t / π)) Real.pi_pos.le
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
      linarith
    · have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / π)) Real.pi_pos
      rw [div_mul_cancel₀ _ Real.pi_pos.ne'] at this
      linarith
  refine ⟨Y (p 0), fun ζ hζ => ?_, fun T ε hε => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := hfloor ζ.im
    rw [← hline j, eq_iff_of_abs_im_sub_lt hY h hζ (hpR _) (by
      rw [hpim, abs_lt]
      constructor <;> linarith [Real.pi_pos]), hpe, Real.sin_int_mul_pi, mul_zero]
  -- far out the level lines reach a fixed line near a zero of the sine
  have hK : IsCompact (Icc (-(T + π)) (T + π) ∩ {t | ε ≤ |Y (p t) - Y (p 0)|}) :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (hYp.sub continuous_const).abs)
  have h0 : ∀ᶠ s in 𝓝 (0 : ℝ), s ∉ Real.sin ''
      (Icc (-(T + π)) (T + π) ∩ {t | ε ≤ |Y (p t) - Y (p 0)|}) := by
    refine (hK.image Real.continuous_sin).isClosed.isOpen_compl.mem_nhds ?_
    rintro ⟨t, ⟨-, ht⟩, hts⟩
    obtain ⟨j, rfl⟩ := Real.sin_eq_zero_iff.1 hts
    refine (show ε ≤ |Y (p (j * π)) - Y (p 0)| from ht).not_gt ?_
    rwa [hline, sub_self, abs_zero]
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 h0
  refine ⟨min (R - 1) (R - 1 + Real.log δ), fun ζ hζ hζT => ?_⟩
  obtain ⟨j, hj1, hj2⟩ := hfloor ζ.im
  set c := Real.exp (ζ.re - (R - 1))
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c ≤ 1 := Real.exp_le_one_iff.2 (by linarith [(lt_min_iff.1 hζ).1])
  have hcδ : c < δ := by
    rw [← Real.exp_log hδ]
    exact Real.exp_lt_exp.2 (by linarith [(lt_min_iff.1 hζ).2])
  obtain ⟨t, ht, hts⟩ := intermediate_value_uIcc (a := j * π) (b := ζ.im) Real.continuousOn_sin
    (show c * Real.sin ζ.im ∈ _ by
      rw [Real.sin_int_mul_pi, mem_uIcc]
      rcases le_total 0 (Real.sin ζ.im) with hs | hs
      · exact Or.inl ⟨mul_nonneg hc0.le hs, mul_le_of_le_one_left hs hc1⟩
      · exact Or.inr ⟨le_mul_of_le_one_left hs hc1, mul_nonpos_of_nonneg_of_nonpos hc0.le hs⟩)
  rw [uIcc_of_le (by linarith)] at ht
  have htT := abs_le.1 hζT
  have hYt : Y ζ = Y (p t) := by
    refine (eq_iff_of_abs_im_sub_lt hY h (by linarith [(lt_min_iff.1 hζ).1]) (hpR _) ?_).2 ?_
    · rw [hpim, abs_lt]
      constructor <;> linarith [ht.1, ht.2, Real.pi_pos]
    · rw [hpe, hts, exp_im, ← mul_assoc, ← Real.exp_add, add_sub_cancel]
  rw [hYt]
  by_contra hε'
  refine hδs (y := Real.sin t) ?_ ⟨t, ⟨⟨by linarith [ht.1], by linarith [ht.2, Real.pi_pos]⟩,
    not_lt.1 hε'⟩, rfl⟩
  rw [hts, dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos hc0]
  exact (mul_le_of_le_one_right hc0.le (Real.abs_sin_le_one _)).trans_lt hcδ

end Surface

/-
A single arc across a strip is made vertical.
-/
import Canon.Lemmas.Sutured.VerticalArcs.PointPush
import Canon.Lemmas.Sutured.VerticalArcs.PolarLift
import Canon.Lemmas.Sutured.VerticalArcs.StripArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Straightening one arc

With the bottom edge shrunk to the origin and the top edge at infinity an arc across the strip is
an arc from the origin to infinity.  Pushing the origin along it pulls it into the real axis, and
blowing up the origin again gives a strip motion which makes the arc vertical.  No separation
theorem is used.

## Main results

* `Sutured.IsStripArc.exists_motion_straight_first`
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology

noncomputable section

namespace Sutured.IsStripArc

variable {u : ℝ → ℂ}

/-- An arc across the strip is carried to a vertical segment by a strip motion. -/
theorem exists_motion_straight_first (h : IsStripArc u) :
    ∃ G, IsStripMotion G ∧ IsStraightArc (G 1 ∘ u) := by
  have hπ := Real.pi_pos
  set b := (u 1).re with hb
  obtain ⟨G₁, hG₁, -, -, -, hev⟩ := h.exists_motion_end (.inr rfl) (a := b - 1) (b := b + 1)
    (by linarith [Real.two_le_pi]) ⟨by linarith, by linarith⟩
  have hv := h.map hG₁ 1
  set v := G₁ 1 ∘ u with hvdef
  obtain ⟨U, hU, hsub, hvs⟩ := hv.smooth
  set r : ℝ → ℝ := fun s => Real.tan (π / 4 * ((v s).im + 1)) with hr
  set a : ℝ → ℂ := fun s => polarPoint (toRadius (v s - b)) with hadef
  have ha : ∀ s, a s = (r s : ℂ) * exp (((v s).re - b : ℝ) * I) := fun s => by
    simp only [hadef, hr, polarPoint, re_toRadius, im_toRadius, sub_re, sub_im, ofReal_re,
      ofReal_im, sub_zero]
  have hnorm : ∀ s, ‖a s‖ = |r s| := fun s => by
    simp only [hadef, hr, norm_polarPoint, im_toRadius, sub_im, ofReal_im, sub_zero]
  -- the domain: heights in `(-3, 1)`
  set W := U ∩ v ⁻¹' (im ⁻¹' Ioo (-3 : ℝ) 1) with hW
  have hWo : IsOpen W :=
    hvs.continuousOn.isOpen_inter_preimage hU (isOpen_Ioo.preimage continuous_im)
  have him : ∀ s ∈ Ico (0 : ℝ) 1, (v s).im ∈ Ico (-1 : ℝ) 1 ∧ ((v s).im = -1 ↔ s = 0) :=
    fun s hs => by
      rcases eq_or_lt_of_le hs.1 with rfl | h0
      · exact ⟨by rw [hv.im_zero]; simp, by simp [hv.im_zero]⟩
      · have h1 := abs_lt.1 (hv.abs_im_lt s ⟨h0, hs.2⟩)
        exact ⟨⟨h1.1.le, h1.2⟩, iff_of_false (by linarith [h1.1]) h0.ne'⟩
  have hIW : Ico (0 : ℝ) 1 ⊆ W := fun s hs =>
    ⟨hsub (Ico_subset_Icc_self hs), by linarith [(him s hs).1.1], (him s hs).1.2⟩
  have harg : ∀ s ∈ Ico (0 : ℝ) 1, π / 4 * ((v s).im + 1) ∈ Ico 0 (π / 2) := fun s hs =>
    ⟨mul_nonneg (by linarith) (by linarith [(him s hs).1.1]), by nlinarith [(him s hs).1.2]⟩
  have hrpos : ∀ s ∈ Ico (0 : ℝ) 1, s ≠ 0 → 0 < r s := fun s hs hs0 => by
    have h1 : -1 < (v s).im := lt_of_le_of_ne (him s hs).1.1 fun e => hs0 ((him s hs).2.1 e.symm)
    exact Real.tan_pos_of_pos_of_lt_pi_div_two (mul_pos (by linarith) (by linarith)) (harg s hs).2
  have hr0 : r 0 = 0 := by simp [hr, hv.im_zero]
  have hrnn : ∀ s ∈ Ico (0 : ℝ) 1, 0 ≤ r s := fun s hs => by
    rcases eq_or_ne s 0 with rfl | hs0
    · rw [hr0]
    · exact (hrpos s hs hs0).le
  have hcos : ∀ s ∈ W, Real.cos (π / 4 * ((v s).im + 1)) ≠ 0 := fun s hs =>
    (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [hs.2.1], by nlinarith [hs.2.2]⟩).ne'
  have has : ContDiffOn ℝ ∞ a W := by
    refine ContDiffOn.congr (fun s hs => ?_) fun s _ => ha s
    have hvc := hvs.contDiffAt (hU.mem_nhds hs.1)
    have h1 : ContDiffAt ℝ ∞ r s := ContDiffAt.comp (g := Real.tan)
      (f := fun s => π / 4 * ((v s).im + 1)) s (Real.contDiffAt_tan.2 (hcos s hs))
      (contDiffAt_const.mul ((imCLM.contDiff.contDiffAt.comp s hvc).add contDiffAt_const))
    exact ((ofRealCLM.contDiff.contDiffAt.comp s h1).mul ((ofRealCLM.contDiff.contDiffAt.comp s
      ((reCLM.contDiff.contDiffAt.comp s hvc).sub contDiffAt_const)).mul
        contDiffAt_const).cexp).contDiffWithinAt
  have hd : ∀ s ∈ Ico (0 : ℝ) 1, deriv a s ≠ 0 := fun s hs => by
    have hI := Ico_subset_Icc_self hs
    set q := deriv v s with hq
    have hvd := hv.hasDerivAt hI
    have h1 : HasDerivAt r
        (1 / Real.cos (π / 4 * ((v s).im + 1)) ^ 2 * (π / 4 * q.im)) s :=
      HasDerivAt.comp (h₂ := Real.tan) s (Real.hasDerivAt_tan (hcos s (hIW hs)))
        (((imCLM.hasFDerivAt.comp_hasDerivAt s hvd).add_const 1).const_mul _)
    have h2 : HasDerivAt (fun s => (((v s).re - b : ℝ) : ℂ) * I) ((q.re : ℂ) * I) s :=
      ((reCLM.hasFDerivAt.comp_hasDerivAt s hvd).sub_const b).ofReal_comp.mul_const I
    rw [show a = fun s => (r s : ℂ) * exp (((v s).re - b : ℝ) * I) from funext ha,
      (h1.ofReal_comp.fun_mul h2.cexp).deriv]
    intro h0
    set c := 1 / Real.cos (π / 4 * ((v s).im + 1)) ^ 2 * (π / 4 * q.im) with hc
    have h3 : ((c : ℂ) + (r s : ℂ) * q.re * I) * exp (((v s).re - b : ℝ) * I) = 0 := by
      rw [← h0]
      ring
    have h4 := (mul_eq_zero.1 h3).resolve_right (exp_ne_zero _)
    have h5 : c = 0 := by simpa using congrArg Complex.re h4
    have h6 : r s * q.re = 0 := by simpa using congrArg Complex.im h4
    have hqi : q.im = 0 := by
      simpa [hc, hcos s (hIW hs), hπ.ne'] using h5
    rcases eq_or_ne s 0 with rfl | hs0
    · exact hv.transverse_zero hqi
    · exact hv.deriv_ne s hI (Complex.ext
        ((mul_eq_zero.1 h6).resolve_left (hrpos s hs hs0).ne') hqi)
  have hinj : InjOn a (Ico 0 1) := fun s hs t ht e => by
    have hrst : r s = r t := by
      have := congrArg norm e
      simpa [hnorm, abs_of_nonneg, hrnn s hs, hrnn t ht] using this
    rcases eq_or_ne s 0 with rfl | hs0
    · by_contra hne
      exact (hrpos t ht (Ne.symm hne)).ne (hr0 ▸ hrst)
    rw [ha, ha, ← hrst] at e
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1
      (mul_left_cancel₀ (ofReal_ne_zero.2 (hrpos s hs hs0).ne') e)
    have hre : (v s).re = (v t).re + k * (2 * π) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    have hi : (v s).im = (v t).im := by
      have h4 := (Real.tan_inj_of_lt_of_lt_pi_div_two
        (by linarith [(harg s hs).1]) (harg s hs).2 (by linarith [(harg t ht).1]) (harg t ht).2
        hrst)
      exact add_right_cancel (mul_left_cancel₀ (by positivity : π / 4 ≠ 0) h4)
    exact (hv.inj s (Ico_subset_Icc_self hs) t (Ico_subset_Icc_self ht) k
      (Complex.ext (by simpa using hre) (by simpa using hi))).1
  have hnear : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ (v s).re = b :=
    Filter.Eventually.and (Ioo_mem_nhdsLT one_pos) (hev.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s₁, hs₁, hs₁v⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hnear
  set s₂ := max ((s₁ + 1) / 2) (1 / 2)
  have hs₂ : s₂ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
    max_lt (by linarith [show s₁ < 1 from hs₁]) (by norm_num)⟩
  have hreal : ∀ s ∈ Ico s₂ 1, (a s).im = 0 := fun s hs => by
    have hmem : s ∈ Ioo s₁ 1 := ⟨by linarith [le_max_left ((s₁ + 1) / 2) (1 / 2), hs.1,
      show s₁ < 1 from hs₁], hs.2⟩
    simp [ha, (hs₁v hmem).2]
  have htop : Tendsto (fun s => ‖a s‖) (𝓝[<] 1) atTop := by
    have hlim : Tendsto (fun s => π / 4 * ((v s).im + 1)) (𝓝[<] 1) (𝓝[<] (π / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : ContinuousAt (fun s => π / 4 * ((v s).im + 1)) 1 :=
          continuousAt_const.mul (((continuous_im.continuousAt.comp
            (hv.contDiffAt (right_mem_Icc.2 zero_le_one)).continuousAt)).add continuousAt_const)
        refine hc.tendsto.mono_left nhdsWithin_le_nhds |>.trans ?_
        rw [hv.im_one, show π / 4 * ((1 : ℝ) + 1) = π / 2 by ring]
      · filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
        exact (harg s ⟨hs.1.le, hs.2⟩).2
    refine (tendsto_norm_atTop_iff_cobounded.2 ?_).congr' (Eventually.of_forall fun _ => rfl)
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine (tendsto_abs_atTop_atTop.comp (Real.tendsto_tan_pi_div_two.comp hlim)).congr fun s => ?_
    rw [hnorm]
    rfl
  obtain ⟨Θ, hΘ, hΘ0, hΘreal⟩ := exists_pointPush hWo hIW has (by simp [ha, hr0]) hd hinj hs₂
    hreal htop
  obtain ⟨G₂, hG₂, hG₂e⟩ := exists_stripMotion_polar hΘ hΘ0
  have hG := hG₂.translate b
  refine ⟨_, hG.comp hG₁, ?_⟩
  have hw := hv.map hG 1
  -- the sine of the angle vanishes on the arc
  set θ : ℝ → ℝ := fun s => (G₂ 1 (v s - b)).re with hθ
  have hsin : ∀ s ∈ Ioo (0 : ℝ) 1, Real.sin (θ s) = 0 := fun s hs => by
    have hm := him s (Ioo_subset_Ico_self hs)
    obtain ⟨hin, he⟩ := hG₂e 1 (v s - b) (by simpa using ⟨by linarith [hm.1.1], hm.1.2⟩)
    have h0 := hΘreal s (Ioo_subset_Ico_self hs)
    rw [show Θ 1 (a s) = _ from he.symm] at h0
    simp only [polarPoint, im_toRadius, re_toRadius, im_ofReal_mul, exp_ofReal_mul_I_im,
      mul_eq_zero] at h0
    refine h0.resolve_left fun htan => ?_
    have hlt := abs_lt.1 (hw.abs_im_lt s hs)
    simp only [comp_apply, add_im, ofReal_im, add_zero] at hlt
    exact (Real.tan_pos_of_pos_of_lt_pi_div_two (by nlinarith [hlt.1]) (by nlinarith [hlt.2])).ne'
      htan
  have hθc : ContinuousOn θ (Icc 0 1) :=
    continuous_re.comp_continuousOn ((hG₂.contDiff_stage 1).continuous.comp_continuousOn
      (hv.continuousOn.sub continuousOn_const))
  have hsin' : ∀ s ∈ Icc (0 : ℝ) 1, Real.sin (θ s) = 0 :=
    EqOn.of_subset_closure (g := fun _ => (0 : ℝ)) (fun s hs => hsin s hs)
      (Real.continuous_sin.comp_continuousOn hθc) continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo zero_ne_one])
  intro s hs
  show (G₂ 1 (v s - b) + b).re = (G₂ 1 (v 0 - b) + b).re
  simp only [add_re, ofReal_re, add_left_inj]
  show θ s = θ 0
  by_contra hne
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 (hsin' 0 (left_mem_Icc.2 zero_le_one))
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 (hsin' s hs)
  have hkm : k ≠ m := fun e => hne (by rw [← hm, ← hk, e])
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ θ '' Icc 0 1, Real.sin y ≠ 0 := by
    have hI := isPreconnected_Icc.image θ hθc |>.ordConnected
    rcases lt_or_gt_of_ne hkm with hlt | hlt
    · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast hlt
      refine ⟨k * π + π / 2, hI.out ⟨0, left_mem_Icc.2 zero_le_one, hk.symm⟩ ⟨s, hs, hm.symm⟩
        ⟨by linarith, by nlinarith⟩, ?_⟩
      simp [Real.sin_add, Real.cos_int_mul_pi, zpow_ne_zero]
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
      refine ⟨m * π + π / 2, hI.out ⟨s, hs, hm.symm⟩ ⟨0, left_mem_Icc.2 zero_le_one, hk.symm⟩
        ⟨by linarith, by nlinarith⟩, ?_⟩
      simp [Real.sin_add, Real.cos_int_mul_pi, zpow_ne_zero]
  obtain ⟨t, ht, rfl⟩ := hy
  exact hy' (hsin' t ht)

end Sutured.IsStripArc

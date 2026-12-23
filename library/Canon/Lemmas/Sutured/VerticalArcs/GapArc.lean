/-
An arc in a gap between straight arcs is made vertical.
-/
import Canon.Lemmas.Port.Manifold.PlaneCurves.LongLine
import Canon.Lemmas.Sutured.VerticalArcs.Reparam
import Canon.Lemmas.Sutured.VerticalArcs.StripArc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Straightening an arc in a gap

A window of angles times the open strip is a plane in which an arc that is vertical near both
edges is a line that is the axis far out.  Such lines are unknotted, so a strip motion supported in
the window carries the arc to a graph over the height, and a second one to a vertical segment.

## Main results

* `Sutured.IsStripArc.exists_motion_straight_gap`
-/

open Complex Set Filter Function
open scoped Real ContDiff Topology Manifold

noncomputable section

namespace Sutured

/-- A point in a window stays in it under a strip motion that rests outside the turns of the
window. -/
theorem IsStripMotion.re_mem_window {G : ℝ → ℂ → ℂ} (hG : IsStripMotion G) {α β : ℝ}
    (hb : β ≤ α + 2 * π)
    (hfix : ∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo α β) → G τ z = z) {z : ℂ}
    (hz : z.re ∈ Ioo α β) (τ : ℝ) : (G τ z).re ∈ Ioo α β := by
  have hp : (0 : ℝ) < 2 * π := Real.two_pi_pos
  have hkey : ∀ p : ℝ, p ≤ α ∧ β ≤ p + 2 * π ∨ β ≤ p ∧ p - 2 * π ≤ α →
      ∀ k : ℤ, p + k * (2 * π) ∉ Ioo α β := by
    intro p hp' k hk
    rcases le_or_gt k 0 with hk0 | hk0
    · rcases hp' with h' | h'
      · have : (k : ℝ) * (2 * π) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hk0) hp.le
        linarith [hk.1]
      · rcases hk0.lt_or_eq with hk1 | hk1
        · have : (k : ℝ) * (2 * π) ≤ -1 * (2 * π) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Int.le_sub_one_of_lt hk1) hp.le
          linarith [hk.1]
        · subst hk1
          simp at hk
          linarith [hk.2]
    · have : 1 * (2 * π) ≤ (k : ℝ) * (2 * π) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk0) hp.le
      rcases hp' with h' | h'
      · linarith [hk.2]
      · linarith [hk.2]
  have hne : ∀ p, (p = α ∨ p = β) → ∀ s, (G s z).re ≠ p := fun p hpe s hs => by
    have h1 : ∀ k : ℤ, (G s z).re + k * (2 * π) ∉ Ioo α β := by
      rw [hs]
      refine hkey p ?_
      rcases hpe with rfl | rfl
      · exact .inl ⟨le_rfl, hb⟩
      · exact .inr ⟨le_rfl, by linarith⟩
    have h2 := (hG.bijective s).1 (hfix s _ h1)
    rw [h2] at hs
    rcases hpe with rfl | rfl
    · linarith [hz.1]
    · linarith [hz.2]
  have hc : Continuous fun s => (G s z).re :=
    continuous_re.comp (hG.contDiff.continuous.comp (continuous_id.prodMk continuous_const))
  have h0 : (G 0 z).re = z.re := by rw [hG.zero]
  refine ⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
  · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨τ, hle⟩ ⟨0, h0.symm ▸ hz.1.le⟩
    exact hne α (.inl rfl) s hs
  · obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨0, h0.symm ▸ hz.2.le⟩ ⟨τ, hle⟩
    exact hne β (.inr rfl) s hs

namespace IsStripArc

variable {u : ℝ → ℂ}

/-- An arc inside a window that is vertical near both edges is carried to a graph over the height
by a strip motion that rests outside the turns of the window. -/
private theorem exists_motion_graph {v : ℝ → ℂ} (hv : IsStripArc v) {α β : ℝ}
    (hb : β ≤ α + 2 * π) (hα : ∀ s ∈ Icc (0 : ℝ) 1, (v s).re ∈ Ioo α β)
    (hev₀ : ∀ᶠ s in 𝓝 0, (v s).re = (v 0).re) (hev₁ : ∀ᶠ s in 𝓝 1, (v s).re = (v 1).re) :
    ∃ (G : ℝ → ℂ → ℂ) (g : ℝ → ℝ), IsStripMotion G ∧
      (∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo α β) → G τ z = z) ∧
      ContDiff ℝ ∞ g ∧ (∀ t, g t ∈ Ioo α β) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, (G 1 (v s)).re = g (G 1 (v s)).im := by
  have hπ := Real.pi_pos
  have hαβ : α < β := (hα 0 (by simp)).1.trans (hα 0 (by simp)).2
  set w := β - α with hwdef
  have hw : 0 < w := sub_pos.2 hαβ
  set mid := (α + β) / 2 with hmid
  set q : ℝ → ℝ := fun x => Real.tan (π / w * (x - mid)) with hq
  set qi : ℝ → ℝ := fun y => mid + w / π * Real.arctan y with hqi
  have hqarg : ∀ x ∈ Ioo α β, π / w * (x - mid) ∈ Ioo (-(π / 2)) (π / 2) := fun x hx => by
    have e : π / 2 = π / w * (w / 2) := by field_simp
    constructor
    · rw [e, ← mul_neg]
      exact mul_lt_mul_of_pos_left (by rw [hmid, hwdef]; linarith [hx.1]) (by positivity)
    · rw [e]
      exact mul_lt_mul_of_pos_left (by rw [hmid, hwdef]; linarith [hx.2]) (by positivity)
  have hqiq : ∀ x ∈ Ioo α β, qi (q x) = x := fun x hx => by
    simp only [hqi, hq]
    rw [Real.arctan_tan (hqarg x hx).1 (hqarg x hx).2]
    field_simp
    ring
  have hqimem : ∀ y, qi y ∈ Ioo α β := fun y => by
    have h1 : -(w / 2) < w / π * Real.arctan y := by
      rw [show -(w / 2) = w / π * -(π / 2) by field_simp]
      exact mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan y) (by positivity)
    have h2 : w / π * Real.arctan y < w / 2 := by
      rw [show w / 2 = w / π * (π / 2) by field_simp]
      exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two y) (by positivity)
    constructor <;> simp only [hqi, hmid, hwdef] at * <;> linarith
  have hqqi : ∀ y, q (qi y) = y := fun y => by
    simp only [hq, hqi]
    rw [show π / w * (mid + w / π * Real.arctan y - mid) = Real.arctan y by field_simp; ring,
      Real.tan_arctan]
  -- heights read on the whole line
  set T : ℝ → ℝ := fun X => 2 / π * Real.arctan X with hT
  set Ti : ℝ → ℝ := fun t => Real.tan (π / 2 * t) with hTi
  have hTarg : ∀ t ∈ Ioo (-1 : ℝ) 1, π / 2 * t ∈ Ioo (-(π / 2)) (π / 2) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hTTi : ∀ t ∈ Ioo (-1 : ℝ) 1, T (Ti t) = t := fun t ht => by
    simp only [hT, hTi]
    rw [Real.arctan_tan (hTarg t ht).1 (hTarg t ht).2]
    field_simp
  have hTiT : ∀ X, Ti (T X) = X := fun X => by
    simp only [hT, hTi]
    rw [show π / 2 * (2 / π * Real.arctan X) = Real.arctan X by field_simp, Real.tan_arctan]
  have hTmem : ∀ X, T X ∈ Ioo (-1 : ℝ) 1 := fun X => by
    refine ⟨?_, ?_⟩
    · rw [hT, show (-1 : ℝ) = 2 / π * -(π / 2) by field_simp]
      exact mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan X) (by positivity)
    · rw [hT, show (1 : ℝ) = 2 / π * (π / 2) by field_simp]
      exact mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two X) (by positivity)
  -- the centre line
  set a := (v 0).re with ha
  set b := (v 1).re with hb'
  set m : ℝ → ℝ := fun t => q a + (q b - q a) * Real.smoothTransition (t + 1 / 2) with hm
  have hms : ContDiff ℝ ∞ m := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)))
  have hm0 : ∀ t ≤ -(1 / 2 : ℝ), m t = q a := fun t ht => by
    simp only [hm]
    rw [Real.smoothTransition.zero_of_nonpos (show t + 1 / 2 ≤ 0 by linarith), mul_zero, add_zero]
  have hm1 : ∀ t ≥ (1 / 2 : ℝ), m t = q b := fun t ht => by
    simp only [hm]
    rw [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ t + 1 / 2 by linarith), mul_one,
      add_sub_cancel]
  -- the plane of the window
  set R : Set ℂ := Ioo α β ×ℂ Ioo (-1) 1 with hR
  set e : ℂ → ℂ := fun z => Ti z.im + (q z.re - m z.im : ℝ) * I with he
  set ei : ℂ → ℂ := fun W => qi (W.im + m (T W.re)) + T W.re * I with hei
  have heire : ∀ W, (ei W).re = qi (W.im + m (T W.re)) := fun W => by simp [hei]
  have heiim : ∀ W, (ei W).im = T W.re := fun W => by simp [hei]
  have here : ∀ z, (e z).re = Ti z.im := fun z => by
    simp only [he, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero]
  have heim : ∀ z, (e z).im = q z.re - m z.im := fun z => by
    simp only [he, add_im, ofReal_im, mul_im, I_re, I_im, ofReal_re, mul_zero, mul_one, zero_add,
      add_zero]
  have heimem : ∀ W, ei W ∈ R := fun W =>
    mem_reProdIm.2 ⟨by rw [heire]; exact hqimem _, by rw [heiim]; exact hTmem _⟩
  have he_ei : ∀ W, e (ei W) = W := fun W => by
    refine Complex.ext ?_ ?_
    · rw [here, heiim, hTiT]
    · rw [heim, heire, heiim, hqqi, add_sub_cancel_right]
  have hei_e : ∀ z ∈ R, ei (e z) = z := fun z hz => by
    refine Complex.ext ?_ ?_
    · rw [heire, here, heim, hTTi _ hz.2, sub_add_cancel, hqiq _ hz.1]
    · rw [heiim, here, hTTi _ hz.2]
  have hTs : ContDiff ℝ ∞ T := contDiff_const.mul Real.contDiff_arctan
  have heis : ContDiff ℝ ∞ ei := (ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul
    (Real.contDiff_arctan.comp (imCLM.contDiff.add (hms.comp (hTs.comp reCLM.contDiff))))))).add
    ((ofRealCLM.contDiff.comp (hTs.comp reCLM.contDiff)).mul contDiff_const)
  have hes : ContDiffOn ℝ ∞ e R := fun z hz => by
    have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => Ti z.im) z :=
      ContDiffAt.comp (g := Real.tan) (f := fun z : ℂ => π / 2 * z.im) z
        (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (hTarg _ hz.2)).ne')
        (contDiffAt_const.mul imCLM.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => q z.re) z :=
      ContDiffAt.comp (g := Real.tan) (f := fun z : ℂ => π / w * (z.re - mid)) z
        (Real.contDiffAt_tan.2 (Real.cos_pos_of_mem_Ioo (hqarg _ hz.1)).ne')
        (contDiffAt_const.mul (reCLM.contDiff.contDiffAt.sub contDiffAt_const))
    exact ((ofRealCLM.contDiff.contDiffAt.comp z h1).add ((ofRealCLM.contDiff.contDiffAt.comp z
      (h2.sub (hms.comp imCLM.contDiff).contDiffAt)).mul contDiffAt_const)).contDiffWithinAt
  -- the parameter in which the line is the axis far out
  obtain ⟨U, hU, hsub, hvs⟩ := hv.smooth
  have h0U : (0 : ℝ) ∈ U := hsub (by simp)
  have h1U : (1 : ℝ) ∈ U := hsub (by simp)
  have hder : ∀ p ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => ((v s).im + 1) / 2)
      ((deriv v p).im / 2) p := fun p hp =>
    ((imCLM.hasFDerivAt.comp_hasDerivAt p (hv.hasDerivAt hp)).add_const 1).div_const 2
  have hpos0 : 0 < (deriv v 0).im / 2 := by
    refine lt_of_le_of_ne ?_ (by simpa using (div_ne_zero hv.transverse_zero two_ne_zero).symm)
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hder 0 (by simp))).mono_left
      (nhdsGT_le_nhdsNE 0)) ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
    have := (abs_lt.1 (hv.abs_im_lt s hs)).1
    simp only [slope_def_field, hv.im_zero, sub_zero, neg_add_cancel, zero_div]
    exact div_nonneg (by linarith) hs.1.le
  have hpos1 : 0 < (deriv v 1).im / 2 := by
    refine lt_of_le_of_ne ?_ (by simpa using (div_ne_zero hv.transverse_one two_ne_zero).symm)
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 (hder 1 (by simp))).mono_left
      (nhdsLT_le_nhdsNE 1)) ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    have := (abs_lt.1 (hv.abs_im_lt s hs)).2
    simp only [slope_def_field, hv.im_one]
    exact div_nonneg_of_nonpos (by linarith) (by linarith [hs.2])
  obtain ⟨H, φ, hHs, hφs, hHmono, hφd, hφl, hφr, hH0, hH1, hHev0, hHev1⟩ :=
    exists_increasing_of_germs (h := fun s => ((v s).im + 1) / 2) hU h0U h1U
      (((imCLM.contDiff.comp_contDiffOn hvs).add contDiffOn_const).div_const 2)
      (by simp [hv.im_zero]) (by simp [hv.im_one])
      (by rw [(hder 0 (by simp)).deriv]; exact hpos0)
      (by rw [(hder 1 (by simp)).deriv]; exact hpos1)
  set par : ℝ → ℝ := fun X => φ ((T X + 1) / 2) with hpar
  have hparmem : ∀ X, par X ∈ Ioo (0 : ℝ) 1 := fun X => by
    have h := hTmem X
    refine ⟨hHmono.lt_iff_lt.1 ?_, hHmono.lt_iff_lt.1 ?_⟩ <;>
      simp only [hpar, hφr _, hH0, hH1] <;> linarith [h.1, h.2]
  have hvR : ∀ s ∈ Ioo (0 : ℝ) 1, v s ∈ R := fun s hs =>
    ⟨hα s (Ioo_subset_Icc_self hs), abs_lt.1 (hv.abs_im_lt s hs)⟩
  have hparsmooth : ContDiff ℝ ∞ par := hφs.comp ((hTs.add contDiff_const).div_const 2)
  set g : ℝ → ℂ := fun X => e (v (par X)) with hg
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun X =>
    (hes.contDiffAt ((isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds (hvR _ (hparmem X)))).comp X
      ((hv.contDiffAt (Ioo_subset_Icc_self (hparmem X))).comp X hparsmooth.contDiffAt)
  have hback : ∀ X, ei (g X) = v (par X) := fun X => hei_e _ (hvR _ (hparmem X))
  have hginj : Injective g := fun X Y h => by
    have h1 := congrArg ei h
    rw [hback, hback] at h1
    have h2 := (hv.inj _ (Ioo_subset_Icc_self (hparmem X)) _ (Ioo_subset_Icc_self (hparmem Y)) 0
      (by simpa using h1)).1
    have h3 := congrArg H h2
    simp only [hpar, hφr _] at h3
    have h4 := congrArg Ti (show T X = T Y by linarith)
    rwa [hTiT, hTiT] at h4
  have hgd : ∀ X, deriv g X ≠ 0 := fun X h0 => by
    have hTd : HasDerivAt T (2 / π * (1 / (1 + X ^ 2))) X := (Real.hasDerivAt_arctan X).const_mul _
    have hd : HasDerivAt (fun X => v (par X))
        ((deriv φ ((T X + 1) / 2) * (2 / π * (1 / (1 + X ^ 2)) / 2)) • deriv v (par X)) X :=
      (hv.hasDerivAt (Ioo_subset_Icc_self (hparmem X))).scomp X
        (((hφs.differentiable (by simp) _).hasDerivAt).comp X ((hTd.add_const 1).div_const 2))
    have hgdX := ((hgs.differentiable (by simp) X).hasDerivAt)
    rw [h0] at hgdX
    have hd' : HasDerivAt (fun X => v (par X)) (fderiv ℝ ei (g X) 0) X := by
      simp only [← hback]
      exact ((heis.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt X hgdX
    rw [map_zero] at hd'
    rcases smul_eq_zero.1 (hd.unique hd') with h | h
    · have h1 : 0 < deriv φ ((T X + 1) / 2) * (2 / π * (1 / (1 + X ^ 2)) / 2) :=
        mul_pos (hφd _) (by positivity)
      exact h1.ne' h
    · exact hv.deriv_ne _ (Ioo_subset_Icc_self (hparmem X)) h
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ X, R₀ ≤ |X| → g X = X := by
    have hgood : ∀ p, (p = 0 ∨ p = 1) → ∀ᶠ s in 𝓝 p, H s = ((v s).im + 1) / 2 ∧
        (v s).re = (v p).re ∧ |(v s).im - (v p).im| < 1 / 2 := by
      intro p hp
      have hc : ContinuousAt (fun s => (v s).im) p := continuous_im.continuousAt.comp
        (hv.contDiffAt (by rcases hp with rfl | rfl <;> simp)).continuousAt
      have h3 := hc.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))
      rcases hp with rfl | rfl
      · filter_upwards [hHev0, hev₀, h3] with s h1 h2 h3
        exact ⟨h1, h2, by simpa [Real.dist_eq] using h3⟩
      · filter_upwards [hHev1, hev₁, h3] with s h1 h2 h3
        exact ⟨h1, h2, by simpa [Real.dist_eq] using h3⟩
    have hval : ∀ p, (p = 0 ∨ p = 1) → ∀ X, (H (par X) = ((v (par X)).im + 1) / 2 ∧
        (v (par X)).re = (v p).re ∧ |(v (par X)).im - (v p).im| < 1 / 2) → g X = X := by
      intro p hp X ⟨h1, h2, h3⟩
      simp only [hpar, hφr _] at h1
      have him : (v (par X)).im = T X := by linarith [show par X = φ ((T X + 1) / 2) from rfl]
      refine Complex.ext ?_ ?_
      · simp only [hg, here, him, hTiT, ofReal_re]
      · simp only [hg, heim, h2, ofReal_im]
        have h3' := abs_lt.1 h3
        rcases hp with rfl | rfl
        · rw [hm0 _ (by rw [hv.im_zero] at h3'; linarith [h3'.2]), ha, sub_self]
        · rw [hm1 _ (by rw [hv.im_one] at h3'; linarith [h3'.1]), hb', sub_self]
    have hlim : ∀ (l : Filter ℝ) (p : ℝ), Tendsto Real.arctan l (𝓝 (π * p - π / 2)) →
        Tendsto par l (𝓝 (φ p)) := fun l p hl => by
      refine (hφs.continuous.tendsto _).comp ?_
      have := ((hl.const_mul (2 / π)).add_const 1).div_const 2
      rwa [show (2 / π * (π * p - π / 2) + 1) / 2 = p by field_simp; ring] at this
    have hφ0 : φ 0 = 0 := by rw [← hH0, hφl 0, hH0]
    have hφ1 : φ 1 = 1 := by rw [← hH1, hφl 1, hH1]
    have hb0 := hlim atBot 0 (by
      simpa using Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds)
    have ht1 := hlim atTop 1 (by
      rw [show π * 1 - π / 2 = π / 2 by ring]
      exact Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
    rw [hφ0] at hb0
    rw [hφ1] at ht1
    have hbot := hb0.eventually (hgood 0 (.inl rfl))
    have htop := ht1.eventually (hgood 1 (.inr rfl))
    obtain ⟨A, hA⟩ := eventually_atBot.1 hbot
    obtain ⟨B, hB⟩ := eventually_atTop.1 htop
    refine ⟨max (-A) B, fun X hX => ?_⟩
    rcases le_abs.1 hX with h | h
    · exact hval 1 (.inr rfl) X (hB X ((le_max_right _ _).trans h))
    · exact hval 0 (.inl rfl) X (hA X (by linarith [le_max_left (-A) B]))
  -- unknot and carry back
  obtain ⟨M, ⟨K, hK, hKfix⟩, hM⟩ := Port.PlaneCurves.exists_motion_line hgs hginj hgd hR₀
  obtain ⟨M', hM'fix, hM'e⟩ := Port.PlaneCurves.exists_motion_conj isOpen_univ
    (isOpen_Ioo.reProdIm isOpen_Ioo) (e := ei) (e' := e) heis.contDiffOn hes
    (fun W _ => heimem W) (mapsTo_univ _ _) (fun W _ => he_ei W) hei_e M hK (subset_univ _) hKfix
  have hM's : ContDiff ℝ ∞ (uncurry M'.toFun) ∧ ContDiff ℝ ∞ (uncurry M'.invFun) := by
    have h1 := M'.contMDiff_toFun
    have h2 := M'.contMDiff_invFun
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1 h2
    exact ⟨h1.contDiff, h2.contDiff⟩
  have hfam : Manifold.IsSupportedFamily {z : ℂ | α < z.re ∧ z.re < β} M'.toFun :=
    ⟨hM's.1, M'.zero, ⟨M'.invFun, hM's.2, fun τ z => ⟨M'.left_inv τ z, M'.right_inv τ z⟩⟩,
      ei '' K, hK.image heis.continuous, image_subset_iff.2 fun W _ => (heimem W).1, hM'fix⟩
  have hout : ∀ τ z, z ∉ R → M'.toFun τ z = z := fun τ z hz =>
    hM'fix τ z fun ⟨W, _, hW⟩ => hz (hW ▸ heimem W)
  obtain ⟨P, hP, hPe, hP0⟩ := IsStripMotion.of_supportedFamily hαβ hb hfam fun e₀ he₀ τ z => by
    have hedge : ∀ y : ℂ, y.im = e₀ → M'.toFun τ y = y := fun y hy => hout τ y fun h => by
      rcases he₀ with rfl | rfl
      · exact lt_irrefl _ (hy ▸ h.2.1)
      · exact lt_irrefl _ (hy ▸ h.2.2)
    refine ⟨fun h => ?_, fun h => by rw [hedge z h]; exact h⟩
    have hzz : M'.toFun τ z = z := (hfam.bijective τ).1 (hedge _ h)
    rwa [hzz] at h
  obtain ⟨G, hG, hPG⟩ := hP.exists_symm
  refine ⟨G, fun t => qi (m t), hG, fun τ z hz => ?_, ?_, fun t => hqimem _, fun s hs => ?_⟩
  · conv_lhs => rw [← hP0 τ z hz]
    exact (hPG τ z).1
  · exact contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp hms))
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hfix : G 1 (v 0) = v 0 := by
      have h := hPe 1 (v 0) (Ioo_subset_Icc_self (hα 0 hs))
      rw [hout 1 _ fun h => h.2.1.ne' hv.im_zero] at h
      conv_lhs => rw [← h]
      exact (hPG 1 _).1
    simp only [hfix, hv.im_zero, hm0 (-1) (by norm_num), ha, hqiq _ (hα 0 hs)]
  rcases eq_or_lt_of_le hs.2 with rfl | hs1
  · have hfix : G 1 (v 1) = v 1 := by
      have h := hPe 1 (v 1) (Ioo_subset_Icc_self (hα 1 hs))
      rw [hout 1 _ fun h => h.2.2.ne hv.im_one] at h
      conv_lhs => rw [← h]
      exact (hPG 1 _).1
    simp only [hfix, hv.im_one, hm1 1 (by norm_num), hb', hqiq _ (hα 1 hs)]
  set X := Ti (2 * H s - 1) with hX
  have hHs' : 2 * H s - 1 ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := hHmono hs0
    have h2 := hHmono hs1
    rw [hH0] at h1
    rw [hH1] at h2
    exact ⟨by linarith, by linarith⟩
  have hpX : par X = s := by
    simp only [hpar, hX, hTTi _ hHs']
    rw [show (2 * H s - 1 + 1) / 2 = H s by ring, hφl]
  have hG1 : G 1 (v s) = ei X := by
    have h := hPe 1 (ei X) (Ioo_subset_Icc_self (heimem X).1)
    rw [hM'e 1 X (mem_univ _), hM X, hback, hpX] at h
    rw [← h]
    exact (hPG 1 _).1
  simp only [hG1, heire, heiim, ofReal_re, ofReal_im, zero_add]

/-- An arc inside a window is made vertical by a strip motion that rests outside the turns of the
window. -/
theorem exists_motion_straight_gap (h : IsStripArc u) {α β : ℝ} (hb : β ≤ α + 2 * π)
    (hα : ∀ s ∈ Icc (0 : ℝ) 1, (u s).re ∈ Ioo α β) :
    ∃ G, IsStripMotion G ∧ (∀ τ z, (∀ k : ℤ, z.re + k * (2 * π) ∉ Ioo α β) → G τ z = z) ∧
      IsStraightArc (G 1 ∘ u) := by
  obtain ⟨A, hA, -, hAfix, hAfar, hAev⟩ := h.exists_motion_end (.inl rfl) hb (hα 0 (by simp))
  have hu₁ := h.map hA 1
  have hα₁ : ∀ s ∈ Icc (0 : ℝ) 1, ((A 1 ∘ u) s).re ∈ Ioo α β := fun s hs =>
    hA.re_mem_window hb hAfix (hα s hs) 1
  obtain ⟨B, hB, hBim, hBfix, hBfar, hBev⟩ :=
    hu₁.exists_motion_end (.inr rfl) hb (hα₁ 1 (by simp))
  have hv := hu₁.map hB 1
  have hα₂ : ∀ s ∈ Icc (0 : ℝ) 1, ((B 1 ∘ A 1 ∘ u) s).re ∈ Ioo α β := fun s hs =>
    hB.re_mem_window hb hBfix (hα₁ s hs) 1
  have hev₀ : ∀ᶠ s in 𝓝 0, ((B 1 ∘ A 1 ∘ u) s).re = ((B 1 ∘ A 1 ∘ u) 0).re := by
    have hnear : ∀ᶠ s in 𝓝 0, B 1 (A 1 (u s)) = A 1 (u s) := by
      have hc : ContinuousAt (fun s => (A 1 (u s)).im) 0 :=
        continuous_im.continuousAt.comp (hu₁.contDiffAt (by simp)).continuousAt
      have hlow : ∀ᶠ s in 𝓝 0, (A 1 (u s)).im < 0 := hc.eventually (gt_mem_nhds (by
        show (A 1 (u 0)).im < 0
        rw [show (A 1 (u 0)).im = -1 from hu₁.im_zero]; norm_num))
      filter_upwards [hlow] with s hs
      refine hBfar 1 _ ?_
      rw [hu₁.im_one, abs_of_neg (by linarith)]
      linarith
    filter_upwards [hnear, hAev] with s h1 h2
    show (B 1 (A 1 (u s))).re = (B 1 (A 1 (u 0))).re
    rw [h1, hnear.self_of_nhds, h2, ← hAev.self_of_nhds]
  have hev₁ : ∀ᶠ s in 𝓝 1, ((B 1 ∘ A 1 ∘ u) s).re = ((B 1 ∘ A 1 ∘ u) 1).re := by
    filter_upwards [hBev] with s hs
    exact hs.trans hBev.self_of_nhds.symm
  obtain ⟨C, g, hC, hCfix, hg, hgmem, hCg⟩ := exists_motion_graph hv hb hα₂ hev₀ hev₁
  obtain ⟨D, hD, -, hDfix, -, hDg⟩ := exists_stripMotion_graph (g := g) isOpen_univ
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) (subset_univ _) hg.contDiffOn hb (hgmem 0)
    fun t _ => hgmem t
  refine ⟨_, hD.comp (hC.comp (hB.comp hA)), fun τ z hz => by
    simp only [hAfix τ z hz, hBfix τ z hz, hCfix τ z hz, hDfix τ z hz], fun s hs => ?_⟩
  have hflat : ∀ s ∈ Icc (0 : ℝ) 1, (D 1 (C 1 (B 1 (A 1 (u s))))).re = g 0 := fun s hs => by
    have him : (C 1 (B 1 (A 1 (u s)))).im ∈ Icc (-1 : ℝ) 1 :=
      abs_le.1 ((hv.map hC 1).abs_im_le hs)
    have e : C 1 (B 1 (A 1 (u s))) =
        (g (C 1 (B 1 (A 1 (u s)))).im : ℂ) + (C 1 (B 1 (A 1 (u s)))).im * I :=
      Complex.ext (by simpa using hCg s hs) (by simp)
    rw [e, hDg _ him]
    simp
  exact (hflat s hs).trans (hflat 0 (by simp)).symm

end IsStripArc

end Sutured

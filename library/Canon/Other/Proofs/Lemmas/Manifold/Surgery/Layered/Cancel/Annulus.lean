import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Profile

/-!
# The annulus between a parallel and a turning push-off

In coordinates round a core the push-off along a framing that turns once is `(t, turnFactor t)`,
and a parallel copy of the core stays at the position `1 + 2i`. The straight segments between
them sweep an annulus, which the core crosses exactly once.

## Main definitions

* `LayerCancel.annulus`: the annulus, by the time and the share of the way to the push-off.

## Main results

* `LayerCancel.exists_puncture`: the crossing with the core;
* `LayerCancel.eq_of_annulus_eq_zero`: there is only one.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.LayerCancel

open LayerCrossing (turnFactor phase)

/-- The position of the parallel copy across the core. -/
def far : ℂ := ⟨1, 2⟩

/-- The point at a time on the segment from the parallel copy to the push-off. -/
def annulus (p : ℝ × ℝ) : ℝ × ℂ := (p.1, (1 - p.2) • far + p.2 • turnFactor p.1)

theorem contDiff_annulus : ContDiff ℝ ∞ annulus :=
  contDiff_fst.prodMk (((contDiff_const.sub contDiff_snd).smul contDiff_const).add
    (contDiff_snd.smul (LayerCrossing.contDiff_turnFactor.comp contDiff_fst)))

@[simp] theorem annulus_fst (p : ℝ × ℝ) : (annulus p).1 = p.1 := rfl

theorem annulus_zero (t : ℝ) : annulus (t, 0) = (t, far) := by simp [annulus]

theorem annulus_one (t : ℝ) : annulus (t, 1) = (t, turnFactor t) := by simp [annulus]

/-- The turning factor has velocity a multiple of `i` times itself. -/
theorem hasDerivAt_turnFactor (t : ℝ) : HasDerivAt turnFactor
    ((2 * Real.pi * deriv phase t) • (I * turnFactor t)) t := by
  have h := ((((LayerCrossing.contDiff_phase.differentiable (by simp) t).hasDerivAt).const_mul
    (2 * Real.pi)).ofReal_comp.mul_const I).cexp
  refine h.congr_deriv ?_
  rw [real_smul, turnFactor]
  ring

/-- The velocity of a path on the annulus. -/
theorem hasDerivAt_annulus {K : ℝ → ℝ × ℝ} {a b τ : ℝ} (h : HasDerivAt K (a, b) τ) :
    HasDerivAt (fun x => annulus (K x))
      (a, b • (turnFactor (K τ).1 - far) +
        ((K τ).2 * a * (2 * Real.pi * deriv phase (K τ).1)) • (I * turnFactor (K τ).1)) τ := by
  have h1 : HasDerivAt (fun x => (K x).1) a τ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h
  have h2 : HasDerivAt (fun x => (K x).2) b τ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ h
  have hg := (hasDerivAt_turnFactor (K τ).1).scomp τ h1
  refine (h1.prodMk (((h2.const_sub 1).smul_const far).add (h2.smul hg))).congr_deriv
    (Prod.ext rfl ?_)
  simp only [comp_apply, real_smul]
  push_cast
  ring

/-- The push-off is below the parallel copy. -/
theorem turnFactor_sub_far_im_neg (t : ℝ) : (turnFactor t - far).im < 0 := by
  have h := abs_im_le_norm (turnFactor t)
  rw [LayerCrossing.norm_turnFactor, abs_le] at h
  simp only [far, sub_im]
  linarith [h.2]

theorem turnFactor_ne_far (t : ℝ) : turnFactor t ≠ far := fun h => by
  have := turnFactor_sub_far_im_neg t
  simp [h] at this

/-- The time and the share determine a point of the annulus, and are determined by it. -/
theorem injective_annulus : Injective annulus := fun p q h => by
  obtain ⟨a, l⟩ := p
  obtain ⟨a', l'⟩ := q
  obtain rfl : a = a' := congrArg Prod.fst h
  have h2 : (l - l') • (turnFactor a - far) = 0 := by
    have e := congrArg Prod.snd h
    simp only [annulus, real_smul] at e ⊢
    push_cast at e ⊢
    linear_combination e
  rw [smul_eq_zero, sub_eq_zero, sub_eq_zero] at h2
  exact Prod.ext rfl (h2.resolve_right (turnFactor_ne_far a))

/-- Near the core: the annulus stays within distance three. -/
theorem norm_annulus_le {p : ℝ × ℝ} (h : p.2 ∈ Icc (0 : ℝ) 1) : ‖(annulus p).2‖ ≤ 3 := by
  have hf : ‖far‖ ≤ 3 := (norm_le_abs_re_add_abs_im far).trans (by norm_num [far])
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, LayerCrossing.norm_turnFactor, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 h.2), abs_of_nonneg h.1]
  nlinarith [mul_le_mul_of_nonneg_left hf (sub_nonneg.2 h.2), h.1, h.2]

/-- At a crossing with the core the push-off points away from the parallel copy. -/
theorem turnFactor_of_annulus_eq_zero {p : ℝ × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (h : (annulus p).2 = 0) :
    ∃ s : ℝ, turnFactor p.1 = s • far ∧ s < 0 ∧ 5 * s ^ 2 = 1 ∧ p.2 * (1 - s) = 1 := by
  obtain ⟨t, l⟩ := p
  change l ∈ Icc (0 : ℝ) 1 at hp
  change (1 - l) • far + l • turnFactor t = 0 at h
  have hl : l ≠ 0 := by
    rintro rfl
    norm_num [far, Complex.ext_iff] at h
  have hl1 : l ≠ 1 := by
    rintro rfl
    simp [LayerCrossing.turnFactor_ne_zero] at h
  obtain ⟨s, hs, hsl⟩ : ∃ s : ℝ, s = -(1 - l) / l ∧ turnFactor t = s • far := by
    refine ⟨_, rfl, ?_⟩
    have e := eq_neg_of_add_eq_zero_right h
    rw [← inv_smul_smul₀ hl (turnFactor t), e, ← neg_smul, smul_smul]
    congr 1
    field_simp
  refine ⟨s, hsl, ?_, ?_, ?_⟩
  · rw [hs]
    exact div_neg_of_neg_of_pos (by linarith [lt_of_le_of_ne hp.2 hl1])
      (lt_of_le_of_ne hp.1 hl.symm)
  · have e := congrArg normSq hsl
    rw [normSq_eq_norm_sq, LayerCrossing.norm_turnFactor, real_smul, normSq_mul,
      normSq_ofReal] at e
    simp [far, normSq_apply] at e
    linarith
  · rw [hs]
    field_simp
    ring

/-- The phase in the period from zero to one. -/
theorem phase_eq_smoothTransition {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    phase t = Real.smoothTransition (2 * (t - 1 / 4)) := by
  simpa using LayerCrossing.phase_eq 0 (x := t)
    ⟨by norm_num; linarith [h.1], by norm_num; linarith [h.2]⟩

/-- In the window the push-off rests. -/
theorem turnFactor_eq_one_of_notMem {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1)
    (hn : t ∉ Ioo (1 / 4 : ℝ) (3 / 4)) : turnFactor t = 1 ∧ deriv phase t = 0 := by
  have hph : phase t = 0 ∨ phase t = 1 := by
    rw [phase_eq_smoothTransition h]
    rcases not_and_or.1 hn with hn | hn <;> rw [not_lt] at hn
    · exact .inl (Real.smoothTransition.zero_of_nonpos (by linarith))
    · exact .inr (Real.smoothTransition.one_of_one_le (by linarith))
  refine ⟨?_, ?_⟩
  · rcases hph with e | e <;> simp [turnFactor, e]
  · have hev : phase =ᶠ[nhds t] fun x => Real.smoothTransition (2 * (x - 1 / 4)) := by
      filter_upwards [Ioo_mem_nhds (show -(1 / 4 : ℝ) < t by linarith [h.1])
        (show t < 5 / 4 by linarith [h.2])] with x hx
      simpa using LayerCrossing.phase_eq 0 (x := x)
        ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
    rw [hev.deriv_eq]
    have h0 : deriv Real.smoothTransition (2 * (t - 1 / 4)) = 0 := by
      refine deriv_smoothTransition_eq_zero ?_
      rcases not_and_or.1 hn with hn | hn <;> rw [not_lt] at hn
      · exact .inl (by linarith)
      · exact .inr (by linarith)
    have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
      (2 * (t - 1 / 4))).hasDerivAt.comp t (((hasDerivAt_id' t).sub_const (1 / 4)).const_mul 2)
    rw [h0, zero_mul] at hd
    exact hd.deriv

/-- A crossing with the core lies in the middle half, where the push-off turns. -/
theorem mem_Ioo_of_annulus_eq_zero {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (h : (annulus p).2 = 0) : p.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
  by_contra hn
  obtain ⟨s, hs, -⟩ := turnFactor_of_annulus_eq_zero hp.2 h
  rw [(turnFactor_eq_one_of_notMem hp.1 hn).1] at hs
  obtain ⟨h1, h2⟩ : (1 : ℝ) = s ∧ (0 : ℝ) = s * 2 := by
    simpa [far, Complex.ext_iff, real_smul] using hs
  linarith

/-- The core crosses the annulus only once. -/
theorem eq_of_annulus_eq_zero {p q : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (h : (annulus p).2 = 0) (h' : (annulus q).2 = 0) :
    p = q := by
  obtain ⟨s, hs, hsn, hs5, hsl⟩ := turnFactor_of_annulus_eq_zero hp.2 h
  obtain ⟨s', hs', hsn', hs5', hsl'⟩ := turnFactor_of_annulus_eq_zero hq.2 h'
  obtain rfl : s = s' := by nlinarith
  have hl : p.2 = q.2 :=
    mul_right_cancel₀ (by linarith : (1 : ℝ) - s ≠ 0) (hsl.trans hsl'.symm)
  have hP := mem_Ioo_of_annulus_eq_zero hp h
  have hQ := mem_Ioo_of_annulus_eq_zero hq h'
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (hs.trans hs'.symm)
  have hn' := congrArg im hn
  simp at hn'
  have hmem : ∀ t ∈ Ioo (1 / 4 : ℝ) (3 / 4), phase t ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rw [phase_eq_smoothTransition ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    exact ⟨Real.smoothTransition.pos_of_pos (by linarith [ht.1]),
      Real.smoothTransition.lt_one_of_lt_one (by linarith [ht.2])⟩
  have hn0 : phase p.1 = phase q.1 + n := by
    have := Real.pi_pos
    nlinarith
  obtain ⟨a1, a2⟩ := hmem _ hP
  obtain ⟨b1, b2⟩ := hmem _ hQ
  obtain rfl : n = 0 := by
    have : -1 < (n : ℝ) ∧ (n : ℝ) < 1 := ⟨by linarith, by linarith⟩
    have : -1 < n ∧ n < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    omega
  rw [phase_eq_smoothTransition hp.1, phase_eq_smoothTransition hq.1, Int.cast_zero,
    add_zero] at hn0
  have := smoothTransition_strictMonoOn.injOn ⟨by linarith [hP.1], by linarith [hP.2]⟩
    ⟨by linarith [hQ.1], by linarith [hQ.2]⟩ hn0
  exact Prod.ext (by linarith) hl

/-- The core crosses the annulus, near its middle and transversally. -/
theorem exists_puncture : ∃ p : ℝ × ℝ, p ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ Icc (3 / 10 : ℝ) (7 / 10) ∧
    (annulus p).2 = 0 ∧ deriv phase p.1 ≠ 0 := by
  set f : ℝ → ℝ := fun t => (turnFactor t).im - 2 * (turnFactor t).re with hf
  have hfc : Continuous f := by
    have hc := LayerCrossing.contDiff_turnFactor.continuous
    exact (continuous_im.comp hc).sub (continuous_const.mul (continuous_re.comp hc))
  -- a time by which three quarters of the turn are made
  obtain ⟨t₁, ht₁, hph₁⟩ : ∃ t ∈ Icc (1 / 2 : ℝ) (3 / 4), phase t = 3 / 4 := by
    refine intermediate_value_Icc (by norm_num)
      LayerCrossing.contDiff_phase.continuous.continuousOn ⟨?_, ?_⟩
    · rw [phase_eq_smoothTransition ⟨by norm_num, by norm_num⟩]
      norm_num [smoothTransition_half]
    · rw [phase_eq_smoothTransition ⟨by norm_num, by norm_num⟩]
      norm_num [Real.smoothTransition.one_of_one_le]
  have hre : ∀ t, (turnFactor t).re = Real.cos (2 * Real.pi * phase t) ∧
      (turnFactor t).im = Real.sin (2 * Real.pi * phase t) := fun t =>
    ⟨exp_ofReal_mul_I_re _, exp_ofReal_mul_I_im _⟩
  have hcs : Real.cos (2 * Real.pi * (3 / 4)) = 0 ∧ Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have h0 : f t₁ ≤ 0 := by simp [hf, hre, hph₁, hcs]
  have h1 : 0 ≤ f (1 / 2) := by
    have : phase (1 / 2) = 1 / 2 := by
      rw [phase_eq_smoothTransition ⟨by norm_num, by norm_num⟩]
      norm_num [smoothTransition_half]
    simp only [hf, hre, this, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi,
      Real.sin_pi]
    norm_num
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' ht₁.1 hfc.continuousOn ⟨h0, h1⟩
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2, ht₁.2]⟩
  -- there the push-off points away from the parallel copy
  have hphle : phase t ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
    have hm : Monotone fun x => Real.smoothTransition (2 * (x - 1 / 4)) := fun x y h =>
      Real.smoothTransition.monotone (by linarith)
    have e1 : phase (1 / 2) = 1 / 2 := by
      rw [phase_eq_smoothTransition ⟨by norm_num, by norm_num⟩]
      norm_num [smoothTransition_half]
    refine ⟨?_, ?_⟩
    · rw [← e1, phase_eq_smoothTransition htI, phase_eq_smoothTransition ⟨by norm_num, by norm_num⟩]
      exact hm ht.1
    · rw [← hph₁, phase_eq_smoothTransition htI,
        phase_eq_smoothTransition ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩]
      exact hm ht.2
  have hcneg : (turnFactor t).re ≤ 0 := by
    rw [(hre t).1]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [Real.pi_pos, hphle.1])
      (by nlinarith [Real.pi_pos, hphle.2])
  set s := (turnFactor t).re
  have hts : turnFactor t = s • far := by
    refine Complex.ext (by simp [s, far]) ?_
    simp only [hf] at hft
    simp [s, far]
    linarith
  have hs5 : 5 * s ^ 2 = 1 := by
    have e := congrArg normSq hts
    rw [normSq_eq_norm_sq, LayerCrossing.norm_turnFactor, real_smul, normSq_mul,
      normSq_ofReal] at e
    simp [far, normSq_apply] at e
    linarith
  have hsneg : s < 0 := lt_of_le_of_ne hcneg fun e => by norm_num [e] at hs5
  have hs' : (3 / 7 : ℝ) ≤ -s ∧ -s ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hl : 1 / (1 - s) ∈ Icc (3 / 10 : ℝ) (7 / 10) :=
    ⟨by rw [le_div_iff₀ (by linarith)]; linarith, by rw [div_le_iff₀ (by linarith)]; linarith⟩
  have hzero : (annulus (t, 1 / (1 - s))).2 = 0 := by
    simp only [annulus, hts, smul_smul, ← add_smul]
    rw [show 1 - 1 / (1 - s) + 1 / (1 - s) * s = 0 by
      field_simp [show (1 - s : ℝ) ≠ 0 by linarith]; ring, zero_smul]
  have hmid := mem_Ioo_of_annulus_eq_zero (p := (t, 1 / (1 - s)))
    ⟨htI, by constructor <;> linarith [hl.1, hl.2]⟩ hzero
  refine ⟨(t, 1 / (1 - s)), ⟨hmid, hl⟩, hzero, ?_⟩
  have hev : phase =ᶠ[nhds t] fun x => Real.smoothTransition (2 * (x - 1 / 4)) := by
    filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < t by linarith [hmid.1])
      (show t < 1 by linarith [hmid.2])] with x hx
    exact phase_eq_smoothTransition ⟨hx.1.le, hx.2.le⟩
  have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
    (2 * (t - 1 / 4))).hasDerivAt.comp t (((hasDerivAt_id' t).sub_const (1 / 4)).const_mul 2)
  show deriv phase t ≠ 0
  rw [hev.deriv_eq, show deriv (fun x => Real.smoothTransition (2 * (x - 1 / 4))) t = _ from
    hd.deriv]
  have := deriv_smoothTransition_pos (x := 2 * (t - 1 / 4)) (by linarith [hmid.1])
    (by linarith [hmid.2])
  positivity

end Canon.LayerCancel

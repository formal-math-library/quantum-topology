/-
A motion which straightens one end of an arc at its puncture.
-/
import Canon.Lemmas.Analysis.LineSection
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Skein.BallCompress
import Canon.Lemmas.Skein.RogerYang.Quantum.Motion
import Canon.Lemmas.Skein.RogerYang.Span.StraightenFamily

/-!
# The motion which straightens an end

In a chart centred at the puncture an end of an arc is the image of a straight strip under a map
of `ℂ × ℝ` near the segment `{0} × [μ - w, μ + w]`: it turns every horizontal plane by the angle
of the velocity of the band and moves along the segment like the height of the end.  The straight
path from the identity to this map is an embedding near the segment at every time and keeps the
axis, so it extends to a compactly supported family keeping the axis, and the inverse family,
implanted by the chart, is a motion which makes the end straight.

## Main statements

* `Skein.RogerYang.Quantum.exists_supportedFamily_straightStrip`: the family in the model.
* `Skein.RogerYang.Straighten.IsEndChart.exists_motion`: a family keeping the axis as a motion.
* `Skein.RogerYang.Quantum.exists_motion_straightEnd`: the straightening motion.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Skein.RogerYang

open Straighten

namespace Quantum

/-- **The family carrying a straight strip to a band in the model.**  A band `(Z, H)` leaving the
axis `z = 0` along the segment of centre `μ` and half-width `w` is, near its end, the image of the
straight strip of velocity `ζ` under the last stage of a family supported near the segment which
keeps the axis. -/
theorem exists_supportedFamily_straightStrip {Z : ℝ × ℝ → ℂ} {H : ℝ × ℝ → ℝ}
    (hZ : ContDiff ℝ ∞ Z) (hH : ContDiff ℝ ∞ H) (hZ0 : ∀ s, Z (0, s) = 0)
    (hd : ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ Z (0, s) (1, 0) ≠ 0)
    (hh : ∀ s ∈ Icc (-1 : ℝ) 1, 0 < fderiv ℝ H (0, s) (0, 1)) {μ w : ℝ}
    (hμ : μ = (H (0, 1) + H (0, -1)) / 2) (hw : w = (H (0, 1) - H (0, -1)) / 2) {ζ : ℂ}
    (hζ : ζ ≠ 0) {O : Set (ℂ × ℝ)} (hO : IsOpen O)
    (hseg : ∀ y ∈ Icc (μ - w) (μ + w), ((0 : ℂ), y) ∈ O) :
    0 < w ∧ ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, Manifold.IsSupportedFamily O Θ ∧
      (∀ t x, (Θ t x).1 = 0 ↔ x.1 = 0) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p ∈ endRect δ,
        Θ 1 (straightFst ζ p, straightSnd μ w p) = (Z p, H p) := by
  have hHd : ∀ s, HasDerivAt (fun σ => H (0, σ)) (fderiv ℝ H (0, s) (0, 1)) s := fun s =>
    ((hH.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
  have hmono : StrictMonoOn (fun σ => H (0, σ)) (Icc (-1) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (hH.continuous.comp (Continuous.prodMk_right 0)).continuousOn fun s hs => by
        rw [(hHd s).deriv]
        exact hh s (interior_subset hs)
  have hw0 : 0 < w := by
    have := hmono (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
      (show (-1 : ℝ) < 1 by norm_num)
    simp only at this
    linarith
  refine ⟨hw0, ?_⟩
  -- the angle and the length of the velocity
  set d : ℝ → ℂ := fun s => fderiv ℝ Z (0, s) (1, 0) / ζ with hddef
  have hdc : ContDiff ℝ ∞ d :=
    (((hZ.fderiv_right le_rfl).comp (contDiff_const.prodMk contDiff_id)).clm_apply
      contDiff_const).div_const _
  obtain ⟨ρ₀, hρ₀, hdne⟩ : ∃ ρ₀ > 0, ∀ s, |s| < 1 + ρ₀ → d s ≠ 0 := by
    obtain ⟨ρ₀, hρ₀, h⟩ := isCompact_Icc.exists_thickening_subset_open
      (isOpen_compl_singleton.preimage hdc.continuous) (s := Icc (-1 : ℝ) 1)
      fun s hs => div_ne_zero (hd s hs) hζ
    refine ⟨ρ₀, hρ₀, fun s hs => h (Metric.mem_thickening_iff.2 ?_)⟩
    obtain ⟨h1, h2⟩ := abs_lt.1 hs
    rcases le_total s (-1) with hl | hl
    · exact ⟨-1, by norm_num, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
    rcases le_total s 1 with hl' | hl'
    · exact ⟨s, ⟨hl, hl'⟩, by simpa using hρ₀⟩
    · exact ⟨1, by norm_num, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
  set ψ : ℝ → ℝ := fun s => compressLine (3 * ρ₀) (3 * s) / 3
  have hψne : ∀ s, d (ψ s) ≠ 0 := fun s => hdne _ (by
    have := abs_compressLine_lt (show (0 : ℝ) < 3 * ρ₀ by positivity) (3 * s)
    simp only [ψ, abs_div, Nat.abs_ofNat]
    linarith)
  have hψid : ∀ s ∈ Icc (-1 : ℝ) 1, ψ s = s := fun s hs => by
    simp only [ψ]
    rw [compressLine_of_abs_le (by positivity) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    ring
  obtain ⟨F, hF, hexp, -⟩ := Complex.exists_contDiff_log_of_normedSpace
    (hdc.comp (((contDiff_compressLine _).comp (contDiff_const.mul contDiff_id)).div_const 3))
    hψne (y₀ := (0 : ℝ)) (c := Complex.log (d (ψ 0))) (Complex.exp_log (hψne 0))
  set α : ℝ → ℝ := fun s => (F s).im with hαdef
  set lam : ℝ → ℝ := fun s => Real.exp (F s).re with hlamdef
  set E : ℝ → ℂ := fun s => Complex.exp (-(Complex.I * α s)) with hEdef
  have hαc : ContDiff ℝ ∞ α := Complex.imCLM.contDiff.comp hF
  have hEc : ContDiff ℝ ∞ E :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hαc)).neg).cexp
  have hvel : ∀ s ∈ Icc (-1 : ℝ) 1, fderiv ℝ Z (0, s) (1, 0) * E s = (lam s : ℂ) * ζ := by
    intro s hs
    have h1 : Complex.exp (F s) = fderiv ℝ Z (0, s) (1, 0) / ζ :=
      (hexp s).trans (congrArg d (hψid s hs))
    have h2 : Complex.exp (F s) * E s = (lam s : ℂ) := by
      simp only [hEdef, hlamdef, hαdef, Complex.ofReal_exp]
      rw [← Complex.exp_add]
      exact congrArg Complex.exp (Complex.ext (by simp) (by simp))
    rw [h1, div_mul_eq_mul_div, div_eq_iff hζ] at h2
    exact h2
  -- the band along the velocity near the end
  set ε : ℝ → ℝ := fun s => ‖ζ‖ * min 1 (lam s) / 2 with hεdef
  have hlamc : Continuous lam := Real.continuous_exp.comp (Complex.continuous_re.comp hF.continuous)
  have hN : IsOpen {p : ℝ × ℝ | ‖fderiv ℝ Z p (1, 0) * E p.2 - (lam p.2 : ℂ) * ζ‖ < ε p.2} :=
    isOpen_lt
      (((((hZ.fderiv_right (m := ∞) le_rfl).continuous).clm_apply continuous_const).mul
        (hEc.continuous.comp continuous_snd)).sub
          ((Complex.continuous_ofReal.comp (hlamc.comp continuous_snd)).mul continuous_const)).norm
      (((continuous_const.mul (continuous_const.min hlamc)).div_const 2).comp continuous_snd)
  obtain ⟨U₀, V₀, hU₀, hV₀, h0U₀, hIV₀, hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hN fun p hp => by
      obtain ⟨t, s⟩ := p
      obtain ⟨rfl, hs⟩ : t = 0 ∧ s ∈ Icc (-1 : ℝ) 1 := hp
      simp only [mem_ofPred_eq]
      rw [hvel s hs, sub_self, norm_zero]
      exact div_pos (mul_pos (norm_pos_iff.2 hζ) (lt_min one_pos (Real.exp_pos _))) two_pos
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU₀ 0 (h0U₀ rfl)
  have herr : ∀ t s, |t| < ρ → s ∈ V₀ →
      ‖Z (t, s) * E s - (t : ℂ) * ((lam s : ℂ) * ζ)‖ ≤ ε s * |t| := fun t s ht hs => by
    have hder : ∀ τ ∈ Metric.ball (0 : ℝ) ρ, HasDerivWithinAt
        (fun τ => Z (τ, s) * E s - (τ : ℂ) * ((lam s : ℂ) * ζ))
        (fderiv ℝ Z (τ, s) (1, 0) * E s - (lam s : ℂ) * ζ) (Metric.ball 0 ρ) τ := fun τ _ => by
      have h1 : HasDerivAt (fun τ => Z (τ, s)) (fderiv ℝ Z (τ, s) (1, 0)) τ :=
        ((hZ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt τ
          ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ s))
      simpa using ((h1.mul_const (E s)).fun_sub
        ((hasDerivAt_id τ).ofReal_comp.mul_const ((lam s : ℂ) * ζ))).hasDerivWithinAt
    have h := (convex_ball (0 : ℝ) ρ).norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun τ hτ => le_of_lt (show ‖fderiv ℝ Z (τ, s) (1, 0) * E s - (lam s : ℂ) * ζ‖ < ε s from
        hUV (mk_mem_prod (hρU hτ) hs))) (Metric.mem_ball_self hρ)
      (by simpa [Real.dist_eq] using ht)
    simpa [hZ0] using h
  -- the path of maps
  set ts : ℂ × ℝ → ℝ × ℝ := fun x => ((x.1 / ζ).re, (x.2 - μ) / w) with htsdef
  set Q : ℝ → ℂ × ℝ → ℂ := fun u x =>
    x.1 + (u : ℂ) * (Z (ts x) * E (ts x).2 - ((ts x).1 : ℂ) * ζ) with hQdef
  set f : ℝ → ℂ × ℝ → ℂ × ℝ := fun u x =>
    (Complex.exp ((u : ℂ) * (Complex.I * α (ts x).2)) * Q u x,
      (1 - u) * x.2 + u * H (ts x)) with hfdef
  have htsc : ContDiff ℝ ∞ ts :=
    (Complex.reCLM.contDiff.comp (contDiff_fst.div_const ζ)).prodMk
      ((contDiff_snd.sub contDiff_const).div_const w)
  have hfc : ContDiff ℝ ∞ (uncurry f) := by
    have hu : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => (q.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have ht : ContDiff ℝ ∞ fun q : ℝ × ℂ × ℝ => ts q.2 := htsc.comp contDiff_snd
    refine ((hu.mul (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (hαc.comp ht.snd)))).cexp.mul
        (contDiff_snd.fst.add (hu.mul (((hZ.comp ht).mul (hEc.comp ht.snd)).sub
          ((Complex.ofRealCLM.contDiff.comp ht.fst).mul contDiff_const))))).prodMk ?_
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd.snd).add
      (contDiff_fst.mul (hH.comp ht))
  have hQ0 : ∀ u x, x.1 = 0 → Q u x = 0 := fun u x hx => by
    simp [hQdef, htsdef, hx, hZ0]
  set W : Set (ℂ × ℝ) := ts ⁻¹' ({t | |t| < ρ} ×ˢ V₀) with hWdef
  have hW : IsOpen W := ((isOpen_lt continuous_abs continuous_const).prod hV₀).preimage
    htsc.continuous
  set K : Set (ℂ × ℝ) := {0} ×ˢ Icc (μ - w) (μ + w) with hKdef
  have hKts : ∀ x ∈ K, ts x = (0, (x.2 - μ) / w) ∧ (x.2 - μ) / w ∈ Icc (-1 : ℝ) 1 := by
    rintro ⟨z, y⟩ ⟨rfl, hy⟩
    refine ⟨by simp [htsdef], ?_, ?_⟩
    · rw [le_div_iff₀ hw0]; linarith [hy.1]
    · rw [div_le_iff₀ hw0]; linarith [hy.2]
  have hKW : K ⊆ W := fun x hx => by
    obtain ⟨e, hs⟩ := hKts x hx
    simp only [hWdef, mem_preimage, e]
    exact ⟨by simpa using hρ, hIV₀ hs⟩
  have hsecond : ∀ u ∈ Icc (0 : ℝ) 1,
      StrictMonoOn (fun s => (1 - u) * (μ + w * s) + u * H (0, s)) (Icc (-1) 1) := by
    intro u hu a ha b hb hab
    have h1 := hmono ha hb hab
    have h2 := mul_lt_mul_of_pos_left hab hw0
    simp only at h1 ⊢
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · linarith
    · nlinarith [mul_lt_mul_of_pos_left h1 hu0,
        mul_le_mul_of_nonneg_left h2.le (sub_nonneg.2 hu.2)]
  have hfK : ∀ u, ∀ x ∈ K,
      f u x = (0, (1 - u) * (μ + w * ((x.2 - μ) / w)) + u * H (0, (x.2 - μ) / w)) := by
    intro u x hx
    have e : μ + w * ((x.2 - μ) / w) = x.2 := by field_simp; ring
    simp only [hfdef, hQ0 u x hx.1, mul_zero, (hKts x hx).1, e]
  have hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (f u) K := fun u hu x hx y hy e => by
    rw [hfK u x hx, hfK u y hy] at e
    have := (hsecond u hu).injOn (hKts x hx).2 (hKts y hy).2 (congrArg Prod.snd e)
    refine Prod.ext (hx.1.trans hy.1.symm) ?_
    field_simp at this
    linarith
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, Bijective (fderiv ℝ (f u) x) := by
    intro u hu x hx
    obtain ⟨ets, hs⟩ := hKts x hx
    set s := (x.2 - μ) / w with hsdef
    set L : ℂ × ℝ →L[ℝ] ℝ × ℝ :=
      (Complex.reCLM.comp ((ζ⁻¹ : ℂ) • ContinuousLinearMap.fst ℝ ℂ ℝ)).prod
        (w⁻¹ • ContinuousLinearMap.snd ℝ ℂ ℝ) with hL
    have hts : HasFDerivAt ts L x := by
      refine HasFDerivAt.prodMk ?_ ?_
      · have := Complex.reCLM.hasFDerivAt.comp x
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_smul (ζ⁻¹ : ℂ))
        simpa [Function.comp_def, div_eq_inv_mul] using this
      · simpa [div_eq_inv_mul] using
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const μ).const_mul w⁻¹
    have hZd : HasFDerivAt (fun y => Z (ts y)) ((fderiv ℝ Z (0, s)).comp L) x := by
      refine HasFDerivAt.comp x ?_ hts
      rw [ets]
      exact (hZ.differentiable (by simp) _).hasFDerivAt
    have hHd' : HasFDerivAt (fun y => H (ts y)) ((fderiv ℝ H (0, s)).comp L) x := by
      refine HasFDerivAt.comp x ?_ hts
      rw [ets]
      exact (hH.differentiable (by simp) _).hasFDerivAt
    have hEd : DifferentiableAt ℝ (fun y => E (ts y).2) x :=
      ((hEc.comp htsc.snd).differentiable (by simp)) x
    have hZE : HasFDerivAt (fun y => Z (ts y) * E (ts y).2)
        (E s • (fderiv ℝ Z (0, s)).comp L) x := by
      refine (hZd.fun_mul hEd.hasFDerivAt).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp [ets, hZ0]
    have htζ : HasFDerivAt (fun y => ((ts y).1 : ℂ) * ζ)
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L).smulRight ζ) x := by
      simpa [Complex.real_smul] using
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := ts x)).comp x hts).smul_const ζ
    have hQd : HasFDerivAt (Q u) (ContinuousLinearMap.fst ℝ ℂ ℝ + (u : ℂ) •
        (E s • (fderiv ℝ Z (0, s)).comp L -
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L).smulRight ζ)) x :=
      (hasFDerivAt_fst (p := x)).add ((hZE.sub htζ).const_mul (u : ℂ))
    have hPd : DifferentiableAt ℝ
        (fun y => Complex.exp ((u : ℂ) * (Complex.I * α (ts y).2))) x :=
      (contDiff_const.mul (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (hαc.comp htsc.snd)))).cexp.differentiable (by simp) x
    have h1 : HasFDerivAt (fun y => Complex.exp ((u : ℂ) * (Complex.I * α (ts y).2)) * Q u y)
        (Complex.exp ((u : ℂ) * (Complex.I * α (ts x).2)) • (ContinuousLinearMap.fst ℝ ℂ ℝ +
          (u : ℂ) • (E s • (fderiv ℝ Z (0, s)).comp L -
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L).smulRight ζ))) x :=
      (hPd.hasFDerivAt.fun_mul hQd).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [hQ0 u x hx.1])
    have h2 : HasFDerivAt (fun y : ℂ × ℝ => (1 - u) * y.2 + u * H (ts y))
        ((1 - u) • ContinuousLinearMap.snd ℝ ℂ ℝ + u • (fderiv ℝ H (0, s)).comp L) x :=
      ((hasFDerivAt_snd (p := x)).const_mul (1 - u)).add (hHd'.const_mul u)
    have hfd : HasFDerivAt (f u) _ x := h1.prodMk h2
    rw [hfd.fderiv]
    refine (fun hi => ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩) ?_
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [ContinuousLinearMap.prod_apply] at hv
    obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
    simp only [ets, add_apply, smul_apply,
      sub_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, mul_eq_zero, Complex.exp_ne_zero, false_or, Prod.fst_zero,
      Prod.snd_zero] at hv1 hv2
    set a := (L v).1 with hadef
    set b := (L v).2 with hbdef
    have hZ01 : fderiv ℝ Z (0, s) (0, 1) = 0 := by
      have h1 : HasDerivAt (fun σ => Z (0, σ)) (fderiv ℝ Z (0, s) (0, 1)) s :=
        ((hZ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_const s (0 : ℝ)).prodMk (hasDerivAt_id s))
      exact h1.unique (by simpa [hZ0] using hasDerivAt_const s (0 : ℂ))
    have hZL : fderiv ℝ Z (0, s) (L v) = (a : ℂ) * fderiv ℝ Z (0, s) (1, 0) := by
      conv_lhs => rw [show L v = a • ((1, 0) : ℝ × ℝ) + b • ((0, 1) : ℝ × ℝ) by
        ext <;> simp [hadef, hbdef]]
      rw [map_add, map_smul, map_smul, hZ01, smul_zero, add_zero, Complex.real_smul]
    rw [hZL, Complex.real_smul] at hv1
    have hdiv : v.1 / ζ + ((u * (lam s - 1) * a : ℝ) : ℂ) = 0 := by
      have e := hvel s hs
      push_cast
      field_simp
      linear_combination hv1 - (u : ℂ) * a * e
    have ha : a = 0 := by
      have h := congrArg Complex.re hdiv
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at h
      rw [show (v.1 / ζ).re = a by simp [hadef, hL, div_eq_inv_mul]] at h
      have hpos : 0 < 1 + u * (lam s - 1) := by
        have := Real.exp_pos (F s).re
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · simp
        · nlinarith [mul_pos hu0 this, hu.2]
      by_contra hne
      exact hne ((mul_eq_zero.1 (show a * (1 + u * (lam s - 1)) = 0 by linear_combination h))
        |>.resolve_right hpos.ne')
    have hv0 : v.1 = 0 := by simpa [ha, hζ] using hdiv
    refine Prod.ext hv0 ?_
    have hb : b = v.2 / w := by simp [hbdef, hL, div_eq_inv_mul]
    have hHL : fderiv ℝ H (0, s) (L v) = b * fderiv ℝ H (0, s) (0, 1) := by
      conv_lhs => rw [show L v = b • ((0, 1) : ℝ × ℝ) by
        ext <;> simp [← hadef, ha, hbdef]]
      rw [map_smul, smul_eq_mul]
    rw [hHL, hb] at hv2
    have hpos : 0 < (1 - u) + u * (fderiv ℝ H (0, s) (0, 1) / w) := by
      have := div_pos (hh s hs) hw0
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp
      · nlinarith [mul_pos hu0 this, hu.2]
    exact (mul_eq_zero.1 (show ((1 - u) + u * (fderiv ℝ H (0, s) (0, 1) / w)) * v.2 = 0 by
      linear_combination hv2)).resolve_left hpos.ne'
  have hmaps : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, f u x ∈ O ∨ x ∈ (∅ : Set (ℂ × ℝ)) := by
    intro u hu x hx
    obtain ⟨-, hs⟩ := hKts x hx
    rw [hfK u x hx]
    have e1 : H (0, -1) = μ - w := by rw [hμ, hw]; ring
    have e2 : H (0, 1) = μ + w := by rw [hμ, hw]; ring
    refine Or.inl (hseg _ ⟨?_, ?_⟩)
    · have h : (1 - u) * (μ + w * -1) + u * H (0, -1) ≤ _ :=
        (hsecond u hu).monotoneOn (left_mem_Icc.2 (by norm_num)) hs hs.1
      rw [e1] at h
      linarith
    · have h : _ ≤ (1 - u) * (μ + w * 1) + u * H (0, 1) :=
        (hsecond u hu).monotoneOn hs (right_mem_Icc.2 (by norm_num)) hs.2
      rw [e2] at h
      linarith
  have h0 : ∀ x ∈ W, f 0 x = x := fun x _ => by simp [hfdef, hQdef]
  obtain ⟨Θ, τ, hΘ, -, hΘA, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping
      (isCompact_singleton.prod isCompact_Icc : IsCompact K) hW hKW hfc.contDiffOn h0 hO
      isOpen_empty (fun _ y hy => hy.1.elim) hinj hder hmaps
  refine ⟨Θ, hΘ, fun t x => ?_, ?_⟩
  · have hA := hΘA (LinearMap.ker (LinearMap.fst ℝ ℂ ℝ)) (fun u hu y hy => ?_) t x
    · simpa using hA
    simp only [LinearMap.mem_ker, LinearMap.fst_apply, hfdef, mul_eq_zero, Complex.exp_ne_zero,
      false_or]
    refine ⟨fun hq => ?_, hQ0 u y⟩
    obtain ⟨ht, hs⟩ := hy
    set t' := (ts y).1 with ht'
    set s' := (ts y).2 with hs'
    set err := Z (t', s') * E s' - (t' : ℂ) * ((lam s' : ℂ) * ζ) with herrdef
    have hbound : ‖err / ζ‖ ≤ min 1 (lam s') / 2 * |t'| := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hζ)]
      exact (herr t' s' ht hs).trans_eq (by simp [hεdef]; ring)
    have hdiv : y.1 / ζ + ((u * (lam s' - 1) * t' : ℝ) : ℂ) + (u : ℂ) * (err / ζ) = 0 := by
      push_cast
      field_simp
      simp only [hQdef, show ts y = (t', s') from rfl] at hq
      linear_combination hq + (u : ℂ) * herrdef
    have ht0 : t' = 0 := by
      have h := congrArg Complex.re hdiv
      simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, Complex.re_ofReal_mul] at h
      rw [show (y.1 / ζ).re = t' from rfl] at h
      have hl := Real.exp_pos (F s').re
      have hge : min 1 (lam s') ≤ 1 + u * (lam s' - 1) := by
        rcases le_total 1 (lam s') with hle | hle
        · rw [min_eq_left hle]; nlinarith [hu.1]
        · rw [min_eq_right hle]; nlinarith [hu.2]
      have hm : 0 < min 1 (lam s') := lt_min one_pos hl
      have hE : |t'| * (1 + u * (lam s' - 1)) ≤ min 1 (lam s') / 2 * |t'| := by
        rw [← abs_of_pos (hm.trans_le hge), ← abs_mul,
          show t' * (1 + u * (lam s' - 1)) = -(u * (err / ζ).re) by linear_combination h, abs_neg,
          abs_mul, abs_of_nonneg hu.1]
        exact ((mul_le_of_le_one_left (abs_nonneg _) hu.2).trans (Complex.abs_re_le_norm _)).trans
          hbound
      by_contra hne
      nlinarith [mul_le_mul_of_nonneg_left hge (abs_nonneg t'), mul_pos (abs_pos.2 hne) hm]
    have he0 : err / ζ = 0 := by
      rw [ht0, abs_zero, mul_zero] at hbound
      exact norm_le_zero_iff.1 hbound
    simpa [ht0, he0, hζ] using hdiv
  · obtain ⟨U, hU, hKU, hag'⟩ := eventually_nhdsSet_iff_exists.1 hag
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
        (straightFst ζ (t, s), straightSnd μ w (t, s)) ∈ U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
      have hc : Continuous fun z : ℝ × ℝ =>
          (straightFst ζ (z.1, z.2), straightSnd μ w (z.1, z.2)) := by
        unfold straightFst straightSnd; fun_prop
      refine hc.continuousAt.eventually_mem (hU.mem_nhds (hKU ⟨by simp [straightFst], ?_, ?_⟩))
      · simp only [straightSnd]; nlinarith [hs.1]
      · simp only [straightSnd]; nlinarith [hs.2]
    obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.eventually_nhds_iff.1 hev
    filter_upwards [Ioo_mem_nhdsGT hρ₁] with δ hδ p hp
    obtain ⟨t', s'⟩ := p
    have hmem := hball (y := t')
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hp.1.1]; exact hp.1.2.trans_lt hδ.2) s' hp.2
    rw [hag' _ hmem 1, hτ1]
    have ets : ts (straightFst ζ (t', s'), straightSnd μ w (t', s')) = (t', s') := by
      simp [htsdef, straightFst, straightSnd, hζ, hw0.ne', Complex.real_smul]
    simp only [hfdef, hQdef]
    rw [ets]
    simp only [hEdef, straightFst, Complex.real_smul, Complex.ofReal_one,
      one_mul, sub_self, zero_mul, zero_add]
    refine Prod.ext ?_ rfl
    simp only
    rw [show Complex.exp (-(Complex.I * α s')) = (Complex.exp (Complex.I * α s'))⁻¹ from
      Complex.exp_neg _]
    field_simp [Complex.exp_ne_zero]
    ring

end Quantum

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {χ : OpenPartialHomeomorph Sbar ℂ} {v : Sbar}

/-- The inverse chart times the identity is a local diffeomorphism. -/
theorem Straighten.IsEndChart.isLocalDiffeomorphAt_prodMap_symm (hχ : IsEndChart V χ v)
    {q : ℂ × ℝ} (hq : q.1 ∈ χ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map χ.symm (id : ℝ → ℝ)) q := by
  refine ⟨{
    toPartialEquiv := (χ.symm.prod (OpenPartialHomeomorph.refl ℝ)).toPartialEquiv
    open_source := χ.open_target.prod isOpen_univ
    open_target := χ.open_source.prod isOpen_univ
    contMDiffOn_toFun := hχ.contMDiffOn_prodMap_symm
    contMDiffOn_invFun := ?_ }, ⟨hq, trivial⟩, fun _ _ => rfl⟩
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hχ.contMDiffOn.prodMap contMDiffOn_id

/-- **A family keeping the axis as a motion.**  A family of `ℂ × ℝ` supported over the chart which
keeps the axis gives, through the chart, a motion with the support in the image. -/
theorem Straighten.IsEndChart.exists_motion [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]
    (hχ : IsEndChart V χ v) (hv : v ∈ V) {O : Set (ℂ × ℝ)} (hOt : O ⊆ χ.target ×ˢ univ)
    {Θ : ℝ → ℂ × ℝ → ℂ × ℝ} (hΘ : Manifold.IsSupportedFamily O Θ)
    (haxis : ∀ t x, (Θ t x).1 = 0 ↔ x.1 = 0) :
    ∃ Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ),
      Quantum.IsMotion V Ξ ∧
      (∀ t q, q.1 ∈ χ.target → Ξ t (χ.symm q.1, q.2) = (χ.symm (Θ t q).1, (Θ t q).2)) ∧
      ∀ t x, x ∉ Prod.map χ.symm id '' O → Ξ t x = x := by
  set W : Set (ℂ × ℝ) := χ.target ×ˢ univ with hWdef
  set φ : ℂ × ℝ → Sbar × ℝ := Prod.map χ.symm id with hφdef
  have hW : IsOpen W := χ.open_target.prod isOpen_univ
  have hloc : ∀ q ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ φ q :=
    fun q hq => hχ.isLocalDiffeomorphAt_prodMap_symm hq.1
  have hinj : InjOn φ W := fun x hx y hy e =>
    Prod.ext (χ.symm.injOn hx.1 hy.1 (congrArg Prod.fst e))
      (show (φ x).2 = (φ y).2 from congrArg Prod.snd e)
  obtain ⟨Θ', hΘ', hΘl⟩ := hΘ.exists_inverse
  have hsm : ∀ {η : ℝ → ℂ × ℝ → ℂ × ℝ}, Manifold.IsSupportedFamily O η →
      ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × Sbar × ℝ => Manifold.implantOn φ W (η p.1) p.2 := fun {η} hη => by
    obtain ⟨hc, -, -, C, hC, hCO, hid⟩ := hη.mono hOt
    exact Manifold.contMDiff_implantOn hW hloc hinj hC hCO (h := fun p => η p.1 p.2) hc hid
      fun t q hq => ((hη.mono hOt).mem_iff t q).2 hq
  have hinv : ∀ {η η' : ℝ → ℂ × ℝ → ℂ × ℝ}, Manifold.IsSupportedFamily O η →
      (∀ t q, η' t (η t q) = q) → ∀ t x,
      Manifold.implantOn φ W (η' t) (Manifold.implantOn φ W (η t) x) = x := by
    intro η η' hη he t x
    by_cases hx : x ∈ φ '' W
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [Manifold.implantOn_apply hinj _ hq,
        Manifold.implantOn_apply hinj _ (((hη.mono hOt).mem_iff t q).2 hq), he]
    · rw [Manifold.implantOn_of_notMem _ hx, Manifold.implantOn_of_notMem _ hx]
  let Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ) := fun t =>
    { toFun := Manifold.implantOn φ W (Θ t)
      invFun := Manifold.implantOn φ W (Θ' t)
      left_inv := hinv hΘ (fun s q => (hΘl s q).1) t
      right_inv := hinv hΘ' (fun s q => (hΘl s q).2) t
      contMDiff_toFun := (hsm hΘ).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := (hsm hΘ').comp (contMDiff_const.prodMk contMDiff_id) }
  have hval : ∀ t q, q ∈ W → Ξ t (φ q) = φ (Θ t q) := fun t q hq =>
    Manifold.implantOn_apply hinj _ hq
  have hout : ∀ t x, x ∉ φ '' O → Ξ t x = x := fun t x hx =>
    Manifold.implantOn_of_notMem_image hinj (fun q hq => hΘ.eq_of_notMem t hq) hx
  have hVaxis : ∀ q ∈ W, (φ q).1 ∈ V ↔ q.1 = 0 := fun q hq => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : χ.symm q.1 = v := hχ.inter_subset ⟨χ.map_target hq.1, h⟩
      rw [← χ.right_inv hq.1, e, hχ.map_self]
    · simp only [hφdef, Prod.map_fst, h]
      rwa [← hχ.map_self, χ.left_inv hχ.mem_source]
  refine ⟨Ξ, Quantum.IsMotion.of_fst_apply (hsm hΘ) (fun x => ?_) (fun t x => ?_)
    (fun t x hx => ?_), fun t q hq => hval t q ⟨hq, trivial⟩, hout⟩
  · exact Manifold.implantOn_of_notMem_image (C := ∅) hinj (fun q _ => hΘ.2.1 q) (by simp)
  · by_cases hx : x ∈ φ '' W
    · obtain ⟨q, hq, rfl⟩ := hx
      rw [hval t q hq, hVaxis q hq, hVaxis _ (((hΘ.mono hOt).mem_iff t q).2 hq), haxis]
    · rw [hout t x fun h => hx (image_mono hOt h)]
  · by_cases hx' : x ∈ φ '' W
    · obtain ⟨q, hq, rfl⟩ := hx'
      have h0 := (hVaxis q hq).1 hx
      rw [hval t q hq]
      simp [hφdef, h0, (haxis t q).2 h0]
    · rw [hout t x fun h => hx' (image_mono hOt h)]

namespace Quantum

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {n m : ℕ} {c : Fin n → ℝ × ℝ → Sbar × ℝ}
  {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- **The motion which straightens an end.**  In a chart centred at its puncture an end of an arc
is made straight, of any velocity and with its own height interval, by a motion supported in any
neighbourhood of the segment of the end. -/
theorem exists_motion_straightEnd (h : IsLinkParam V c a) (j : Fin m) (e : Bool)
    (hχ : IsEndChart V χ (endPoint (a j) e)) {ζ : ℂ} (hζ : ζ ≠ 0) {O : Set (Sbar × ℝ)}
    (hO : IsOpen O) (hseg : ∀ s ∈ Icc (-1 : ℝ) 1, a j (endFlip e (0, s)) ∈ O) :
    ∃ Ξ : ℝ → (Sbar × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), (𝓡 2).prod 𝓘(ℝ, ℝ)⟯ (Sbar × ℝ),
      IsMotion V Ξ ∧ (∀ u x, x ∉ O → Ξ u x = x) ∧
      ∃ δ, IsStraightEnd χ (Ξ 1 ∘ a j ∘ endFlip e) δ ζ (endCentre (a j) e)
        (endHalfWidth (a j) e) := by
  set A : ℝ × ℝ → Sbar × ℝ := a j ∘ endFlip e with hA
  have harc : IsArcParam V A := (h.isArcParam j).comp_endFlip e
  set v := endPoint (a j) e with hvdef
  have hv : v ∈ V := endPoint_mem h j e
  have hA0 : ∀ s ∈ Icc (-1 : ℝ) 1, (A (0, s)).1 = v := fun s hs => harc.vertical 0 (by simp) s hs
  obtain ⟨δ₀, hsrc, hδ₀⟩ : ∃ δ₀, (∀ p ∈ endRect δ₀, (A p).1 ∈ χ.source) ∧ δ₀ ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨δ₀, h1, h2⟩ := ((eventually_mem_of_compact (isCompact_endRect 1)
      (f := fun p => (A p).1) (continuous_fst.comp_continuousOn harc.contMDiffOn.continuousOn)
      χ.open_source continuous_fst fun p hp hp0 => by
        rw [show p = (0, p.2) from Prod.ext hp0 rfl, hA0 _ hp.2]
        exact hχ.mem_source).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    exact ⟨δ₀, fun p hp => h1 p (endRect_mono h2.2.le hp)
      (by rw [abs_of_nonneg hp.1.1]; exact hp.1.2), h2⟩
  obtain ⟨hδ₀, hδ₀1⟩ := hδ₀
  obtain ⟨hhpos, hzne⟩ := harc.endCoords_deriv (χ := χ)
    (by rw [hA0 0 (by norm_num)]; exact hχ) hδ₀ hδ₀1.le hsrc
  -- the coordinates of the end, extended to the plane
  have hA' := harc.contMDiffOn.mono (endRect_subset_bandRect hδ₀1.le)
  have hsc : MapsTo (fun p : ℝ × ℝ => (δ₀ * p.1, p.2)) bandRect (endRect δ₀) := fun p hp =>
    ⟨⟨mul_nonneg hδ₀.le hp.1.1, mul_le_of_le_one_right hδ₀.le hp.1.2⟩, hp.2⟩
  obtain ⟨g, hg, hge⟩ := SeeleyExtension.exists_contDiff_extension_rect_of_contDiffOn
    (fun p : ℝ × ℝ => (χ (A (δ₀ * p.1, p.2)).1, (A (δ₀ * p.1, p.2)).2))
    (ContDiffOn.prodMk
      ((contMDiffOn_iff_contDiffOn.1 (hχ.contMDiffOn.comp (contMDiff_fst.comp_contMDiffOn hA')
        hsrc)).comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn hsc)
      ((contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn hA')).comp
        ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn hsc))
  set Z : ℝ × ℝ → ℂ := fun p => (g (p.1 / δ₀, p.2)).1 - (g (0, p.2)).1 with hZdef
  set H : ℝ × ℝ → ℝ := fun p => (g (p.1 / δ₀, p.2)).2 with hHdef
  have hgd : ContDiff ℝ ∞ fun p : ℝ × ℝ => g (p.1 / δ₀, p.2) :=
    hg.comp ((contDiff_fst.div_const _).prodMk contDiff_snd)
  have hcoords : ∀ p ∈ endRect δ₀, Z p = χ (A p).1 ∧ H p = (A p).2 := fun p hp => by
    have h1 := hge (p.1 / δ₀, p.2) ⟨⟨div_nonneg hp.1.1 hδ₀.le, (div_le_one hδ₀).2 hp.1.2⟩, hp.2⟩
    have h2 := hge (0, p.2) ⟨⟨le_rfl, zero_le_one⟩, hp.2⟩
    simp only [mul_div_cancel₀ _ hδ₀.ne', mul_zero] at h1 h2
    simp [hZdef, hHdef, h1, h2, hA0 _ hp.2, hχ.map_self]
  have hZc : ContDiff ℝ ∞ Z :=
    hgd.fst.sub (hg.comp (contDiff_const.prodMk contDiff_snd)).fst
  have hHc : ContDiff ℝ ∞ H := hgd.snd
  have hfd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ × ℝ → F},
      ContDiff ℝ ∞ f → EqOn f f' (endRect δ₀) → ∀ s ∈ Icc (-1 : ℝ) 1,
      fderivWithin ℝ f' (endRect δ₀) (0, s) = fderiv ℝ f (0, s) := by
    intro F _ _ f f' hf heq s hs
    have hp := zero_mk_mem_endRect hδ₀.le hs
    rw [← fderivWithin_congr heq (heq hp)]
    exact (hf.differentiable (by simp) _).fderivWithin (uniqueDiffOn_endRect hδ₀ _ hp)
  have hseg' : ∀ s ∈ Icc (-1 : ℝ) 1, H (0, s) = (a j (endFlip e (0, s))).2 := fun s hs =>
    (hcoords _ (zero_mk_mem_endRect hδ₀.le hs)).2
  set μ := endCentre (a j) e with hμdef
  set w := endHalfWidth (a j) e with hwdef
  have hμ : μ = (H (0, 1) + H (0, -1)) / 2 := by
    rw [hseg' 1 (by norm_num), hseg' (-1) (by norm_num)]
    rfl
  have hw : w = (H (0, 1) - H (0, -1)) / 2 := by
    rw [hseg' 1 (by norm_num), hseg' (-1) (by norm_num)]
    rfl
  set O₁ : Set (ℂ × ℝ) := χ.target ×ˢ univ ∩ Prod.map χ.symm id ⁻¹' O
  have hO₁ : IsOpen O₁ :=
    hχ.contMDiffOn_prodMap_symm.continuousOn.isOpen_inter_preimage
      (χ.open_target.prod isOpen_univ) hO
  have h0t : (0 : ℂ) ∈ χ.target := hχ.map_self ▸ χ.map_source hχ.mem_source
  have hs0 : χ.symm 0 = v := by rw [← hχ.map_self, χ.left_inv hχ.mem_source]
  have hseg₁ : ∀ y ∈ Icc (μ - w) (μ + w), ((0 : ℂ), y) ∈ O₁ := fun y hy => by
    rw [hμ, hw] at hy
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
      (hHc.continuous.comp (Continuous.prodMk_right 0)).continuousOn
      (show y ∈ Icc (H (0, -1)) (H (0, 1)) from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    refine ⟨⟨h0t, trivial⟩, ?_⟩
    simp only [mem_preimage, Prod.map, id, hs0, comp_apply, hseg' s hs]
    rw [← hA0 s hs]
    exact hseg s hs
  obtain ⟨hw0, Θ, hΘ, haxis, hev⟩ := exists_supportedFamily_straightStrip hZc hHc
    (fun s => by simp [hZdef])
    (fun s hs => hfd hZc (fun p hp => (hcoords p hp).1) s hs ▸ hzne s hs)
    (fun s hs => hfd hHc (fun p hp => (hcoords p hp).2) s hs ▸ hhpos s hs) hμ hw hζ hO₁ hseg₁
  obtain ⟨Θ', hΘ', hΘl⟩ := hΘ.exists_inverse
  have haxis' : ∀ t x, (Θ' t x).1 = 0 ↔ x.1 = 0 := fun t x => by
    conv_rhs => rw [← (hΘl t x).2]
    exact (haxis t _).symm
  obtain ⟨Ξ, hΞ, hval, hout⟩ := hχ.exists_motion hv inter_subset_left hΘ' haxis'
  obtain ⟨δ, hagree, hδ⟩ := (hev.and (Ioo_mem_nhdsGT hδ₀)).exists
  refine ⟨Ξ, hΞ, fun u x hx => hout u x ?_, δ, ⟨hδ.1, hδ.2.trans hδ₀1⟩, hζ, hw0, fun p hp => ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact hx hq.2
  · have hp0 : p ∈ endRect δ₀ := endRect_mono hδ.2.le hp
    have e1 := hagree p hp
    have hZt : Z p ∈ χ.target := (hcoords p hp0).1 ▸ χ.map_source (hsrc p hp0)
    refine ⟨(((hΘ.mono inter_subset_left).mem_iff 1 _).1 ?_ :
      (straightFst ζ p, straightSnd μ w p) ∈ χ.target ×ˢ univ).1, ?_⟩
    · rw [e1]
      exact ⟨hZt, trivial⟩
    · have e2 : A p = (χ.symm (Z p), H p) := by
        rw [(hcoords p hp0).1, (hcoords p hp0).2, χ.left_inv (hsrc p hp0)]
      rw [comp_apply, e2, hval 1 (Z p, H p) hZt, ← e1,
        (hΘl 1 _).1]

end Quantum

end Skein.RogerYang

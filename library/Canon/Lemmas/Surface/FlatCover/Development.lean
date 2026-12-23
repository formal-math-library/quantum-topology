/-
Developing a natural germ of a flat structure along horizontal lines.
-/
import Canon.Lemmas.Surface.FlatCover.Continuation
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Development along horizontal lines

A natural map of a disc continues along the horizontal lines in the direction of increasing real
part to a natural map of a relatively open subset of the half plane, whose horizontal sections are
intervals from `0`. A section that is bounded ends as the horizontal edge of a quarter.

* `Surface.FlatCover.exists_development`.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X}

/-- **Development of a germ.** A natural map of a disc continues along the horizontal lines as
far as they avoid the special points. -/
theorem exists_development [T2Space X] {F : ℂ → X} {δ : ℝ} (hδ : 0 < δ)
    (hF : IsNatural D.charts F (ball 0 (2 * δ))) :
    ∃ (W : Set ℂ) (Φ : ℂ → X), IsNatural D.charts Φ W ∧
      (∀ w ∈ W, ∀ t ∈ Icc 0 w.re, (t : ℂ) + w.im * I ∈ W) ∧
      (∀ w ∈ W, W ∈ 𝓝[{z | 0 ≤ z.re}] w) ∧
      (∀ w ∈ ball (0 : ℂ) (2 * δ), 0 ≤ w.re → |w.im| < δ → w ∈ W ∧ Φ w = F w) ∧
      ∀ y s : ℝ, |y| < δ → 0 < s → (∀ t ∈ Ico 0 s, (t : ℂ) + y * I ∈ W) →
        (s : ℂ) + y * I ∉ W →
          ∃ q k, ∀ᶠ u in 𝓝[>] (0 : ℝ), Φ (((s - u : ℝ) : ℂ) + y * I) = D.quarter q k u := by
  classical
  -- the segments which continue the line through a point
  let P : ℂ → (ℝ → X) → ℝ → Prop := fun w h a =>
    w.re < a ∧ D.IsHSeg h (Ico 0 a) ∧ ∀ᶠ u : ℝ in 𝓝[≥] 0, h u = F (u + w.im * I)
  set W := {w : ℂ | 0 ≤ w.re ∧ |w.im| < δ ∧ ∃ h a, P w h a} with hW
  let Φ : ℂ → X := fun w => if hw : ∃ h a, P w h a then hw.choose w.re else F w
  have key : ∀ {w : ℂ} {h : ℝ → X} {a : ℝ}, 0 ≤ w.re → P w h a → Φ w = h w.re := by
    intro w h a hw0 hP
    have hex : ∃ h a, P w h a := ⟨h, a, hP⟩
    simp only [Φ, dif_pos hex]
    obtain ⟨a₀, h1, h2, h3⟩ := hex.choose_spec
    have hm : w.re < min a₀ a := lt_min h1 hP.1
    refine ((h2.mono (Ico_subset_Ico_right (min_le_left _ _))).eqOn
      (hP.2.1.mono (Ico_subset_Ico_right (min_le_right _ _))) isPreconnected_Ico
      (t := 0) ⟨le_rfl, hw0.trans_lt hm⟩ ?_ ⟨hw0, hm⟩)
    exact ((h3.and hP.2.2).filter_mono (nhdsWithin_mono _ Ico_subset_Ici_self)).mono
      fun u hu => hu.1.trans hu.2.symm
  -- near a point of the domain the development is a translate of a strip
  have hloc : ∀ w ∈ W, ∃ (d a : ℝ) (F' : ℂ → X), 0 < d ∧ w.re < a ∧
      IsNatural D.charts F' {z | z.re ∈ Ioo (-d) (a + d) ∧ |z.im| < d} ∧
      ∀ v : ℂ, 0 ≤ v.re → v.re < a → |v.im - w.im| < d → |v.im| < δ →
        v ∈ W ∧ Φ v = F' (v - w.im * I) := by
    rintro w ⟨hw0, hwy, h, a, hwa, hh, hev⟩
    set a' := (w.re + a) / 2
    have ha' : w.re < a' ∧ a' < a :=
      ⟨by simp only [a']; linarith, by simp only [a']; linarith⟩
    obtain ⟨d₀, hd₀, F', hF', hF'h⟩ := IsHSeg.exists_strip (hw0.trans ha'.1.le)
      (hh.mono fun u hu => ⟨hu.1, hu.2.trans_lt ha'.2⟩)
    simp only [zero_sub] at hF'
    set d := min d₀ δ
    have hd : 0 < d := lt_min hd₀ hδ
    have hstrip : ball (0 : ℂ) d ⊆ {z | z.re ∈ Ioo (-d₀) (a' + d₀) ∧ |z.im| < d₀} := fun z hz => by
      rw [mem_ball_zero_iff] at hz
      have hzd : ‖z‖ < d₀ := hz.trans_le (min_le_left _ _)
      have h1 := abs_lt.1 ((abs_re_le_norm z).trans_lt hzd)
      exact ⟨⟨h1.1, by linarith [h1.2, hw0, ha'.1]⟩, (abs_im_le_norm z).trans_lt hzd⟩
    have hshift : MapsTo (fun z => ((1 : ℤˣ) : ℤ) * z + w.im * I) (ball (0 : ℂ) d)
        (ball 0 (2 * δ)) := fun z hz => by
      rw [mem_ball_zero_iff] at hz ⊢
      simp only [Units.val_one, Int.cast_one, one_mul]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith [hz.trans_le (min_le_right d₀ δ)]
    have hF₁ : IsNatural D.charts (fun z => F (z + w.im * I)) (ball 0 d) := by
      simpa using hF.comp_affine 1 (w.im * I) hshift
    have heq : EqOn F' (fun z => F (z + w.im * I)) (ball 0 d) := by
      have h0 : (0 : ℂ) ∈ ball 0 d := mem_ball_self hd
      refine D.eqOn_of_eventuallyEq (hF'.mono hstrip) hF₁ (convex_ball _ _).isPreconnected h0
        (D.eventuallyEq_of_frequently (hF'.mono hstrip) hF₁ h0 ?_)
      have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 (min d a') :=
        Ioo_mem_nhdsGT (lt_min hd (hw0.trans_lt ha'.1))
      have ht : Tendsto ofReal (𝓝[>] (0 : ℝ)) (𝓝[ball 0 d \ {0}] (0 : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [hsmall] with u hu
        exact ⟨by simpa [abs_of_pos hu.1] using hu.2.trans_le (min_le_left _ _),
          by simpa using hu.1.ne'⟩
      refine ht.frequently (Eventually.frequently ?_)
      filter_upwards [hsmall, hev.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)]
        with u hu hu'
      rw [hF'h u ⟨hu.1.le, hu.2.le.trans (min_le_right _ _)⟩, hu']
    refine ⟨d, a', F', hd, ha'.1, hF'.mono fun z hz =>
      ⟨⟨by linarith [hz.1.1, min_le_left d₀ δ], by linarith [hz.1.2, min_le_left d₀ δ]⟩,
        hz.2.trans_le (min_le_left _ _)⟩, fun v hv0 hva hvy hvδ => ?_⟩
    have hP : P v (fun u => F' (u + (v.im - w.im : ℝ) * I)) a' := by
      refine ⟨hva, ?_, ?_⟩
      · have := isHSeg_comp hF' 1 (((v.im - w.im : ℝ) : ℂ) * I) (s := Ico 0 a') fun u hu => by
          simp only [Units.val_one, Int.cast_one, one_mul, mem_ofPred_eq, add_re, add_im, mul_re,
            mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, sub_zero, add_zero,
            zero_add, mem_Ioo]
          exact ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, hvy.trans_le (min_le_left _ _)⟩
        simpa using this
      · have hc : Tendsto (fun u : ℝ => (u : ℂ) + (v.im - w.im : ℝ) * I) (𝓝[≥] 0)
            (𝓝 (((v.im - w.im : ℝ) : ℂ) * I)) :=
          (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
        filter_upwards [hc.eventually (isOpen_ball.mem_nhds (show _ ∈ ball (0 : ℂ) d by
          rwa [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real,
            Real.norm_eq_abs]))] with u hu
        rw [heq hu]
        push_cast
        ring_nf
    refine ⟨⟨hv0, hvδ, _, _, hP⟩, (key hv0 hP).trans (congrArg F' ?_)⟩
    apply Complex.ext <;> simp
  have hball : ∀ w ∈ ball (0 : ℂ) (2 * δ), 0 ≤ w.re → |w.im| < δ → w ∈ W ∧ Φ w = F w := by
    intro w hw hw0 hwy
    have hc : Tendsto (fun a : ℝ => (a : ℂ) + w.im * I) (𝓝[>] w.re) (𝓝 w) :=
      (Continuous.tendsto' (f := fun a : ℝ => (a : ℂ) + w.im * I) (by fun_prop) _ _
        (re_add_im w)).mono_left nhdsWithin_le_nhds
    obtain ⟨a, ha, hwa : w.re < a⟩ :=
      ((hc.eventually (isOpen_ball.mem_nhds hw)).and self_mem_nhdsWithin).exists
    have hP : P w (fun u => F (u + w.im * I)) a := by
      refine ⟨hwa, ?_, Eventually.of_forall fun u => rfl⟩
      have := isHSeg_comp hF 1 ((w.im : ℂ) * I) (s := Ico 0 a) fun u hu => by
        rw [dist_zero_right, norm_add_mul_I] at ha
        simp only [Units.val_one, Int.cast_one, one_mul]
        rw [mem_ball_zero_iff, norm_add_mul_I]
        exact (Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2])).trans_lt ha
      simpa using this
    exact ⟨⟨hw0, hwy, _, _, hP⟩, (key hw0 hP).trans (congrArg F (re_add_im w))⟩
  have hnat : IsNatural D.charts Φ W := by
    refine IsNatural.of_nhdsWithin fun w hw => ?_
    obtain ⟨d, a, F', hd, hwa, hF', hv⟩ := hloc w hw
    have hN : {v : ℂ | v.re < a ∧ |v.im - w.im| < d} ∈ 𝓝 w :=
      ((isOpen_lt continuous_re continuous_const).inter
        (isOpen_lt (f := fun v : ℂ => |v.im - w.im|) (g := fun _ => d) (by fun_prop)
          continuous_const)).mem_nhds ⟨hwa, by simpa using hd⟩
    refine ⟨W ∩ {v | v.re < a ∧ |v.im - w.im| < d}, ⟨hw, hwa, by simpa using hd⟩,
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hN), ?_⟩
    refine ((hF'.comp_affine 1 (-(w.im * I))) fun v hv' => ?_).congr fun v hv' => ?_
    · have h1 : (v - w.im * I).re = v.re := by simp
      have h2 : (v - w.im * I).im = v.im - w.im := by simp
      simp only [Units.val_one, Int.cast_one, one_mul, ← sub_eq_add_neg, mem_ofPred_eq, h1, h2,
        mem_Ioo]
      exact ⟨⟨by linarith [hv'.1.1], by linarith [hv'.2.1]⟩, hv'.2.2⟩
    · simp [(hv v hv'.1.1 hv'.2.1 hv'.2.2 hv'.1.2.1).2, sub_eq_add_neg]
  refine ⟨W, Φ, hnat, ?_, fun w hw => ?_, hball, fun y s hy hs hin hout => ?_⟩
  · rintro w ⟨-, hwy, h, a, hwa, hh, hev⟩ t ht
    exact ⟨by simpa using ht.1, by simpa using hwy, h, a, by simpa using ht.2.trans_lt hwa, hh,
      by simpa using hev⟩
  · obtain ⟨d, a, F', hd, hwa, -, hv⟩ := hloc w hw
    have hN : {v : ℂ | v.re < a ∧ |v.im - w.im| < d ∧ |v.im| < δ} ∈ 𝓝 w :=
      ((isOpen_lt continuous_re continuous_const).inter
        ((isOpen_lt (f := fun v : ℂ => |v.im - w.im|) (g := fun _ => d) (by fun_prop)
          continuous_const).inter (isOpen_lt (f := fun v : ℂ => |v.im|) (g := fun _ => δ)
            (by fun_prop) continuous_const))).mem_nhds ⟨hwa, by simpa using hd, hw.2.1⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN] with v hv0 hvN
    exact (hv v hv0 hvN.1 hvN.2.1 hvN.2.2).1
  · have hline : D.IsHSeg (fun t : ℝ => Φ (t + y * I)) (Ico 0 s) := by
      have := isHSeg_comp hnat 1 ((y : ℂ) * I) (s := Ico 0 s) fun u hu => by simpa using hin u hu
      simpa using this
    refine (hline.extends_or_germ hs).resolve_left ?_
    rintro ⟨T', hT', g', hg', he⟩
    refine hout ⟨by simpa using hs.le, by simpa using hy, g', T', by simpa using hT', hg', ?_⟩
    have hsmall : ∀ᶠ u : ℝ in 𝓝[≥] 0, u ∈ Ico 0 s ∧ (u : ℂ) + y * I ∈ ball (0 : ℂ) (2 * δ) := by
      refine Eventually.and (Ico_mem_nhdsGE hs) ?_
      refine ((Continuous.tendsto' (by fun_prop) (0 : ℝ) ((y : ℂ) * I) (by simp)).mono_left
        nhdsWithin_le_nhds).eventually (isOpen_ball.mem_nhds ?_)
      rw [mem_ball_zero_iff, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      linarith
    filter_upwards [hsmall] with u hu
    rw [he hu.1]
    show Φ (u + y * I) = _
    rw [(hball _ hu.2 (by simpa using hu.1.1) (by simpa using hy)).2]
    simp

end Surface.FlatCover

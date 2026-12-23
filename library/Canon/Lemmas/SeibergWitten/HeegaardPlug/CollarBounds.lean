/-
Bounds for the strips behind the pages, up to the neck.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CollarHeight
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsGuide

/-!
# Bounds for the strips behind the pages

The height of the strips behind the pages is continued into the pages. It is bounded, and the
quarter turn and its changes are bounded in the lengths that belong to it. In the pages the curve of
a guide is the edge of the disc, and the lines are not turned.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_collarHeight_le`: the height and its integral.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_stripTurn_le`: the quarter turn.
* `SeibergWitten.HeegaardPlug.IsSqueeze.edgeGuide_of_lt`: the guide in the pages.
-/

open Complex Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S} {ν : ℂ × ℝ → ℂ}

/-- The quarter turn is bounded until the circles are squeezed. -/
private theorem IsSqueeze.exists_norm_le (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ τ ≤ 1, ∀ z : ℂ, |z.im| ≤ δ / 2 →
      ‖ν (z, τ)‖ ≤ R ∧ 1 ≤ R * (ν (z, τ)).im ∧
        ∀ u : ℂ, |u.re| ≤ w → |(z + u).im| ≤ δ / 2 → ‖ν (z + u, τ) - ν (z, τ)‖ ≤ R * ‖u‖ := by
  set T : Set (ℂ × ℝ) := (Icc (-w) (2 * w) ×ℂ Icc (-(δ / 2)) (δ / 2)) ×ˢ Icc 0 1
  have hT : T ⊆ {z | |z.im| < δ} ×ˢ univ := fun p hp => ⟨(abs_le.2
    (mem_reProdIm.1 hp.1).2).trans_lt (half_lt_self hδ), trivial⟩
  have hT1 : IsCompact T := (isCompact_Icc.reProdIm isCompact_Icc).prod isCompact_Icc
  have hT2 : Convex ℝ T := (((convex_Icc _ _).is_linear_preimage reCLM.isLinear).inter
    ((convex_Icc _ _).is_linear_preimage imCLM.isLinear)).prod (convex_Icc _ _)
  have h1 := hν.contDiffOn.mono hT
  obtain ⟨L, hL⟩ := h1.exists_lipschitzOnWith (by simp) hT2 hT1
  obtain ⟨M, hM⟩ := hT1.exists_bound_of_continuousOn h1.continuousOn
  obtain ⟨c, hc, hc1⟩ : ∃ c > 0, ∀ p ∈ T, c ≤ (ν p).im := by
    obtain ⟨p, hp, h2⟩ := hT1.exists_isMinOn ⟨(0, 0), by
      simp [T, mem_reProdIm, hw.le, (half_pos hδ).le]⟩
        (Complex.continuous_im.comp_continuousOn h1.continuousOn)
    exact ⟨_, hν.im_pos p.1 p.2 (hT hp).1, h2⟩
  refine ⟨max (max 1 (1 / c)) (max M L), by simp, fun τ hτ z hz => ?_⟩
  -- to the compact set
  set m : ℤ := ⌊z.re / w⌋
  have hz1 : z.re - m * w ∈ Ico 0 w := ⟨by linarith [(le_div_iff₀ hw).1 (Int.floor_le (z.re / w))],
    by linarith [(div_lt_iff₀ hw).1 (Int.lt_floor_add_one (z.re / w))]⟩
  have h2 (x : ℂ) (hx : |x.im| ≤ δ / 2) : ν (x, τ) = ν (x - m * w, max τ 0) := by
    have h3 : Function.Periodic (fun z : ℂ => ν (z, max τ 0)) w := fun z => hν.add_period z _
    refine Eq.trans ?_ (h3.sub_int_mul_eq m).symm
    rcases le_total 0 τ with h4 | h4
    · rw [max_eq_left h4]
    · rw [max_eq_right h4]
      exact hν.eq_of_le hP (hx.trans_lt (half_lt_self hδ)) (by linarith)
  have h3 (x : ℂ) (hx : |x.im| ≤ δ / 2) (hx1 : x.re - m * w ∈ Icc (-w) (2 * w)) :
      (x - m * w, max τ 0) ∈ T := by
    refine ⟨mem_reProdIm.2 ⟨by simpa using hx1, by simpa using abs_le.1 hx⟩, le_max_right _ _, ?_⟩
    exact max_le hτ zero_le_one
  have h4 := h3 z hz ⟨by linarith [hz1.1], by linarith [hz1.2]⟩
  refine ⟨?_, ?_, fun u hu hzu => ?_⟩
  · rw [h2 z hz]
    exact (hM _ h4).trans (by simp)
  · rw [h2 z hz]
    have h5 := hc1 _ h4
    refine ((div_le_iff₀ hc).1 le_rfl).trans (mul_le_mul
      ((le_max_right 1 _).trans (le_max_left _ _)) h5 hc.le (by positivity))
  · have h5 := h3 (z + u) hzu ⟨by simp; linarith [hz1.1, (abs_le.1 hu).1],
      by simp; linarith [hz1.2, (abs_le.1 hu).2]⟩
    rw [h2 z hz, h2 _ hzu]
    refine (hL.norm_sub_le h5 h4).trans ?_
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _),
      show z + u - m * w - (z - m * w) = u by ring]
    exact mul_le_mul_of_nonneg_right ((le_max_right M _).trans (le_max_right _ _)) (norm_nonneg _)

section Height

variable {μ d D t : ℝ} {h : ℝ → ℝ}

theorem collarHeight_eq_of_le (hμ : 0 < μ) (ht : t ≤ μ / 32) : collarHeight μ h t = h 0 := by
  rw [collarHeight, Real.smoothTransition.zero_of_nonpos, zero_mul, add_zero]
  rw [sub_nonpos, div_le_one hμ]
  linarith

theorem collarHeight_mem {a b : ℝ} (h0 : h 0 ∈ Icc a b) (ht : h t ∈ Icc a b) :
    collarHeight μ h t ∈ Icc a b := by
  have h1 := (convex_Icc a b).add_smul_sub_mem h0 ht
    ⟨Real.smoothTransition.nonneg (32 * t / μ - 1), Real.smoothTransition.le_one _⟩
  exact h1

theorem neckCut_eq_one (hd : 2 < d) (hμ : 0 < μ) (ht : t ≤ D - μ * d) : neckCut μ d D t = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [one_le_div (by linarith), le_sub_iff_add_le, le_div_iff₀ hμ]
  linarith

end Height

/-- **The height behind the pages, continued into the pages**, and the integral of its size. -/
theorem IsSqueeze.exists_collarHeight_le (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) {d : ℝ} (hd : 2 < d)
    (H : Handle w d) : ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D, IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      ∀ t ≤ D, let g := collarHeight μ h t
        0 < g ∧ g ≤ R ∧ (t ≤ μ → 1 ≤ R * g) ∧ (0 ≤ t → h t ≤ g) ∧
          ∀ B, 0 ≤ B → |collarWeight B μ d D h t| ≤ B * (R * μ + max (-t) 0) * g := by
  obtain ⟨k, hk, -, hh⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨K, hK, hint⟩ := H.exists_integral_neckHeight_le (by linarith)
  refine ⟨max (max k 1) (max (Real.exp 2 / k) (2 * K)), by simp, ?_⟩
  filter_upwards [hh (d + 2) 1 one_pos, self_mem_nhdsWithin] with μ hh hμ D hN
  replace hμ : 0 < μ := hμ
  obtain ⟨hD, h1, h2⟩ := hh D hN
  intro h t ht g
  have hh : Continuous h := (contDiff_neckHeight H.contDiff_stretch).continuous
  have hpos (t : ℝ) : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
  have h0 : h 0 = k := by
    refine (h1 0 (by nlinarith)).trans ?_
    simp
  have h3 (r : ℝ) (hr : 0 ≤ r) : h r ≤ max k 1 := by
    rcases le_total r (D - μ * (d + 1)) with h4 | h4
    · refine (h1 r h4).trans_le ((mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 ?_)).trans
        (le_max_left _ _))
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) hμ.le
    · exact (h2 r h4).trans (le_max_right _ _)
  have h4 (r : ℝ) (hr : r ∈ Icc 0 (μ / 16)) : h r ≤ k ∧ k ≤ 2 * h r := by
    rw [show h r = _ from h1 r (by nlinarith [hr.2])]
    have h5 : -2 * r / μ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hr.1]) hμ.le
    have h6 : -(1 / 8) ≤ -2 * r / μ := by
      rw [le_div_iff₀ hμ]
      linarith [hr.2]
    exact ⟨mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.2 h5),
      by nlinarith [Real.add_one_le_exp (-2 * r / μ)]⟩
  have h5 (r : ℝ) (hr : 0 ≤ r) : h r ≤ collarHeight μ h r ∧ collarHeight μ h r ≤ 2 * h r := by
    rcases le_total r (μ / 16) with h5 | h5
    · obtain ⟨h6, h7⟩ := h4 r ⟨hr, h5⟩
      have h8 : collarHeight μ h r ∈ Icc (h r) k :=
        collarHeight_mem (by rw [h0]; exact ⟨h6, le_rfl⟩) ⟨le_rfl, h6⟩
      exact ⟨h8.1, h8.2.trans h7⟩
    · rw [collarHeight_eq hμ h5]
      exact ⟨le_rfl, by linarith [hpos r]⟩
  have h6 (r : ℝ) (hr : r ≤ 0) : collarHeight μ h r = k :=
    (collarHeight_eq_of_le hμ (by linarith)).trans h0
  have hc : Continuous fun r => neckCut μ d D r * collarHeight μ h r :=
    contDiff_neckCut.continuous.mul (continuous_collarHeight hh)
  have h7 (r : ℝ) (hr : r ∈ Icc 0 D) :
      |∫ r in r..D, neckCut μ d D r * collarHeight μ h r| ≤ 2 * K * μ * h r := by
    refine (intervalIntegral.abs_integral_le_integral_abs hr.2).trans
      ((intervalIntegral.integral_mono_on hr.2 (hc.abs.intervalIntegrable _ _)
        ((hh.const_mul 2).intervalIntegrable _ _) fun x hx => ?_).trans ?_)
    · have h8 := h5 x (hr.1.trans hx.1)
      rw [abs_mul, abs_of_nonneg ((hpos x).le.trans h8.1)]
      exact (mul_le_of_le_one_left ((hpos x).le.trans h8.1) (abs_neckCut_le x)).trans h8.2
    · rw [intervalIntegral.integral_const_mul]
      linarith [hint μ D r hμ hr.2]
  set R := max (max k 1) (max (Real.exp 2 / k) (2 * K))
  have hR1 : max k 1 ≤ R := le_max_left _ _
  have hR2 : Real.exp 2 ≤ R * k := (div_le_iff₀ hk).1 ((le_max_left _ _).trans (le_max_right _ _))
  have hR3 : 2 * K ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total t 0 with ht0 | ht0
  · have h8 : g = k := h6 t ht0
    rw [h8]
    refine ⟨hk, (le_max_left k 1).trans hR1, fun _ => (Real.one_le_exp (by norm_num)).trans hR2,
      fun h9 => (congrArg h (le_antisymm ht0 h9)).trans_le h0.le, fun B hB => ?_⟩
    rw [collarWeight, ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), abs_mul, abs_of_nonneg hB, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hB
    have h9 : |∫ r in t..0, neckCut μ d D r * collarHeight μ h r| ≤ k * |0 - t| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
      rw [uIoc_of_le ht0] at hr
      rw [h6 r hr.2, norm_mul, Real.norm_of_nonneg hk.le]
      exact mul_le_of_le_one_left hk.le (abs_neckCut_le r)
    rw [zero_sub, abs_of_nonneg (by linarith : 0 ≤ -t)] at h9
    have h10 := h7 0 ⟨le_rfl, by nlinarith⟩
    rw [h0] at h10
    rw [max_eq_left (by linarith : 0 ≤ -t)]
    have h11 := mul_le_mul_of_nonneg_right hR3 (mul_nonneg hμ.le hk.le)
    linarith
  · obtain ⟨h8, h9⟩ := h5 t ht0
    have h10 : g ∈ Icc 0 (max k 1) :=
      collarHeight_mem ⟨(hpos 0).le, h3 0 le_rfl⟩ ⟨(hpos t).le, h3 t ht0⟩
    refine ⟨(hpos t).trans_le h8, h10.2.trans hR1, fun h11 => ?_, fun _ => h8, fun B hB => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h8 (by positivity))
      rw [show h t = _ from h1 t (by linarith), ← mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hR2 (Real.exp_pos _).le)
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h12 : -2 ≤ -2 * t / μ := by
        rw [le_div_iff₀ hμ]
        linarith
      linarith
    · rw [collarWeight, abs_mul, abs_of_nonneg hB, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((h7 t ⟨ht0, ht⟩).trans ?_) hB
      refine mul_le_mul ?_ h8 (hpos t).le (by positivity)
      exact (mul_le_mul_of_nonneg_right hR3 hμ.le).trans (le_add_of_nonneg_right (le_max_right _ _))

/-- In strips of bounded height the lengths are comparable. -/
theorem norm_le_mul_stripNorm {R g : ℝ} (hR : 1 ≤ R) (hg : g ≤ R) (hg1 : 1 ≤ R * g) (u : ℂ) :
    ‖u‖ ≤ R * stripNorm g (u, 0) ∧ stripNorm g (u, 0) ≤ 2 * R * ‖u‖ := by
  have h0 : 0 < g := pos_of_mul_pos_right (one_pos.trans_le hg1) (by linarith)
  have h1 : √g ≤ R := (Real.sqrt_le_left (by linarith)).2 (hg.trans (le_self_pow₀ hR two_ne_zero))
  have h2 : 1 ≤ R * √g := by
    refine (Real.one_le_sqrt.2 (hg1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ hR two_ne_zero)
      h0.le))).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith)]
  have h3 : 0 < √g := Real.sqrt_pos.2 h0
  have h4 : 1 ≤ R * (1 / √g) := by
    rw [mul_one_div, one_le_div h3]
    exact h1
  have h5 : 1 / √g ≤ R := (div_le_iff₀ h3).2 h2
  simp only [stripNorm, abs_zero, add_zero]
  constructor
  · refine (norm_le_abs_re_add_abs_im u).trans ?_
    rw [mul_add, ← mul_assoc, ← mul_one_div, mul_comm |u.im|, ← mul_assoc]
    exact add_le_add (le_mul_of_one_le_left (abs_nonneg _) h2)
      (le_mul_of_one_le_left (abs_nonneg _) h4)
  · rw [← mul_one_div, mul_comm |u.im|]
    have h6 := mul_le_mul h1 (abs_re_le_norm u) (abs_nonneg _) (by linarith)
    have h7 := mul_le_mul h5 (abs_im_le_norm u) (abs_nonneg _) (by linarith)
    linarith

/-- **The quarter turn behind the pages**, in strips. -/
theorem IsSqueeze.exists_stripTurn_le (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (hw : 0 < w)
    (hδ : 0 < δ) {d : ℝ} (hd : 2 < d) (H : Handle w d) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ μ in 𝓝[>] 0, ∀ D, IsNeck H μ D ν →
      let h := neckHeight H.stretch μ D
      ∀ t ≤ D, ∀ z : ℂ, |z.im| ≤ δ / 2 →
        let g := collarHeight μ h t
        let ν' (z : ℂ) := stripTurn μ ν h (z, t)
        (|(ν' z).re| ≤ R ∧ (ν' z).im ≤ R * g ∧ g ≤ R * (ν' z).im) ∧
          ∀ (u : ℂ) (n : ℤ), |u.re| ≤ w / 2 → |(z + u).im| ≤ δ / 2 →
            |(ν' (z + u + n * w) - ν' z).re| ≤ R * stripNorm g (u, 0) ∧
              |(ν' (z + u + n * w) - ν' z).im| ≤ R * stripNorm g (u, 0) * g := by
  obtain ⟨R₁, hR₁, h1⟩ := hν.exists_collarHeight_le hδ hd H
  obtain ⟨R₂, hR₂, h2⟩ := hν.exists_norm_le hP hw hδ
  have hR12 : R₂ * R₁ ≤ R₂ * R₁ ^ 2 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hR₁ two_ne_zero) (by linarith)
  have hR2 : R₂ ≤ R₂ * R₁ := le_mul_of_one_le_right (by linarith) hR₁
  refine ⟨R₂ * R₁ ^ 2, hR₂.trans (hR2.trans hR12), ?_⟩
  filter_upwards [h1, self_mem_nhdsWithin] with μ h1 hμ D hN
  replace hμ : 0 < μ := hμ
  intro h t ht z hz g ν'
  obtain ⟨hg, hg1, hg2, -, -⟩ := h1 D hN t ht
  change 0 < g at hg
  rcases lt_or_ge t μ with h3 | h3
  · have h4 (x : ℂ) : ν' x = ν (x, t / μ) := if_pos h3
    have h5 : t / μ ≤ 1 := (div_le_one hμ).2 h3.le
    obtain ⟨h6, h7, h8⟩ := h2 _ h5 z hz
    rw [← h4] at h6 h7
    have h9 : 1 ≤ R₁ * g := hg2 h3.le
    have h10 : R₂ * R₁ * g ≤ R₂ * R₁ ^ 2 * g := mul_le_mul_of_nonneg_right hR12 hg.le
    have hR0 : 0 < R₂ := by linarith
    refine ⟨⟨(abs_re_le_norm _).trans (h6.trans (hR2.trans hR12)), ?_, ?_⟩, fun u n hu hzu => ?_⟩
    · have h11 := (le_abs_self _).trans ((abs_im_le_norm _).trans h6)
      have h12 := mul_le_mul_of_nonneg_left h9 hR0.le
      linarith
    · have h11 : 0 < (ν' z).im := pos_of_mul_pos_right (one_pos.trans_le h7) hR0.le
      have h12 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ R₁)
      have h13 := mul_le_mul_of_nonneg_right hR12 h11.le
      linarith
    · have h11 : Function.Periodic (fun z : ℂ => ν (z, t / μ)) w := fun z => hν.add_period z _
      have h12 : ν' (z + u + n * w) = ν (z + u, t / μ) := (h4 _).trans (h11.int_mul n _)
      have h13 := h8 u (hu.trans (half_le_self hw.le)) hzu
      rw [← h12, ← h4] at h13
      have h14 := h13.trans
        (mul_le_mul_of_nonneg_left (norm_le_mul_stripNorm hR₁ hg1 h9 u).1 hR0.le)
      have h15 : 0 ≤ R₂ * R₁ * stripNorm g (u, 0) := (norm_nonneg _).trans (h14.trans_eq (by ring))
      constructor
      · refine (abs_re_le_norm _).trans (h14.trans ?_)
        have h16 := mul_le_mul_of_nonneg_left hR₁ h15
        linarith
      · refine (abs_im_le_norm _).trans (h14.trans ?_)
        have h16 := mul_le_mul_of_nonneg_left h9 h15
        linarith
  · have h4 (x : ℂ) : ν' x = g * I := by
      rw [show g = h t from collarHeight_eq hμ (by linarith)]
      exact if_neg (not_lt.2 h3)
    have hR : 1 ≤ R₂ * R₁ ^ 2 := hR₂.trans (hR2.trans hR12)
    have h5 : g ≤ R₂ * R₁ ^ 2 * g := le_mul_of_one_le_left hg.le hR
    refine ⟨⟨?_, ?_, ?_⟩, fun u n _ _ => ?_⟩
    · simpa [h4] using zero_le_one.trans hR
    · simpa [h4] using h5
    · simpa [h4] using h5
    · have h6 : 0 ≤ R₂ * R₁ ^ 2 * stripNorm g (u, 0) := by
        unfold stripNorm
        positivity
      rw [h4, h4, sub_self, zero_re, zero_im, abs_zero]
      exact ⟨h6, mul_nonneg h6 hg.le⟩

/-- **The guide in the page**: the curve is the disc, and the lines are not turned. -/
theorem IsSqueeze.edgeGuide_of_lt (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z))
    {σ κ ℓ μ d D s t : ℝ} {C : ℕ → ℝ} {f : ℝ × ℝ → ℂ} {h : ℝ → ℝ} (hσ : σ = 1 ∨ σ = -1) (hκ : 0 < κ)
    (hf : IsEdge σ κ ℓ C ν f) (hμ : 0 < μ) (h0 : μ - ℓ < t) (h1 : t < μ / 16)
    (h2 : |C 1| * (μ - t) < δ) :
    let E := edgeGuide w σ μ d D ν h f
    ContDiffAt ℝ ∞ E.curve (s, t) ∧ |(E.curve (s, t)).im| ≤ |C 1| * (μ - t) ∧
      (∀ a, ‖fderiv ℝ E.curve (s, t) a‖ ≤ |C 1| * ‖a‖) ∧ E.vector =ᶠ[𝓝 (s, t)] fun _ => (0, 1) := by
  intro E
  have h3 : E.curve =ᶠ[𝓝 (s, t)] fun y => f (y.1, μ - y.2) :=
    (continuous_snd.continuousAt.eventually_lt continuousAt_const h1).mono
      fun y hy => edgeCurve_eq_of_le hμ hy.le
  have h4 : μ - t ∈ Ioo (-ℓ) ℓ := ⟨by linarith, by linarith⟩
  have h5 : ContDiffAt ℝ ∞ f (s, μ - t) :=
    hf.contDiffOn.contDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, h4⟩)
  have h6 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (y.1, μ - y.2)) (s, t) := by fun_prop
  have h7 (x : ℝ × ℝ) (hx : μ - x.2 ∈ Ioo (-ℓ) ℓ) (hx1 : 0 < μ - x.2) :
      |(f (x.1, μ - x.2)).im| ≤ |C 1| * (μ - x.2) := by
    have h8 := hf.abs_im_le hκ x.1 hx
    rwa [abs_of_pos hx1] at h8
  refine ⟨(h5.comp (s, t) h6).congr_of_eventuallyEq h3, ?_, fun a => ?_, ?_⟩
  · rw [h3.eq_of_nhds]
    exact h7 (s, t) h4 (by linarith)
  · have h8 := ((h5.differentiableAt (by simp)).hasFDerivAt.comp (s, t) (hasFDerivAt_fst.prodMk
      (hasFDerivAt_snd.const_sub μ))).congr_of_eventuallyEq h3
    have h9 : fderiv ℝ E.curve (s, t) a = fderiv ℝ f (s, μ - t) (a.1, -a.2) := by
      rw [h8.fderiv]
      rfl
    have h10 : ‖fderiv ℝ f (s, μ - t)‖ ≤ |C 1| := by
      rw [← norm_iteratedFDeriv_one]
      refine (hf.norm_iteratedFDeriv_le 0 s _ h4).trans ((mul_le_mul_of_nonneg_right
        (le_abs_self _) (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _) ?_))
      exact Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg s])
    rw [h9]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h10 _).trans_eq ?_
    rw [Prod.norm_mk, norm_neg, Prod.norm_def]
  · have h8 : ∀ᶠ x : ℝ × ℝ in 𝓝 (s, t), (μ - ℓ < x.2 ∧ x.2 < μ / 16) ∧ |C 1| * (μ - x.2) < δ :=
      ((continuousAt_const.eventually_lt continuousAt_snd h0).and
        (continuousAt_snd.eventually_lt continuousAt_const h1)).and
          (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const h2)
    filter_upwards [h8] with x hx
    have h9 := h7 x ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩ (by linarith [hx.1.2])
    obtain ⟨-, h10, h11⟩ := hν.fderiv_edgeGuide_curve (w := w) (d := d) (D := D) (h := h) hP hf hμ
      hx.1.1 hx.1.2 (h9.trans_lt hx.2)
    refine Guide.vector_eq ?_ h10 h11
    show σ ^ 2 = 1
    rcases hσ with rfl | rfl <;> norm_num

end SeibergWitten.HeegaardPlug

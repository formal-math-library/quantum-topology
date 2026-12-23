/-
The joined band and the puncture ball around the joint.
-/
import Canon.Lemmas.Skein.RogerYang.Poisson.Join
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Strand

/-!
# The joined band in the ball of the chart

The heights of the joined band keep it apart from itself, and the ball of the chart around the
puncture cuts the two bands in the standard strands and the joined band in the resolution.

## Main statements

* `Skein.RogerYang.Poisson.isHeights_joinHeight`: the joined band has heights.
* `Skein.RogerYang.Poisson.inter_chartBall`, `image_joinBand_eq`: the sets in and outside the ball.
-/

open scoped Manifold ContDiff Topology
open Set Filter Skein.RogerYang.Merge Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Poisson

/-- Along a band the derivative in the second direction is that of the slice. -/
theorem hasDerivWithinAt_slice {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g bandRect) {t s : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun s => g (t, s)) (fderivWithin ℝ g bandRect (t, s) (0, 1)) (Icc (-1) 1) s :=
  ((hg.differentiableOn (by simp)) (t, s) ⟨ht, hs⟩).hasFDerivWithinAt.comp_hasDerivWithinAt s
    ((hasDerivWithinAt_const s _ t).prodMk (hasDerivWithinAt_id s _)) fun _ hx => ⟨ht, hx⟩

variable {Sbar : Type*} [TopologicalSpace Sbar] {χ : OpenPartialHomeomorph Sbar ℂ}
  {ζ : ℂ} {k : Fin 2 → ℝ → Sbar} {δ η c e : ℝ} {G : Fin 2 → ℝ × ℝ → ℝ} {h : ℝ → ℝ} {lo hi : ℝ}

/-- The distance from the middle is a parameter of the bands. -/
theorem abs_two_mul_sub_one_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |2 * t - 1| ∈ Icc (0 : ℝ) 1 :=
  ⟨abs_nonneg _, abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩

/-- **The joined band has heights.** -/
theorem isHeights_joinHeight (hg : IsGermPair χ ζ k δ) (hf : IsFar χ ζ k δ η G lo hi)
    (hc : 0 < c) (hcη : 3 * c ≤ η) (he : |e| = 1) (hl : IsLevelled G δ h lo hi)
    (hG : IsHeights k G) :
    IsHeights (fun _ : Fin 1 => joinCurve χ ζ c e k) fun _ => joinHeight c h G := by
  have hδ := hf.le
  have hh : ∀ c' : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => h (resHeight (c' * (2 * q.1 - 1)) + q.2 / 4) :=
    fun c' => hl.contDiff.comp ((contDiff_resHeight.comp (by fun_prop)).add
      (contDiff_snd.div_const 4))
  have hsm : ContDiffOn ℝ ∞ (joinHeight c h G) bandRect := by
    intro q hq
    rcases lt_or_ge |2 * q.1 - 1| δ with h1 | h1
    · refine (hh c⁻¹).contDiffWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((isOpen_lt (by fun_prop :
          Continuous fun x : ℝ × ℝ => |2 * x.1 - 1|) continuous_const).mem_nhds h1)] with x hx hx'
        rw [(joinHeight_inner hc hl (le_of_lt hx') hx.2).1, inv_mul_eq_div]
      · rw [(joinHeight_inner hc hl h1.le hq.2).1, inv_mul_eq_div]
    · have h2c : 2 * c < |2 * q.1 - 1| := by linarith [hf.pos]
      have key : ∀ (j : Fin 2) (σ : ℝ), 0 < σ * (2 * q.1 - 1) →
          (∀ x : ℝ × ℝ, 0 < σ * (2 * x.1 - 1) →
            |2 * x.1 - 1| = σ * (2 * x.1 - 1) ∧ joinIndex x.1 = j) →
          ContDiffWithinAt ℝ ∞ (joinHeight c h G) bandRect q := by
        intro j σ hσ hside
        have hU : {x : ℝ × ℝ | 2 * c < |2 * x.1 - 1| ∧ 0 < σ * (2 * x.1 - 1)} ∈ 𝓝 q :=
          inter_mem ((isOpen_lt (f := fun _ : ℝ × ℝ => 2 * c)
              (g := fun x : ℝ × ℝ => |2 * x.1 - 1|) continuous_const (by fun_prop)).mem_nhds h2c)
            ((isOpen_lt (f := fun _ : ℝ × ℝ => (0 : ℝ))
              (g := fun x : ℝ × ℝ => σ * (2 * x.1 - 1)) continuous_const (by fun_prop)).mem_nhds hσ)
        have heq : ∀ x : ℝ × ℝ, 2 * c < |2 * x.1 - 1| → 0 < σ * (2 * x.1 - 1) →
            joinHeight c h G x = G j (σ * (2 * x.1 - 1), x.2) := fun x hx hx' => by
          obtain ⟨e1, e2⟩ := hside x hx'
          rw [← e1, ← e2]
          exact (join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h) (G := G) hc
            hx.le).2 x.2
        refine ContDiffWithinAt.congr_of_eventuallyEq
          (f := fun x : ℝ × ℝ => G j (σ * (2 * x.1 - 1), x.2)) ?_ ?_ (heq q h2c hσ)
        · have hmaps : MapsTo (fun x : ℝ × ℝ => ((σ * (2 * x.1 - 1), x.2) : ℝ × ℝ))
              (bandRect ∩ {x | 0 < σ * (2 * x.1 - 1)}) bandRect := fun x hx => by
            refine ⟨?_, hx.1.2⟩
            change σ * (2 * x.1 - 1) ∈ Icc (0 : ℝ) 1
            rw [← (hside x hx.2).1]
            exact abs_two_mul_sub_one_mem hx.1.1
          refine ((((hG.contDiffOn j) _ (hmaps ⟨hq, hσ⟩)).comp q
            (ContDiff.contDiffWithinAt (by fun_prop)) hmaps).mono_of_mem_nhdsWithin
              (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
                ((isOpen_lt (f := fun _ : ℝ × ℝ => (0 : ℝ))
                  (g := fun x : ℝ × ℝ => σ * (2 * x.1 - 1)) continuous_const
                  (by fun_prop)).mem_nhds hσ))))
        · filter_upwards [nhdsWithin_le_nhds hU] with x hx using heq x hx.1 hx.2
      rcases le_abs.1 h1 with h3 | h3
      · exact key 1 1 (by linarith [hg.pos]) fun x hx => ⟨by rw [abs_of_pos (by linarith), one_mul],
          by simp [joinIndex, show ¬(2 * x.1 - 1 < 0) by linarith]⟩
      · exact key 0 (-1) (by linarith [hg.pos]) fun x hx =>
          ⟨by rw [abs_of_neg (by linarith), neg_one_mul],
            by simp [joinIndex, show 2 * x.1 - 1 < 0 by linarith]⟩
  refine ⟨fun _ => hsm, fun _ q hq => ?_, fun j j' t ht t' ht' heq hne => ?_⟩
  · obtain ⟨t, s⟩ := q
    obtain ⟨ht, hs⟩ := hq
    have hd := hasDerivWithinAt_slice hsm ht hs
    have hu := uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) s hs
    rcases le_or_gt |2 * t - 1| δ with h1 | h1
    · have he' : HasDerivAt (fun s => h (resHeight ((2 * t - 1) / c) + s / 4))
          (deriv h (resHeight ((2 * t - 1) / c) + s / 4) * (1 / 4)) s :=
        ((hl.contDiff.differentiable (by simp) _).hasDerivAt).comp s
          (((hasDerivAt_id s).div_const 4).const_add _)
      rw [hu.eq_deriv _ hd (he'.hasDerivWithinAt.congr
        (fun x hx => (joinHeight_inner hc hl h1 hx).1) (joinHeight_inner hc hl h1 hs).1)]
      exact mul_pos (hl.deriv_pos _) (by norm_num)
    · have e2 := (join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h) (G := G) hc
        (t := t) (by linarith [hf.pos])).2
      have ht2 := abs_two_mul_sub_one_mem ht
      rw [hu.eq_deriv _ hd ((hasDerivWithinAt_slice (hG.contDiffOn _) ht2 hs).congr
        (fun x _ => e2 x) (e2 s))]
      exact hG.deriv_pos _ _ ⟨ht2, hs⟩
  · have hz : ∀ x : ℝ, |2 * x - 1| ≤ η → |2 * x - 1| ≤ δ := fun x hx => hx.trans hδ
    have he2 : ∀ x : ℝ, η < |2 * x - 1| → joinCurve χ ζ c e k x = k (joinIndex x) |2 * x - 1| ∧
        ∀ s, joinHeight c h G (x, s) = G (joinIndex x) (|2 * x - 1|, s) := fun x hx =>
      join_outer_index hc (by linarith)
    have hne' : t ≠ t' := fun h => hne (Prod.ext (Subsingleton.elim _ _) h)
    rcases join_double_point hg hf hc hcη he ht ht' hne' heq with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [(he2 t h1).2, (he2 t' h2).2, (he2 t h1).2, (he2 t' h2).2]
      exact hG.separated _ _ _ (abs_two_mul_sub_one_mem ht) _ (abs_two_mul_sub_one_mem ht')
        ((he2 t h1).1.symm.trans (heq.trans (he2 t' h2).1)) h3
    · have hp := joinHeight_inner hc hl (hz t h1) (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      have hm := joinHeight_inner hc hl (hz t h1) (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      rw [(he2 t' h2).2, (he2 t' h2).2]
      rcases h3 with h3 | h3
      · exact Or.inr (h3.trans_le hm.2.1)
      · exact Or.inl (hp.2.2.trans_lt h3)
    · have hp := joinHeight_inner hc hl (hz t' h1) (show (1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      have hm := joinHeight_inner hc hl (hz t' h1) (show (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)
      rw [(he2 t h2).2, (he2 t h2).2]
      rcases h3 with h3 | h3
      · exact Or.inl (h3.trans_le hm.2.1)
      · exact Or.inr (hp.2.2.trans_lt h3)

/-- A point of the standard ball over a point of the chart. -/
theorem chartBall_of_mem {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    chartBall χ ζ c h p = (χ.symm (ζ * ⟨c * p 0, c * p 1⟩), h (p 2)) := by
  rw [chartBall, boxPoint_of_mem hp]

section Ball

variable (hg : IsGermPair χ ζ k δ) (hf : IsFar χ ζ k δ η G lo hi) (hc : 0 < c) (hcη : 3 * c ≤ η)
  (hl : IsLevelled G δ h lo hi) (hG : IsHeights k G)

include hg hf hc hcη hl hG in
/-- The two bands lie in the ball exactly on their germs up to `3 c`, and there they are the
standard strands. -/
theorem heightBand_mem_chartBall {j : Fin 2} {q : ℝ × ℝ} (hq : q ∈ bandRect) :
    (heightBand (k j) (G j) q ∈ chartBall χ ζ c h '' standardBall → q.1 ≤ 3 * c) ∧
      (q.1 ≤ 3 * c → ∃ p ∈ punctureStrands ∩ standardBall,
        chartBall χ ζ c h p = heightBand (k j) (G j) q) := by
  obtain ⟨t, s⟩ := q
  obtain ⟨ht, hs⟩ := hq
  have hδ := hf.le
  constructor
  · rintro ⟨p, hp, hpe⟩
    rw [chartBall_of_mem hp] at hpe
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 hpe
    have hn : ‖ζ * (⟨c * p 0, c * p 1⟩ : ℂ)‖ ≤ 4 * η * ‖ζ‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
        (norm_nonneg _)
      simp only [abs_mul, abs_of_pos hc]
      nlinarith [hp 0, hp 1]
    rcases lt_or_ge t δ with h1 | h1
    · have hz : ((t : ℂ) * germDir ζ j) ∈ χ.target := hg.ball _ (by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
          show ‖germDir ζ j‖ = ‖ζ‖ by unfold germDir; split_ifs <;> simp]
        exact mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
      have h2 := χ.symm.injOn (hg.ball _ (hn.trans (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)))) hz (e1.trans (hg.apply_eq j t ⟨ht.1, h1.le⟩))
      have hp0 := abs_le.1 (hp 0)
      change t ≤ 3 * c
      fin_cases j <;> simp [germDir, mul_comm (t : ℂ), hg.ne_zero] at h2
      · rw [← mul_neg, mul_eq_mul_left_iff, or_iff_left hg.ne_zero] at h2
        have h3 : c * p 0 = -t := by simpa using congrArg Complex.re h2
        nlinarith [mul_le_mul_of_nonneg_left hp0.1 hc.le]
      · have h3 : c * p 0 = t := by simpa using congrArg Complex.re h2
        nlinarith [mul_le_mul_of_nonneg_left hp0.2 hc.le]
    · exfalso
      have hm := hl.mem (p 2) (abs_le.1 (hp 2))
      have hle := hG.le_of_mem j ht hs
      have e3 : G j (t, s) = h (p 2) := e2.symm
      rcases hf.avoid j t ⟨h1, ht.2⟩ _ hn e1.symm with h2 | h2 <;> linarith [hm.1, hm.2]
  · intro h1
    replace h1 : t ≤ 3 * c := h1
    have h2 : t ∈ Icc (0 : ℝ) δ := ⟨ht.1, by linarith⟩
    have hx : t / c ∈ Icc (0 : ℝ) 3 := ⟨div_nonneg ht.1 hc.le, (div_le_iff₀ hc).2 h1⟩
    have hbl : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ y ∈ Icc (-2 : ℝ) 2,
        (!₂[x, 0, y] : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun x hx y hy i => by
      fin_cases i <;> simp [abs_le] <;> constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hs' : |s / 4| ≤ 1 / 4 := by
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    fin_cases j
    · have hmem := hbl (-(t / c)) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (1 + s / 4)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨_, ⟨Or.inl ⟨by simp, by simpa using hx.1, by simpa using hs'⟩, hmem⟩, ?_⟩
      rw [chartBall_of_mem hmem]
      refine Prod.ext ?_ (by simpa [heightBand] using (hl.upper t h2 s hs).symm)
      simp only [heightBand, Fin.zero_eta]
      rw [hg.apply_eq 0 t h2]
      congr 1
      apply Complex.ext <;> simp [germDir, mul_div_cancel₀ t hc.ne', mul_comm]
    · have hmem := hbl (t / c) ⟨by linarith [hx.1], hx.2⟩ (-1 + s / 4)
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨_, ⟨Or.inr ⟨by simp, by simpa using hx.1, by simpa using hs'⟩, hmem⟩, ?_⟩
      rw [chartBall_of_mem hmem]
      refine Prod.ext ?_ (by simpa [heightBand] using (hl.lower t h2 s hs).symm)
      simp only [heightBand, Fin.mk_one]
      rw [hg.apply_eq 1 t h2]
      congr 1
      apply Complex.ext <;> simp [germDir, mul_div_cancel₀ t hc.ne', mul_comm]

include hg hf hc hcη hl hG in
/-- **The ball cuts the two bands in the standard strands.** -/
theorem inter_chartBall :
    bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
        (fun j => heightBand (k j) (G j)) ∩ chartBall χ ζ c h '' standardBall =
      chartBall χ ζ c h '' (punctureStrands ∩ standardBall) := by
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx | hx, hb⟩
    · simp [bandSet] at hx
    obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
    obtain ⟨h1, h2⟩ := heightBand_mem_chartBall hg hf hc hcη hl hG (j := j) hq
    obtain ⟨p, hp, hpe⟩ := h2 (h1 hb)
    exact ⟨p, hp, hpe⟩
  · rintro _ ⟨p, ⟨hp, hpb⟩, rfl⟩
    refine ⟨Or.inr ?_, mem_image_of_mem _ hpb⟩
    have h0 := abs_le.1 (hpb 0)
    have hcδ : 3 * c ≤ δ := hcη.trans hf.le
    rcases hp with ⟨hy, hx, hz⟩ | ⟨hy, hx, hz⟩
    · have hs : 4 * (p 2 - 1) ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [abs_le.1 hz]
      have ht : -(c * p 0) ∈ Icc (0 : ℝ) δ := ⟨by nlinarith, by nlinarith⟩
      refine mem_iUnion.2 ⟨0, (-(c * p 0), 4 * (p 2 - 1)),
        ⟨⟨ht.1, ht.2.trans (hg.le_half.trans (by norm_num))⟩, hs⟩, ?_⟩
      rw [chartBall_of_mem hpb]
      refine Prod.ext ?_ ?_
      · simp only [heightBand]
        rw [hg.apply_eq 0 _ ht]
        congr 1
        apply Complex.ext <;> simp [germDir, hy, mul_comm]
      · simp only [heightBand]
        rw [hl.upper _ ht _ hs]
        congr 1
        ring
    · have hs : 4 * (p 2 + 1) ∈ Icc (-1 : ℝ) 1 := by constructor <;> linarith [abs_le.1 hz]
      have ht : c * p 0 ∈ Icc (0 : ℝ) δ := ⟨by nlinarith, by nlinarith⟩
      refine mem_iUnion.2 ⟨1, (c * p 0, 4 * (p 2 + 1)),
        ⟨⟨ht.1, ht.2.trans (hg.le_half.trans (by norm_num))⟩, hs⟩, ?_⟩
      rw [chartBall_of_mem hpb]
      refine Prod.ext ?_ ?_
      · simp only [heightBand]
        rw [hg.apply_eq 1 _ ht]
        congr 1
        apply Complex.ext <;> simp [germDir, hy, mul_comm]
      · simp only [heightBand]
        rw [hl.lower _ ht _ hs]
        congr 1
        ring

include hg hf hc hcη hl hG in
/-- **The joined band is the link outside the ball and the resolution inside.** -/
theorem image_joinBand_eq (he : |e| = 1) :
    heightBand (joinCurve χ ζ c e k) (joinHeight c h G) '' bandRect =
      bandSystemSet (fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ))
          (fun j => heightBand (k j) (G j)) \ chartBall χ ζ c h '' standardBall ∪
        chartBall χ ζ c h '' (punctureResolution e ∩ standardBall) := by
  have hcδ : 3 * c ≤ δ := hcη.trans hf.le
  rw [punctureResolution_inter_standardBall he]
  have hin : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      chartBall χ ζ c h (resBand e (x, s)) =
        heightBand (joinCurve χ ζ c e k) (joinHeight c h G) ((c * x + 1) / 2, s) := by
    intro x hx s hs
    have e0 : 2 * ((c * x + 1) / 2) - 1 = c * x := by ring
    have ha : |2 * ((c * x + 1) / 2) - 1| ≤ δ := by
      rw [e0, abs_mul, abs_of_pos hc]
      nlinarith [abs_le.2 hx]
    rw [chartBall_of_mem (resBand_mem_standardBall he ⟨hx, hs⟩)]
    refine Prod.ext ?_ ?_
    · simp only [heightBand]
      rw [(joinCurve_inner hg hf hc hcη he ha).2, joinZ, e0, mul_div_cancel_left₀ _ hc.ne']
      simp [resBand, mul_left_comm]
    · simp only [heightBand]
      rw [(joinHeight_inner hc hl ha hs).1, e0, mul_div_cancel_left₀ _ hc.ne']
      simp [resBand]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    rcases le_or_gt |2 * t - 1| (3 * c) with h1 | h1
    · refine Or.inr ?_
      have hx : (2 * t - 1) / c ∈ Icc (-3 : ℝ) 3 := by
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hc, div_le_iff₀ hc]
        exact h1
      refine ⟨_, mem_image_of_mem _ (⟨hx, hs⟩ : ((2 * t - 1) / c, s) ∈ _ ×ˢ _), ?_⟩
      rw [hin _ hx s hs, mul_div_cancel₀ _ hc.ne']
      norm_num
    · refine Or.inl ?_
      obtain ⟨e1, e2⟩ := join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h) (G := G) hc
        (t := t) (by linarith)
      have hq : ((|2 * t - 1|, s) : ℝ × ℝ) ∈ bandRect := ⟨abs_two_mul_sub_one_mem ht, hs⟩
      rw [show heightBand (joinCurve χ ζ c e k) (joinHeight c h G) (t, s) =
        heightBand (k (joinIndex t)) (G (joinIndex t)) (|2 * t - 1|, s) from Prod.ext e1 (e2 s)]
      exact ⟨Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hq⟩), fun hb =>
        h1.not_ge ((heightBand_mem_chartBall hg hf hc hcη hl hG hq).1 hb)⟩
  · rintro _ (⟨hx | hx, hn⟩ | ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩)
    · simp [bandSet] at hx
    · obtain ⟨j, ⟨t, s⟩, ⟨ht, hs⟩, rfl⟩ := mem_iUnion.1 hx
      have h1 : 3 * c < t := by
        by_contra hle
        obtain ⟨p, hp, hpe⟩ :=
          (heightBand_mem_chartBall hg hf hc hcη hl hG (j := j) (q := (t, s)) ⟨ht, hs⟩).2
            (not_lt.1 hle)
        exact hn ⟨p, hp.2, hpe⟩
      obtain ⟨x, hx, hj, hxt⟩ : ∃ x ∈ Icc (0 : ℝ) 1, joinIndex x = j ∧ |2 * x - 1| = t := by
        fin_cases j
        · refine ⟨(1 - t) / 2, ⟨by linarith [ht.2], by linarith⟩, ?_, ?_⟩
          · simp [joinIndex, show 2 * ((1 - t) / 2) - 1 < 0 by linarith]
          · rw [abs_of_neg (by linarith)]
            ring
        · refine ⟨(1 + t) / 2, ⟨by linarith, by linarith [ht.2]⟩, ?_, ?_⟩
          · simp [joinIndex, show ¬(2 * ((1 + t) / 2) - 1 < 0) by linarith]
          · rw [abs_of_pos (by linarith)]
            ring
      obtain ⟨e1, e2⟩ := join_outer_index (χ := χ) (ζ := ζ) (e := e) (k := k) (h := h) (G := G) hc
        (t := x) (by linarith)
      refine ⟨(x, s), ⟨hx, hs⟩, Prod.ext ?_ ?_⟩
      · simp only [heightBand, e1, hj, hxt]
      · simp only [heightBand, e2, hj, hxt]
    · refine ⟨((c * x + 1) / 2, s), ⟨⟨?_, ?_⟩, hs⟩, (hin x hx s hs).symm⟩
      · nlinarith [hx.1, hg.le_half]
      · nlinarith [hx.2, hg.le_half]

end Ball

end Skein.RogerYang.Poisson

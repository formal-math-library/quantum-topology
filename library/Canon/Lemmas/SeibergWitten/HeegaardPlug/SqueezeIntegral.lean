/-
The integral of the quarter turn behind the pages.
-/
import Canon.Lemmas.Analysis.DerivBound
import Canon.Lemmas.Analysis.DerivBound.At
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckHeight

/-!
# The integral of the quarter turn

A curve that begins at the edge of a holomorphic disc is continued behind the pages so that the
lines have to turn in the direction of the edge only. It is given by the integral of the number to
which the quarter turn takes `1`, from a time to the end of the neck. This is the integral over all
later times, up to an error of order two in the size of the handle.

## Main results

* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_derivBoundAt_integral`: the derivatives of the
  integral over all later times are bounded.
* `SeibergWitten.HeegaardPlug.IsSqueeze.exists_integral_stripTurn_eq`: the integral to the end.
-/

open Complex Filter Manifold MeasureTheory Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w δ d : ℝ} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {P : ℂ → S}
  {ν : ℂ × ℝ → ℂ}

/-- The quarter turn on the edge is smooth. -/
theorem IsSqueeze.contDiff_ofReal (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => ν (p.1, p.2) := by
  have hO : IsOpen ({z : ℂ | |z.im| < δ} ×ˢ (univ : Set ℝ)) :=
    (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).prod isOpen_univ
  rw [contDiff_iff_contDiffAt]
  intro p
  exact (hν.contDiffOn.contDiffAt (x := ((p.1 : ℂ), p.2))
    (hO.mem_nhds ⟨by simpa using hδ, mem_univ _⟩)).comp p
    ((ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)

/-- The quarter turn is integrable. -/
theorem IsSqueeze.integrableOn (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (x a : ℝ) :
    IntegrableOn (fun t => ν (x, t)) (Ioi a) := by
  obtain ⟨k, -, hk⟩ := hν.exists_eq_exp
  have h1 : IntegrableOn (fun t => ν (x, t)) (Ioi 1) := by
    have h2 : IntegrableOn (fun t : ℝ => (k * Real.exp (-2 * t) * I : ℂ)) (Ioi 1) :=
      (((integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 1).ofReal).const_mul (k : ℂ)).mul_const I
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
    exact (hk x t (by simpa using hδ) (le_of_lt ht)).symm
  have h3 : Continuous fun t : ℝ => ν (x, t) :=
    (hν.contDiff_ofReal hδ).continuous.comp (Continuous.prodMk_right x)
  have h4 := ((h3.integrableOn_Icc (μ := volume) (a := a) (b := 1)).union h1)
  refine h4.mono_set fun t ht => ?_
  rcases le_or_gt t 1 with h | h
  · exact .inl ⟨le_of_lt ht, h⟩
  · exact .inr h

/-- The integral of the quarter turn, as one over the unit interval. -/
private theorem integral_eq_smul (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (x τ : ℝ) :
    ∫ t in Ioi τ, ν (x, t) = (1 - τ) • (∫ t in (0 : ℝ)..1, ν (x, τ + (1 - τ) * t)) +
      ∫ t in Ioi (1 : ℝ), ν ((0 : ℝ), t) := by
  obtain ⟨k, -, hk⟩ := hν.exists_eq_exp
  rw [← intervalIntegral.integral_interval_add_Ioi (hν.integrableOn hδ x τ)
    (hν.integrableOn hδ x 1), intervalIntegral.smul_integral_comp_add_mul (fun t => ν (x, t)),
    mul_zero, add_zero, mul_one, add_sub_cancel]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hk x t (by simpa using hδ) (le_of_lt ht), hk _ t (by simpa using hδ) (le_of_lt ht)]

/-- **The integral of the quarter turn** from a time on has bounded derivatives. -/
theorem IsSqueeze.exists_derivBoundAt_integral (hν : IsSqueeze w δ P ν) (hw : 0 < w) (hδ : 0 < δ)
    (a b : ℝ) : ∃ B : ℕ → ℝ, ∀ x, ∀ τ ∈ Icc a b,
      DerivBoundAt B 1 (fun p : ℝ × ℝ => ∫ t in Ioi p.2, ν (p.1, t)) (x, τ) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => ∫ t in Ioi p.2, ν (p.1, t) := by
    rw [funext fun p : ℝ × ℝ => integral_eq_smul hν hδ p.1 p.2]
    have h2 : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => ν (p.1.1, p.1.2 + (1 - p.1.2) * p.2) :=
      (hν.contDiff_ofReal hδ).comp (f := fun p : (ℝ × ℝ) × ℝ =>
        (p.1.1, p.1.2 + (1 - p.1.2) * p.2)) (by fun_prop)
    exact ((contDiff_const.sub contDiff_snd).smul (contDiff_intervalIntegral_of_contDiff
      (ψ := fun (p : ℝ × ℝ) t => ν (p.1, p.2 + (1 - p.2) * t)) h2)).add contDiff_const
  have h3 (k : ℕ) : DerivBoundOn k (fun _ => 1) (fun p : ℝ × ℝ => ∫ t in Ioi p.2, ν (p.1, t))
      (univ ×ˢ Icc a b) := by
    refine DerivBoundOn.of_invariant isOpen_univ h1.contDiffOn
      ((isCompact_Icc (a := 0) (b := w)).prod (isCompact_Icc (a := a) (b := b))) (subset_univ _)
      fun p hp => ⟨(⌊p.1 / w⌋ * w, 0), ⟨⟨?_, ?_⟩, by simpa using hp.2⟩, fun y => ?_⟩
    · have := (le_div_iff₀ hw).1 (Int.floor_le (p.1 / w))
      simpa using this
    · have := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (p.1 / w))
      simp only [Prod.fst_sub]
      linarith
    · have h4 (t : ℝ) : Function.Periodic (fun z : ℂ => ν (z, t)) w := fun z => hν.add_period z t
      simp only [Prod.fst_add, Prod.snd_add, add_zero]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      have h5 := (h4 t).int_mul ⌊p.1 / w⌋ y.1
      push_cast
      exact h5
  choose B hB using fun k => (h3 k).exists_bound k le_rfl
  exact ⟨B, fun x τ hτ => ⟨h1.contDiffAt, fun k => hB k (x, τ) ⟨mem_univ _, hτ⟩⟩⟩

/-- At first the quarter turn does not change. -/
theorem IsSqueeze.eq_of_le (hν : IsSqueeze w δ P ν)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) {z : ℂ} {t : ℝ}
    (hz : |z.im| < δ) (ht : t ≤ 1 / 8) : ν (z, t) = ν (z, 0) :=
  hP z hz ((hν.mfderiv_apply z t hz ht).trans (hν.mfderiv_apply z 0 hz (by norm_num)).symm)

/-- The integral of the quarter turn at first. -/
theorem IsSqueeze.integral_Ioi_eq (hν : IsSqueeze w δ P ν) (hδ : 0 < δ)
    (hP : ∀ z : ℂ, |z.im| < δ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) (x : ℝ) {τ : ℝ}
    (hτ : τ ≤ 1 / 8) : ∫ t in Ioi τ, ν (x, t) = (1 - τ) * ν (x, 0) := by
  rw [← intervalIntegral.integral_interval_add_Ioi (hν.integrableOn hδ x τ)
    (hν.integrableOn hδ x 0), hν.integral_eq]
  have h1 : ∫ t in τ..0, ν (x, t) = ∫ _ in τ..0, ν (x, 0) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    refine hν.eq_of_le hP (by simpa using hδ) (ht.2.trans ?_)
    exact max_le hτ (by norm_num)
  rw [h1, intervalIntegral.integral_const, real_smul]
  push_cast
  ring

/-- **The integral of the quarter turn behind the pages**: the neck is negligible. -/
theorem IsSqueeze.exists_integral_stripTurn_eq (hν : IsSqueeze w δ P ν) (hδ : 0 < δ) (hd : 2 < d)
    (H : Handle w d) : ∃ K : ℝ, ∀ᶠ μ in 𝓝[>] 0, ∀ D, IsNeck H μ D ν →
      let c (t : ℝ) : ℝ := Real.smoothTransition (((D - t) / μ - 1) / (d - 2))
      ∃ e : ℝ, |e| ≤ K ∧ ∀ x τ : ℝ, τ ≤ 2 →
        c (μ * τ) = 1 ∧ ∫ t in μ * τ..D, c t * stripTurn μ ν (neckHeight H.stretch μ D) (x, t) =
          μ * (∫ t in Ioi τ, ν (x, t)) + μ ^ 2 * e * I := by
  obtain ⟨k, hk, hkν, h⟩ := hν.exists_neckHeight_eq hδ H
  obtain ⟨M, hM⟩ := H.exists_stretch_le (d + 1)
  refine ⟨(d + 2) * M ^ 2, ?_⟩
  filter_upwards [h (d + 3) 1 one_pos, hν.eventually_contDiffOn_stripTurn hδ H, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds one_pos)] with μ h1 h2 hμ hμ1 D hN
  replace hμ : 0 < μ := hμ
  obtain ⟨hD, h3, -⟩ := h1 D hN
  obtain ⟨h4, h5⟩ := h2 D hN
  intro c
  set h := neckHeight H.stretch μ D with hh
  set T := D - μ * (d + 1) with hT
  have hT2 : 2 * μ ≤ T := by rw [hT]; linarith
  have hc (t : ℝ) (ht : t ≤ T) : c t = 1 := by
    refine Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 ?_)
    rw [le_sub_iff_add_le, le_div_iff₀ hμ]
    linarith
  have hcc : Continuous c := Real.smoothTransition.continuous.comp (by fun_prop)
  have h6 (x : ℝ) : Continuous fun t => stripTurn μ ν h (x, t) := by
    refine (h4.continuousOn.comp_continuous (f := fun t : ℝ => ((x : ℂ), t)) (by fun_prop)
      fun t => ⟨by simpa using hδ, mem_univ _⟩)
  have h7 (x : ℝ) : Continuous fun t => (c t : ℂ) * stripTurn μ ν h (x, t) :=
    (continuous_ofReal.comp hcc).mul (h6 x)
  have h8 (t : ℝ) (ht : T ≤ t) : h t ≤ μ ^ 2 * M ^ 2 := by
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H.stretch_pos _).le (hM _ ?_) 2)
      (by positivity)
    rw [div_le_iff₀ hμ]
    linarith
  have hTD : T ≤ D := by
    rw [hT]
    have : 0 ≤ μ * (d + 1) := by positivity
    linarith
  have h9 (x : ℝ) : ∫ t in Ioi (T / μ), ν (x, t) = (h T / 2 : ℝ) * I := by
    have h10 : ∀ t ∈ Ioi (T / μ), ν (x, t) = (k * Real.exp (-2 * t) : ℝ) * I := fun t ht => by
      have h11 : 2 ≤ T / μ := (le_div_iff₀ hμ).2 hT2
      rw [hkν x t (by simpa using hδ) (by linarith [mem_Ioi.1 ht])]
      push_cast
      rfl
    rw [setIntegral_congr_fun measurableSet_Ioi h10, integral_mul_const, integral_complex_ofReal,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num), h3 T le_rfl]
    congr 2
    rw [neg_div_neg_eq, mul_div_assoc, mul_div_assoc]
  refine ⟨(∫ t in T..D, c t * h t) / μ ^ 2 - h T / (2 * μ), ?_, fun x τ hτ => ⟨hc _ ?_, ?_⟩⟩
  · have h10 : ‖∫ t in T..D, c t * h t‖ ≤ μ ^ 2 * M ^ 2 * |D - T| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
      rw [uIoc_of_le hTD] at ht
      have h11 : 0 < h t := neckHeight_pos H.stretch_pos hμ.ne' t
      rw [norm_mul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _),
        Real.norm_of_nonneg h11.le]
      exact (mul_le_of_le_one_left h11.le (Real.smoothTransition.le_one _)).trans (h8 t ht.1.le)
    have h12 : |D - T| = μ * (d + 1) := by
      rw [hT, sub_sub_cancel, abs_of_nonneg (by positivity)]
    have h13 : 0 < h T := neckHeight_pos H.stretch_pos hμ.ne' T
    have h14 : |(∫ t in T..D, c t * h t) / μ ^ 2| ≤ (d + 1) * M ^ 2 := by
      rw [abs_div, abs_of_nonneg (sq_nonneg μ), div_le_iff₀ (by positivity)]
      refine h10.trans ?_
      rw [h12]
      have : μ * ((d + 1) * M ^ 2 * μ ^ 2) ≤ 1 * ((d + 1) * M ^ 2 * μ ^ 2) :=
        mul_le_mul_of_nonneg_right hμ1.le (by positivity)
      linarith
    have h15 : |h T / (2 * μ)| ≤ M ^ 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      refine (h8 T le_rfl).trans ?_
      have : μ * (μ * M ^ 2) ≤ 2 * (μ * M ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    refine (abs_sub _ _).trans ?_
    linarith
  · exact (mul_le_mul_of_nonneg_left hτ hμ.le).trans (by linarith)
  · have h10 := intervalIntegral.integral_add_adjacent_intervals
      ((h7 x).intervalIntegrable (μ := volume) (μ * τ) T) ((h7 x).intervalIntegrable T D)
    have h11 : ∫ t in μ * τ..T, (c t : ℂ) * stripTurn μ ν h (x, t) =
        ∫ t in μ * τ..T, ν (x, t / μ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by nlinarith)] at ht
      simp only [hc t ht.2, ofReal_one, one_mul]
      exact (h5 (x, t) (by simpa using hδ)).2 ht.2
    have h12 : ∫ t in T..D, (c t : ℂ) * stripTurn μ ν h (x, t) =
        ∫ t in T..D, ((c t * h t : ℝ) : ℂ) * I := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hTD] at ht
      simp only [stripTurn, if_neg (show ¬t < μ by linarith [ht.1])]
      push_cast
      ring
    rw [← h10, h11, h12, intervalIntegral.integral_comp_div (fun t => ν (x, t)) hμ.ne',
      mul_div_cancel_left₀ _ hμ.ne', ← intervalIntegral.integral_Ioi_sub_Ioi'
        (hν.integrableOn hδ x τ) (hν.integrableOn hδ x _), h9,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, real_smul]
    have h13 : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ.ne'
    push_cast
    field_simp
    ring

end SeibergWitten.HeegaardPlug

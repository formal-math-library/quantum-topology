/-
Means over windows of time of functions that decay away from a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscLipschitz

/-!
# A vortex is thin in the mean

A function that decays like `exp (-c ρ r)` at the distance `r` of a holomorphic curve has a mean of
the size `ρ⁻²` over windows of time, uniformly in time.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.exists_setIntegral_exp_le`: the mean.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_measureReal_le`: the volume of narrow tubes.
-/

open Manifold MeasureTheory Set SeibergWitten.LargeField
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y]
  {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hr : ∀ p : ℝ × Y, σ p.1 p.2 = 0 → p ∈ regularSet e σ)
  {χ : ℝ → Y → ℝ} (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => χ p.1 p.2)
  (hχl : ∃ K, ∀ t y h, |pathDeriv e χ t y h| ≤ K * ‖h‖)

include hn hn1 hv hvl hv1 hσ hd hr hχ hχl

/-- In a small tube the time and functions with bounded derivatives change little on the normal
discs. -/
theorem IsNormalSection.exists_tube : ∃ d' ≤ d, IsRetraction e σ d' foot R ∧
    (∃ C, ∀ t y, ‖σ t y‖ < d' → ∀ h : ℍ[ℝ], ‖h‖ ≤ C * (‖R t y h‖ +
      ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖)) ∧
    ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d' → |p.1 - (foot p).1| ≤ 1 / 4 ∧
      |χ p.1 p.2 - χ (foot p).1 (foot p).2| ≤ 1 / 4 := by
  obtain ⟨d₁, hdd, hd₁, hc⟩ := hd.exists_coordinate hn hn1 hv hvl hv1 hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1) hσ.imQ_mul
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  obtain ⟨K, hK⟩ := hχl
  have hA : 0 ≤ (|K| + 1) * C := by positivity
  have h0 : 0 < 1 / (4 * ((|K| + 1) * C + 1)) := by positivity
  refine ⟨min d₁ (1 / (4 * ((|K| + 1) * C + 1))), (min_le_left _ _).trans hdd,
    hd₁.mono (lt_min hd₁.pos h0) (min_le_left _ _),
    hc.imp fun C hC t y hp => hC t y (hp.trans_le (min_le_left _ _)), fun p hp => ?_⟩
  have hp1 := hp.trans_le (min_le_left _ _)
  have hp2 : (|K| + 1) * C * ‖σ p.1 p.2‖ ≤ 1 / 4 := by
    have h1 := hp.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h1
    nlinarith [norm_nonneg (σ p.1 p.2)]
  have hf := hr _ (hd₁.eq_zero p hp1)
  constructor
  · refine (abs_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd₁ hC0 hC hp1 hf
      (G := fun t _ => t) (K := |K| + 1) fun q _ _ => ⟨.of_forall fun x => contMDiffAt_fst,
        fun h => ?_⟩).trans hp2
    have h1 (i : Fin 3) : frameDeriv e i (fun _ : Y => q.1) q.2 = 0 := frameDeriv_fun_const e i _ _
    have h2 : pathDeriv e (fun t _ => t) q.1 q.2 h = h.re := by
      simp [pathDeriv, h1]
    have h3 : |h.re| ≤ ‖h‖ := by
      refine abs_le_of_sq_le_sq ?_ (norm_nonneg h)
      rw [sq ‖h‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      nlinarith [sq_nonneg h.imI, sq_nonneg h.imJ, sq_nonneg h.imK]
    rw [h2]
    nlinarith [abs_nonneg K, norm_nonneg h]
  · refine (abs_sub_foot_le hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd₁ hC0 hC hp1 hf
      (K := |K| + 1) fun q _ _ => ⟨.of_forall fun x => hχ x, fun h => (hK _ _ h).trans ?_⟩).trans
        hp2
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (norm_nonneg h)

omit hvl hd hχl in
/-- A function that is constant on the normal discs over a window of time. -/
private theorem exists_window (hχΩ : ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ Ω)
    (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
      ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))
    (h1 : ∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → |p.1 - (foot p).1| ≤ 1 / 4 ∧
      |χ p.1 p.2 - χ (foot p).1 (foot p).2| ≤ 1 / 4) (s : ℝ) :
    ∃ f : ℝ → Y → ℝ, Continuous (fun p : ℝ × Y => f p.1 p.2) ∧
      HasCompactSupport (fun p : ℝ × Y => f p.1 p.2) ∧ (∀ t y, 0 ≤ f t y) ∧
      IsTestField Ω (spread σ d foot f) ∧ ∀ p : ℝ × Y, spread σ d foot f p.1 p.2 ∈ Icc 0 1 ∧
        (spread σ d foot f p.1 p.2 ≠ 0 → p.1 ∈ Icc (s - 3) (s + 4)) ∧
        (p.1 ∈ Icc s (s + 1) → 1 ≤ χ p.1 p.2 → ‖σ p.1 p.2‖ < d / 3 →
          spread σ d foot f p.1 p.2 = 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have hd0 := hd.pos
  set T : ℝ → ℝ := Real.smoothTransition
  have hT0 {x : ℝ} (hx : T x ≠ 0) : 0 < x :=
    not_le.1 fun h => hx (Real.smoothTransition.zero_of_nonpos h)
  have hT1 (x : ℝ) (hx : 1 ≤ x) : T x = 1 := Real.smoothTransition.one_of_one_le hx
  have hTI (x : ℝ) : T x ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  let f (t : ℝ) (y : Y) : ℝ := T (t - s + 2) * T (s + 3 - t) * T (4 * χ t y - 2)
  have hf0 {t : ℝ} {y : Y} (h : f t y ≠ 0) : t ∈ Icc (s - 2) (s + 3) ∧ 1 / 2 ≤ χ t y := by
    have h2 := hT0 (right_ne_zero_of_mul h)
    have h3 := hT0 (right_ne_zero_of_mul (left_ne_zero_of_mul h))
    have h4 := hT0 (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  have hfI (t : ℝ) (y : Y) : f t y ∈ Icc 0 1 := by
    have h2 := hTI (t - s + 2)
    have h3 := hTI (s + 3 - t)
    have h4 := hTI (4 * χ t y - 2)
    exact ⟨mul_nonneg (mul_nonneg h2.1 h3.1) h4.1,
      mul_le_one₀ (mul_le_one₀ h2.2 h3.1 h3.2) h4.1 h4.2⟩
  have hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => f p.1 p.2 := by
    have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => T (q.1 - s + 2) * T (s + 3 - q.1) * T (4 * q.2 - 2) :=
      ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
        (Real.smoothTransition.contDiff.comp (by fun_prop))).mul
          (Real.smoothTransition.contDiff.comp (by fun_prop))
    exact h2.contMDiff.comp (contMDiff_fst.prodMk_space hχ)
  have hI : IsCompact (Icc (s - 2) (s + 3) ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  refine ⟨f, hf.continuous, .intro hI fun p hp => not_not.1 fun h2 => hp ⟨(hf0 h2).1, mem_univ _⟩,
    fun t y => (hfI t y).1, isTestField_spread
    (K := Icc (s - 2) (s + 3) ×ˢ univ ∩ {p | σ p.1 p.2 = 0 ∧ 1 / 2 ≤ χ p.1 p.2})
    hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hf
    (hI.inter_right ((isClosed_eq hσ.contMDiff.continuous continuous_const).inter
      (isClosed_le continuous_const hχ.continuous))) (fun p hp => hr p hp.2.1)
    (fun t y h2 h3 => ⟨⟨(hf0 h3).1, mem_univ y⟩, h2, (hf0 h3).2⟩) fun p hp hfp => hχΩ p ?_,
    fun p => ⟨⟨mul_nonneg (hTI _).1 (hfI _ _).1, mul_le_one₀ (hTI _).2 (hfI _ _).1 (hfI _ _).2⟩,
      fun h2 => ?_, fun h2 h3 h4 => ?_⟩⟩
  · have h2 : 1 / 2 ≤ χ (foot p).1 (foot p).2 := hfp.2.2
    linarith [abs_le.1 (h1 p hp).2]
  · have h3 : ‖σ p.1 p.2‖ < d := by
      have h4 := hT0 (left_ne_zero_of_mul h2)
      rw [sub_pos, div_lt_iff₀ hd0] at h4
      linarith
    have h4 := (hf0 (right_ne_zero_of_mul h2)).1
    have h5 := abs_le.1 (h1 p h3).1
    exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
  · have h5 := h1 p (h4.trans (by linarith))
    have h6 := abs_le.1 h5.1
    have h7 := abs_le.1 h5.2
    have h8 : 3 * ‖σ p.1 p.2‖ / d ≤ 1 := (div_le_iff₀ hd0).2 (by linarith)
    have h9 : tubeCutoff σ d p.1 p.2 = 1 := hT1 _ (by linarith)
    rw [spread, h9, one_smul]
    show T ((foot p).1 - s + 2) * T (s + 3 - (foot p).1) * T (4 * χ (foot p).1 (foot p).2 - 2) = 1
    rw [hT1 _ (by linarith [h2.1]), hT1 _ (by linarith [h2.2]), hT1 _ (by linarith), mul_one,
      mul_one]

/-- **The mean over a window** of a function that decays away from the curve. -/
theorem IsNormalSection.exists_setIntegral_exp_le [MeasurableSpace Y] [BorelSpace Y]
    (hχΩ : ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ Ω) {c : ℝ} (hc : 0 < c) :
    ∃ C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∀ s : ℝ,
      ∫ p in {p : ℝ × Y | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2}, Real.exp (-(c * ρ * ‖σ p.1 p.2‖))
        ∂(volume.prod (frameVolume e)) ≤ C / ρ ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨d', -, hd', hc', hd1⟩ := hσ.exists_tube hn hn1 hv hvl hv1 hd hr hχ hχl
  obtain ⟨C, ρ₀, h⟩ := exists_integral_spread_le hn hn1 hv hvl hv1 hσ hd' hc' hc
  have hd0 := hd'.pos
  set V : ℝ := (frameVolume e).real univ
  refine ⟨(|C| + 18 / (c * d') ^ 2) * (7 * V), max ρ₀ 1, fun ρ hρ s => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le ((le_max_right _ _).trans hρ)
  obtain ⟨f, hf, hfc, hf0, ht, hs⟩ := exists_window hn hn1 hv hv1 hσ hr hχ hχΩ hd' hc' hd1 s
  have h1 := (h ρ ((le_max_left _ _).trans hρ) f hf hfc hf0 ht.2.2).1
  set S : Set (ℝ × Y) := Icc (s - 3) (s + 4) ×ˢ univ with hSd
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hSi (E : ℝ) : Integrable (S.indicator fun _ => E) (volume.prod (frameVolume e)) :=
    (integrable_indicator_iff hS.measurableSet).2 (integrableOn_const hS.measure_lt_top.ne)
  have hSE (E : ℝ) : ∫ p, S.indicator (fun _ => E) p ∂(volume.prod (frameVolume e)) =
      E * (7 * V) := by
    rw [integral_indicator hS.measurableSet, setIntegral_const, hSd, measureReal_prod_prod,
      Real.volume_real_Icc_of_le (by linarith), smul_eq_mul]
    ring
  have h2 : ∫ p : ℝ × Y, spread σ d' foot f p.1 p.2 ∂(volume.prod (frameVolume e)) ≤ 7 * V := by
    rw [← one_mul (7 * V), ← hSE]
    refine integral_mono_of_nonneg (.of_forall fun p => (hs p).1.1) (hSi 1) (.of_forall fun p => ?_)
    by_cases hp : p ∈ S
    · rw [indicator_of_mem hp]
      exact (hs p).1.2
    · rw [indicator_of_notMem hp]
      exact le_of_eq (not_not.1 fun h3 => hp ⟨(hs p).2.1 h3, mem_univ _⟩)
  set E : ℝ := Real.exp (-(c * ρ * (d' / 3)))
  have hE : E ≤ 18 / (c * d') ^ 2 / ρ ^ 2 := by
    have h3 := Real.quadratic_le_exp_of_nonneg (x := c * ρ * (d' / 3)) (by positivity)
    have h4 : 0 ≤ c * ρ * (d' / 3) := by positivity
    refine (Real.exp_neg _).trans_le ?_
    rw [div_div, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    refine le_trans ?_ h3
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  have hW : IsClosed {p : ℝ × Y | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2} :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_le continuous_const hχ.continuous)
  have h3 : ∫ p in {p : ℝ × Y | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2},
      Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) ∂(volume.prod (frameVolume e)) ≤
      (∫ p : ℝ × Y, Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) * spread σ d' foot f p.1 p.2
        ∂(volume.prod (frameVolume e))) + E * (7 * V) := by
    have h4 : Integrable (fun p : ℝ × Y => Real.exp (-(c * ρ * ‖σ p.1 p.2‖)) *
        spread σ d' foot f p.1 p.2) (volume.prod (frameVolume e)) :=
      (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul
        hσ.contMDiff.continuous.norm).neg) ht.1.continuous).integrable_of_hasCompactSupport
          ht.2.1.mul_left
    have h5 (p : ℝ × Y) : 0 ≤ S.indicator (fun _ => E) p :=
      indicator_nonneg (fun _ _ => (Real.exp_pos _).le) p
    rw [← hSE, ← integral_add h4 (hSi E), ← integral_indicator hW.measurableSet]
    refine integral_mono_of_nonneg (.of_forall fun p => indicator_nonneg (fun _ _ =>
      (Real.exp_pos _).le) p) (h4.add (hSi E)) (.of_forall fun p => ?_)
    by_cases hp : p ∈ {p : ℝ × Y | p.1 ∈ Icc s (s + 1) ∧ 1 ≤ χ p.1 p.2}
    · beta_reduce
      rw [indicator_of_mem hp]
      rcases lt_or_ge ‖σ p.1 p.2‖ (d' / 3) with h6 | h6
      · rw [(hs p).2.2 hp.1 hp.2 h6, mul_one]
        exact le_add_of_nonneg_right (h5 p)
      · have h7 : p ∈ S := ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
        rw [indicator_of_mem h7]
        exact le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (hs p).1.1)
          (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h6 (by positivity))))
    · rw [indicator_of_notMem hp]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (hs p).1.1) (h5 p)
  refine h3.trans ((add_le_add (h1.trans ?_) (mul_le_mul_of_nonneg_right hE ?_)).trans_eq
    (b := |C| / ρ ^ 2 * (7 * V) + 18 / (c * d') ^ 2 / ρ ^ 2 * (7 * V)) ?_)
  · exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self C) (sq_nonneg ρ))
      (integral_nonneg fun p => (hs p).1.1)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  · exact mul_nonneg (by norm_num) measureReal_nonneg
  · ring

/-- **Narrow tubes** have small volume over windows of time. -/
theorem IsNormalSection.exists_measureReal_le [MeasurableSpace Y] [BorelSpace Y]
    (hχΩ : ∀ p : ℝ × Y, 0 < χ p.1 p.2 → p ∈ Ω) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ (t q : ℝ) (S : Set (ℝ × Y)), 0 < q →
        (∀ p ∈ S, p.1 ∈ Icc t (t + 1) ∧ 1 ≤ χ p.1 p.2 ∧ ‖σ p.1 p.2‖ ≤ q) →
          (volume.prod (frameVolume e)).real S ≤ C * q ^ 2 := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, ρ₀, h⟩ := hσ.exists_setIntegral_exp_le hn hn1 hv hvl hv1 hd hr hχ hχl hχΩ one_pos
  set V : ℝ := (frameVolume e).real univ
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨Real.exp 1 * |C| + V * ρ₀ ^ 2, by positivity, fun t q S hq hS => ?_⟩
  set T : Set (ℝ × Y) := {p : ℝ × Y | p.1 ∈ Icc t (t + 1) ∧ 1 ≤ χ p.1 p.2}
  have hI : IsCompact (Icc t (t + 1) ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have hT : IsCompact T := hI.of_isClosed_subset ((isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le continuous_const hχ.continuous)) fun p hp => ⟨hp.1, mem_univ _⟩
  rcases le_or_gt ρ₀ q⁻¹ with hρ | hρ
  · have hT' : IsCompact (T ∩ {p | ‖σ p.1 p.2‖ ≤ q}) := hT.inter_right
      (isClosed_le hσ.contMDiff.continuous.norm continuous_const)
    have hE : Continuous fun p : ℝ × Y => Real.exp (-(1 * q⁻¹ * ‖σ p.1 p.2‖)) :=
      Real.continuous_exp.comp (continuous_const.mul hσ.contMDiff.continuous.norm).neg
    have h1 := setIntegral_ge_of_const_le_real (c := Real.exp (-1)) hT'.measurableSet
      hT'.measure_lt_top.ne (μ := volume.prod (frameVolume e)) (fun p hp => Real.exp_le_exp.2 ?_)
        (hE.continuousOn.integrableOn_compact hT')
    · have h2 := h1.trans ((setIntegral_mono_set (hE.continuousOn.integrableOn_compact hT)
        (ae_of_all _ fun p => (Real.exp_pos _).le)
          (ae_of_all _ fun p (hp : p ∈ T ∩ _) => hp.1)).trans (h q⁻¹ hρ t))
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos 1), inv_pow, div_inv_eq_mul] at h2
      have h3 : S ⊆ T ∩ {p | ‖σ p.1 p.2‖ ≤ q} := fun p hp =>
        ⟨⟨(hS p hp).1, (hS p hp).2.1⟩, (hS p hp).2.2⟩
      refine (measureReal_mono h3 hT'.measure_lt_top.ne).trans (h2.trans ?_)
      rw [add_mul, mul_assoc]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_abs_self C) (sq_nonneg q)) (Real.exp_pos 1).le) (by positivity)
    · rw [one_mul, neg_le_neg_iff, inv_mul_le_iff₀ hq, mul_one]
      exact hp.2
  · have h1 : (volume.prod (frameVolume e)).real (Icc t (t + 1) ×ˢ (univ : Set Y)) = V := by
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
        one_mul]
    have h2 : 1 ≤ ρ₀ * q := ((inv_lt_iff_one_lt_mul₀ hq).1 hρ).le
    have h3 : S ⊆ Icc t (t + 1) ×ˢ univ := fun p hp => ⟨(hS p hp).1, mem_univ _⟩
    refine (measureReal_mono h3 hI.measure_lt_top.ne).trans ?_
    rw [h1, add_mul, mul_assoc V, ← mul_pow]
    exact le_add_of_nonneg_of_le (by positivity) (le_mul_of_one_le_right hV (one_le_pow₀ h2))

end SeibergWitten.VortexSurface

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone functions with prescribed pieces

A smooth function with positive derivative on a closed interval agrees there with a smooth
bijection of the line whose derivative is positive everywhere. An increasing function on an
interval may have any increasing germs at the two ends that leave room between them.
-/

noncomputable section

open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace Canon

/-- A smooth function with positive derivative on an interval extends to an increasing
diffeomorphism of the line, with derivative one far away. -/
theorem exists_extension_deriv_pos {v : ℝ → ℝ} {a b : ℝ} {O : Set ℝ} (hO : IsOpen O)
    (hab : a ≤ b) (hI : Icc a b ⊆ O) (hv : ContDiffOn ℝ ∞ v O)
    (hpos : ∀ t ∈ Icc a b, 0 < deriv v t) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, 0 < deriv H t) ∧ Surjective H ∧
      EqOn H v (Icc a b) := by
  have hd : ContDiffOn ℝ ∞ (deriv v) O := hv.deriv_of_isOpen hO (by simp)
  set P := O ∩ deriv v ⁻¹' Ioi 0
  have hP : IsOpen P := hd.continuousOn.isOpen_inter_preimage hO isOpen_Ioi
  obtain ⟨ε, hε, hεP⟩ := (isCompact_Icc (a := a) (b := b)).exists_cthickening_subset_open hP
    fun t ht => ⟨hI ht, hpos t ht⟩
  set χ : ℝ → ℝ := fun t =>
    Real.smoothTransition ((t - (a - ε)) / ε) * Real.smoothTransition ((b + ε - t) / ε)
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ₁ : ∀ t ∈ Icc a b, χ t = 1 := fun t ht => by
    rw [show χ t = _ * _ from rfl,
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [ht.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div hε).2 (by linarith [ht.2])), one_mul]
  have hχ₀ : ∀ t, t ∉ Ioo (a - ε) (b + ε) → χ t = 0 := fun t ht => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at ht
    rcases ht with h | h
    · rw [show χ t = _ * _ from rfl, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
    · rw [show χ t = _ * _ from rfl, mul_comm, Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le), zero_mul]
  have hmem : ∀ t ∈ Icc (a - ε) (b + ε), t ∈ P := fun t ht => by
    refine hεP (Metric.mem_cthickening_of_dist_le t (max a (min t b)) ε _
      ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩ ?_)
    rw [Real.dist_eq, abs_le]
    rcases le_total t a with h | h
    · rw [min_eq_left (h.trans hab), max_eq_left h]
      exact ⟨by linarith [ht.1], by linarith⟩
    · rcases le_total t b with h' | h'
      · rw [min_eq_left h', max_eq_right h]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right h', max_eq_right hab]
        exact ⟨by linarith, by linarith [ht.2]⟩
  set w : ℝ → ℝ := fun t => χ t * deriv v t + (1 - χ t)
  have hw : ContDiff ℝ ∞ w := by
    refine ContDiff.add (contDiff_iff_contDiffAt.2 fun t => ?_) (contDiff_const.sub hχ)
    by_cases ht : t ∈ Icc (a - ε) (b + ε)
    · exact hχ.contDiffAt.mul (hd.contDiffAt (hO.mem_nhds (hmem t ht).1))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
      rw [hχ₀ s fun h => hs (Ioo_subset_Icc_self h), zero_mul]
  have hwpos : ∀ t, 0 < w t := fun t => by
    have h0 : 0 ≤ χ t := mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
    have h1 : χ t ≤ 1 := mul_le_one₀ (Real.smoothTransition.le_one _)
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    by_cases ht : t ∈ Icc (a - ε) (b + ε)
    · have hd' : 0 < deriv v t := (hmem t ht).2
      show 0 < χ t * deriv v t + (1 - χ t)
      rcases h1.lt_or_eq with h | h
      · have := mul_nonneg h0 hd'.le
        linarith
      · rw [h]; linarith
    · simp [w, hχ₀ t fun h => ht (Ioo_subset_Icc_self h)]
  set H : ℝ → ℝ := fun t => v a + ∫ s in a..t, w s
  have hH : ∀ t, HasDerivAt H (w t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hw.continuous.intervalIntegrable _ _)
      (hw.continuous.stronglyMeasurableAtFilter _ _) hw.continuous.continuousAt).const_add _
  have hHd : deriv H = w := funext fun t => (hH t).deriv
  have hHc : Continuous H := continuous_iff_continuousAt.2 fun t => (hH t).continuousAt
  refine ⟨H, contDiff_infty_iff_deriv.2 ⟨fun t => (hH t).differentiableAt, hHd ▸ hw⟩,
    fun t => hHd ▸ hwpos t, ?_, fun t ht => ?_⟩
  · -- the slope is one outside a compact interval
    have hfar : ∀ {p q : ℝ}, p ≤ q → (∀ s ∈ Icc p q, s ∉ Ioo (a - ε) (b + ε)) →
        H q = H p + (q - p) := by
      intro p q hpq hs
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := p) (b := q)
        (fun s _ => hH s) (hw.continuous.intervalIntegrable _ _)
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun s hs' => by
        rw [uIcc_of_le hpq] at hs'
        simp [w, hχ₀ s (hs s hs')], intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
      linarith
    intro y
    have hlo : ∀ s ≤ a - ε, H s = H (a - ε) + (s - (a - ε)) := fun s hs => by
      linarith [hfar hs fun r hr h => h.1.not_ge hr.2]
    have hhi : ∀ s, b + ε ≤ s → H s = H (b + ε) + (s - (b + ε)) := fun s hs =>
      hfar hs fun r hr h => h.2.not_ge hr.1
    set l := min (a - ε) (a - ε + (y - H (a - ε)))
    set r := max (b + ε) (b + ε + (y - H (b + ε)))
    have hl : H l ≤ y := by
      rw [hlo l (min_le_left _ _)]
      linarith [min_le_right (a - ε) (a - ε + (y - H (a - ε)))]
    have hr : y ≤ H r := by
      rw [hhi r (le_max_left _ _)]
      linarith [le_max_right (b + ε) (b + ε + (y - H (b + ε)))]
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by
      linarith [min_le_left (a - ε) (a - ε + (y - H (a - ε))),
        le_max_left (b + ε) (b + ε + (y - H (b + ε)))] : l ≤ r) hHc.continuousOn ⟨hl, hr⟩
    exact ⟨s, hs⟩
  · show v a + ∫ s in a..t, w s = v t
    have hsub : uIcc a t ⊆ Icc a b := by
      rw [uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := v) (fun s hs => ?_)
      (hw.continuous.intervalIntegrable _ _)]
    · ring
    · have hsO : s ∈ O := hI (hsub hs)
      convert ((hv.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hsO)).hasDerivAt using 1
      simp [w, hχ₁ s (hsub hs)]

/-- Increasing germs at the ends of an interval, the left one lower, are those of a smooth function
increasing on the interval. -/
theorem exists_increasing_germs {f g : ℝ → ℝ} {a b : ℝ} {U V : Set ℝ} (hab : a < b)
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ ∞ f U) (hV : IsOpen V) (hb : b ∈ V)
    (hg : ContDiffOn ℝ ∞ g V) (hfa : 0 < deriv f a) (hgb : 0 < deriv g b) (hlt : f a < g b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ h =ᶠ[𝓝 a] f ∧ h =ᶠ[𝓝 b] g ∧
      ∀ t ∈ Icc a b, 0 < deriv h t := by
  have hdf : ContDiffOn ℝ ∞ (deriv f) U := hf.deriv_of_isOpen hU (by simp)
  have hdg : ContDiffOn ℝ ∞ (deriv g) V := hg.deriv_of_isOpen hV (by simp)
  set A := deriv f a + 1
  set B := deriv g b + 1
  have hnear : ∀ {f : ℝ → ℝ} {a : ℝ} {U : Set ℝ}, IsOpen U → a ∈ U →
      ContDiffOn ℝ ∞ (deriv f) U → 0 < deriv f a →
      ∀ᶠ t in 𝓝 a, t ∈ U ∧ 0 < deriv f t ∧ deriv f t ≤ deriv f a + 1 :=
    fun hU ha hd hpos => by
    have hc := hd.continuousOn.continuousAt (hU.mem_nhds ha)
    filter_upwards [hU.mem_nhds ha, hc.eventually (lt_mem_nhds hpos),
      hc.eventually (gt_mem_nhds (lt_add_one _))] with t h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃.le⟩
  obtain ⟨d₁, hd₁, hd₁'⟩ := Metric.eventually_nhds_iff.1 (hnear hU ha hdf hfa)
  obtain ⟨d₂, hd₂, hd₂'⟩ := Metric.eventually_nhds_iff.1 (hnear hV hb hdg hgb)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hL : 0 < g b - f a := sub_pos.2 hlt
  obtain ⟨δ, hδ, hδ₁, hδ₂, hδab, hδL⟩ : ∃ δ > 0, 2 * δ < d₁ ∧ 2 * δ < d₂ ∧ 4 * δ < b - a ∧
      2 * δ * (A + B) < g b - f a := by
    have hev : ∀ {k r : ℝ}, 0 < r → ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * k < r := fun hr =>
      nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simpa using hr))
    obtain ⟨δ, h₀, h₁, h₂, h₃, h₄⟩ := ((eventually_mem_nhdsWithin :
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ)).and ((hev (k := 2) hd₁).and ((hev (k := 2) hd₂).and
        ((hev (k := 4) (sub_pos.2 hab)).and (hev (k := 2 * (A + B)) hL))))).exists
    exact ⟨δ, h₀, by linarith, by linarith, by linarith, by linarith⟩
  let χ : ContDiffBump a := ⟨δ, 2 * δ, hδ, by linarith⟩
  let ρ : ContDiffBump b := ⟨δ, 2 * δ, hδ, by linarith⟩
  have hoff : ∀ {p : ℝ} (φ : ContDiffBump p), φ.rOut = 2 * δ → ∀ t, 2 * δ ≤ |t - p| → φ t = 0 :=
    fun φ hr t ht => φ.zero_of_le_dist (by rwa [hr, Real.dist_eq])
  have hglue : ∀ {f : ℝ → ℝ} {p d : ℝ} {U : Set ℝ} (φ : ContDiffBump p), φ.rOut = 2 * δ →
      IsOpen U → ContDiffOn ℝ ∞ (deriv f) U → (∀ ⦃t⦄, dist t p < d → t ∈ U) → 2 * δ < d →
      ContDiff ℝ ∞ fun t => φ t * deriv f t := by
    intro f p d U φ hr hU hd hsub hlt
    refine contDiff_iff_contDiffAt.2 fun t => ?_
    by_cases ht : |t - p| ≤ 2 * δ
    · exact φ.contDiff.contDiffAt.mul (hd.contDiffAt (hU.mem_nhds
        (hsub (by rw [Real.dist_eq]; linarith))))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const
        (continuous_id.sub continuous_const).abs).mem_nhds (not_le.1 ht)] with s hs
      simp [hoff φ hr s (le_of_lt hs)]
  set w₀ : ℝ → ℝ := fun t => χ t * deriv f t + ρ t * deriv g t with hw₀
  set w₁ : ℝ → ℝ := fun t => 1 - χ t - ρ t with hw₁
  have hs₀ : ContDiff ℝ ∞ w₀ := (hglue χ rfl hU hdf (fun t ht => (hd₁' ht).1) hδ₁).add
    (hglue ρ rfl hV hdg (fun t ht => (hd₂' ht).1) hδ₂)
  have hs₁ : ContDiff ℝ ∞ w₁ := (contDiff_const.sub χ.contDiff).sub ρ.contDiff
  have hzero : ∀ t, a + 2 * δ ≤ t → χ t = 0 := fun t ht => hoff χ rfl t (by
    rw [abs_of_nonneg (by linarith)]; linarith)
  have hzero' : ∀ t, t ≤ b - 2 * δ → ρ t = 0 := fun t ht => hoff ρ rfl t (by
    rw [abs_of_nonpos (by linarith)]; linarith)
  have hint : ∀ {w : ℝ → ℝ}, ContDiff ℝ ∞ w → ∀ p q, IntervalIntegrable w volume p q :=
    fun hw p q => hw.continuous.intervalIntegrable p q
  have hI₀ : ∫ t in a..b, w₀ t < g b - f a := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint hs₀ a (a + 2 * δ))
      (hint hs₀ (a + 2 * δ) b), ← intervalIntegral.integral_add_adjacent_intervals
      (hint hs₀ (a + 2 * δ) (b - 2 * δ)) (hint hs₀ (b - 2 * δ) b)]
    have h₁ : ∫ t in a..(a + 2 * δ), w₀ t ≤ ∫ _ in a..(a + 2 * δ), A :=
      intervalIntegral.integral_mono_on (by linarith) (hint hs₀ _ _) intervalIntegrable_const
        fun t ht => by
          have hd' := (hd₁' (y := t) (by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])).2
          rw [hw₀]
          simp only [hzero' t (by linarith [ht.2]), zero_mul, add_zero]
          nlinarith [χ.nonneg (x := t), χ.le_one (x := t)]
    have h₂ : ∫ t in (a + 2 * δ)..(b - 2 * δ), w₀ t = ∫ _ in (a + 2 * δ)..(b - 2 * δ), (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simp [hw₀, hzero t ht.1, hzero' t ht.2]
    have h₃ : ∫ t in (b - 2 * δ)..b, w₀ t ≤ ∫ _ in (b - 2 * δ)..b, B :=
      intervalIntegral.integral_mono_on (by linarith) (hint hs₀ _ _) intervalIntegrable_const
        fun t ht => by
          have hd' := (hd₂' (y := t) (by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]; linarith [ht.1])).2
          rw [hw₀]
          simp only [hzero t (by linarith [ht.1]), zero_mul, zero_add]
          nlinarith [ρ.nonneg (x := t), ρ.le_one (x := t)]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂ h₃
    linarith
  have hw₁nn : ∀ t, 0 ≤ w₁ t := fun t => by
    rw [hw₁]
    dsimp only
    rcases le_total t (b - 2 * δ) with h | h
    · rw [hzero' t h]; linarith [χ.le_one (x := t)]
    · rw [hzero t (by linarith)]; linarith [ρ.le_one (x := t)]
  have hI₁ : 0 < ∫ t in a..b, w₁ t :=
    intervalIntegral.integral_pos hab hs₁.continuous.continuousOn (fun t _ => hw₁nn t)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩, by
        simp [hw₁, hzero _ (show a + 2 * δ ≤ (a + b) / 2 by linarith),
          hzero' _ (show (a + b) / 2 ≤ b - 2 * δ by linarith)]⟩
  set c := (g b - f a - ∫ t in a..b, w₀ t) / ∫ t in a..b, w₁ t with hc
  have hc₀ : 0 < c := div_pos (by linarith) hI₁
  set w : ℝ → ℝ := fun t => w₀ t + c * w₁ t with hw
  have hws : ContDiff ℝ ∞ w := hs₀.add (contDiff_const.mul hs₁)
  set H : ℝ → ℝ := fun t => f a + ∫ s in a..t, w s with hH
  have hd : ∀ t, HasDerivAt H (w t) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (hint hws _ _)
      (hws.continuous.stronglyMeasurableAtFilter _ _) hws.continuous.continuousAt).const_add _
  have hHd : deriv H = w := funext fun t => (hd t).deriv
  have hend : H b = g b := by
    rw [hH]
    simp only [hw]
    rw [intervalIntegral.integral_add (hint hs₀ _ _) ((hint hs₁ _ _).const_mul c),
      intervalIntegral.integral_const_mul, hc, div_mul_cancel₀ _ hI₁.ne']
    ring
  have hgerm : ∀ {f : ℝ → ℝ} {p : ℝ} {U : Set ℝ}, IsOpen U → p ∈ U → ContDiffOn ℝ ∞ f U →
      H p = f p → (∀ᶠ t in 𝓝 p, w t = deriv f t) → H =ᶠ[𝓝 p] f := by
    intro f p U hU hp hf h0 hev
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and (hU.mem_nhds hp))
    filter_upwards [Metric.ball_mem_nhds p hε] with t ht
    have hsub : ∀ s ∈ uIcc p t, dist s p < ε := fun s hs => lt_of_le_of_lt
      (by rw [Real.dist_eq, Real.dist_eq]; exact abs_sub_left_of_mem_uIcc hs) ht
    have e₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s (_ : s ∈ uIcc p t) => hd s) (hint hws p t)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (fun s hs => by
      rw [(hball (hsub s hs)).1]
      exact ((hf.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hball (hsub s hs)).2)).hasDerivAt) (hint hws p t)] at e₁
    linarith
  refine ⟨H, contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, hHd ▸ hws⟩,
    hgerm hU ha hf (by simp [hH]) ?_, hgerm hV hb hg hend ?_, fun t ht => hHd ▸ ?_⟩
  · filter_upwards [χ.eventuallyEq_one, Iio_mem_nhds (show a < b - 2 * δ by linarith)]
      with t h₁ h₂
    simp only [hw, hw₀, hw₁, show χ t = 1 from h₁, hzero' t (le_of_lt h₂)]
    ring
  · filter_upwards [ρ.eventuallyEq_one, Ioi_mem_nhds (show a + 2 * δ < b by linarith)]
      with t h₁ h₂
    simp only [hw, hw₀, hw₁, show ρ t = 1 from h₁, hzero t (le_of_lt h₂)]
    ring
  · have key : ∀ χ d : ℝ, 0 ≤ χ → χ ≤ 1 → 0 < d → 0 < χ * d + c * (1 - χ) := fun χ d h0 h1 hd => by
      rcases h1.lt_or_eq with h | h
      · have := mul_pos hc₀ (sub_pos.2 h)
        nlinarith
      · rw [h]; simpa using hd
    show 0 < χ t * deriv f t + ρ t * deriv g t + c * (1 - χ t - ρ t)
    rcases le_total t (b - 2 * δ) with h | h
    · rw [hzero' t h]
      by_cases hn : |t - a| < 2 * δ
      · simpa using key _ _ χ.nonneg χ.le_one
          (hd₁' (y := t) (by rw [Real.dist_eq]; linarith)).2.1
      · simp [hoff χ rfl t (not_lt.1 hn), hc₀]
    · rw [hzero t (by linarith)]
      by_cases hn : |t - b| < 2 * δ
      · simpa using key _ _ ρ.nonneg ρ.le_one
          (hd₂' (y := t) (by rw [Real.dist_eq]; linarith)).2.1
      · simp [hoff ρ rfl t (not_lt.1 hn), hc₀]

end Canon

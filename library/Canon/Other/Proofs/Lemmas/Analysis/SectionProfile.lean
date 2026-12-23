import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Radial profiles of a continuous section

A small continuous periodic function is extended to a function of a radius and the time which
vanishes for large radius, is a contraction in the radius and is smooth for positive radius. It
agrees outside any small radius with smooth profiles that are constant in the radius near zero.

## Main definitions

* `Canon.IsSectionProfile`

## Main results

* `Canon.exists_sectionProfile`
-/

noncomputable section

open Set Filter Metric Function MeasureTheory
open scoped ContDiff Topology NNReal Convolution

namespace Canon

/-- A continuous periodic function is uniformly close to smooth periodic ones whose slope is near
`σ` where the function increases, up to a small error, by `σ` times the increment of the time. -/
theorem exists_contDiff_periodic_dist_le {f : ℝ → ℂ} (hf : Continuous f) (hp : Periodic f 1)
    {ε : ℝ} (hε : 0 < ε) {a : ℝ} (ha : 0 < a) :
    ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ Periodic g 1 ∧ (∀ t, ‖g t - f t‖ ≤ ε) ∧
      ∀ (t₀ s K : ℝ) (σ : ℂ), 0 ≤ K →
        (∀ x ∈ ball t₀ s, ∀ y ∈ ball t₀ s, ‖f x - f y - (x - y) • σ‖ ≤ K * |x - y|) →
          ∀ t, |t - t₀| + a < s → ‖deriv g t - σ‖ ≤ K := by
  obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).uniformContinuousOn_of_continuous hf.continuousOn)
    ε hε
  let φ : ContDiffBump (0 : ℝ) := ⟨min (min δ 1) a / 4, min (min δ 1) a / 2, by
    positivity, by linarith [lt_min (lt_min hδ one_pos) ha]⟩
  have hsmooth : ContDiff ℝ ∞ (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hf.locallyIntegrable
  refine ⟨φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f, hsmooth, fun t => ?_,
    fun t => ?_, fun t₀ s K σ hK hfs t ht => ?_⟩
  · simp only [convolution_def]
    exact integral_congr_ae (Eventually.of_forall fun u => by
      simp only [show t + 1 - u = t - u + 1 by ring, hp (t - u)])
  · have hfl : ∀ y, f y = f (y - ⌊t⌋) := fun y => by
      simpa using (hp.sub_int_mul_eq ⌊t⌋ (x := y)).symm
    rw [← dist_eq_norm]
    refine φ.dist_normed_convolution_le hf.aestronglyMeasurable fun x hx => ?_
    rw [hfl x, hfl t]
    have h1 := Int.fract_nonneg t
    have h2 := Int.fract_lt_one t
    have h3 : |x - t| < min δ 1 / 2 := by
      have : |x - t| < min (min δ 1) a / 2 := by simpa [φ, Real.dist_eq] using hx
      linarith [min_le_left (min δ 1) a]
    have h4 := abs_lt.1 h3
    have h5 := min_le_left δ 1
    have h6 := min_le_right δ 1
    simp only [Int.fract] at h1 h2
    refine hfδ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩ ?_
    rw [Real.dist_eq, sub_sub_sub_cancel_right]
    linarith [abs_nonneg (x - t)]
  · -- increments of the convolution are convolutions of increments
    set G := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
    have hd := ((hsmooth.differentiable (by simp) t).hasDerivAt.sub
      ((hasDerivAt_id t).smul_const σ))
    rw [one_smul] at hd
    refine hd.le_of_lip' hK ?_
    obtain ⟨l, hl, hl'⟩ : ∃ l > 0, |t - t₀| + a + l < s :=
      ⟨(s - (|t - t₀| + a)) / 2, by linarith, by linarith⟩
    filter_upwards [ball_mem_nhds t hl] with x hx
    rw [mem_ball, Real.dist_eq] at hx
    set d := x - t with hdx
    have hint : ∀ c : ℝ, Integrable fun u => φ.normed volume u • f (c - u) := fun c =>
      (φ.continuous_normed.smul (hf.comp (by fun_prop))).integrable_of_hasCompactSupport
        φ.hasCompactSupport_normed.smul_right
    have hconv : (φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun y => f (y + d) - f y) t = G x - G t := by
      simp only [G, convolution_def, ContinuousLinearMap.lsmul_apply, smul_sub]
      rw [← integral_sub (hint x) (hint t)]
      exact integral_congr_ae (Eventually.of_forall fun u => by
        simp only [d, show t - u + (x - t) = x - u by ring])
    have h := dist_convolution_le (μ := (volume : Measure ℝ)) (x₀ := t) (z₀ := d • σ)
      (ε := K * |d|) (g := fun y => f (y + d) - f y) (by positivity) φ.support_normed_eq.subset
      φ.nonneg_normed φ.integral_normed
      ((hf.comp (by fun_prop)).sub hf).aestronglyMeasurable fun y hy => ?_
    · rw [hconv, dist_eq_norm] at h
      simp only [Pi.sub_apply, id_eq]
      rw [show G x - x • σ - (G t - t • σ) = G x - G t - d • σ by rw [hdx, sub_smul]; abel,
        Real.norm_eq_abs]
      exact h
    · have hy' : |y - t| < a := by
        have : |y - t| < min (min δ 1) a / 2 := by simpa [φ, Real.dist_eq] using hy
        linarith [min_le_right (min δ 1) a]
      have hmem : ∀ z, |z - t| < a + l → z ∈ ball t₀ s := fun z hz => by
        rw [mem_ball, Real.dist_eq]
        linarith [abs_sub_le z t t₀]
      rw [dist_eq_norm]
      have := hfs (y + d) (hmem _ (by
        rw [add_sub_right_comm]; linarith [abs_add_le (y - t) d])) y (hmem y (by linarith))
      simpa using this

/-- A profile of the section `f`: a function of a radius and the time which is `f` at radius
zero, vanishes from `9/10` on, is periodic, three-quarters Lipschitz in the radius and smooth for
positive radius, has near radius zero the slope of `f` where that is strictly differentiable,
and is equal outside every small radius to a smooth profile with the same
properties which is constant in the radius near zero. -/
structure IsSectionProfile (f : ℝ → ℂ) (c : ℝ × ℝ → ℂ) : Prop where
  continuous : Continuous c
  periodic : ∀ ρ t, c (ρ, t + 1) = c (ρ, t)
  apply_zero : ∀ t, c (0, t) = f t
  eq_zero : ∀ ρ t, 9 / 10 ≤ ρ → c (ρ, t) = 0
  lipschitz : ∀ t, LipschitzWith (3 / 4) fun ρ => c (ρ, t)
  contDiffOn : ContDiffOn ℝ ∞ c (Ioi 0 ×ˢ univ)
  tendsto_deriv : ∀ t₀ σ, HasStrictDerivAt f σ t₀ → Tendsto
    (fun x : ℝ × ℝ => deriv (fun t => c (x.1, t)) x.2) (𝓝[{x | 0 < x.1}] (0, t₀)) (𝓝 σ)
  exists_stage : ∀ r > 0, ∃ (c' : ℝ × ℝ → ℂ) (a : ℝ), 0 < a ∧ ContDiff ℝ ∞ c' ∧
    (∀ ρ t, c' (ρ, t + 1) = c' (ρ, t)) ∧ (∀ ρ t, 9 / 10 ≤ ρ → c' (ρ, t) = 0) ∧
    (∀ t, LipschitzWith (3 / 4) fun ρ => c' (ρ, t)) ∧
    (∀ ρ t, ρ ≤ a → c' (ρ, t) = c' (0, t)) ∧ ∀ ρ t, r ≤ ρ → c' (ρ, t) = c (ρ, t)

/-- There is a bound such that every continuous periodic function below it has a profile. -/
theorem exists_sectionProfile :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ f : ℝ → ℂ, Continuous f → Periodic f 1 → (∀ t, ‖f t‖ ≤ η) →
      ∃ c : ℝ × ℝ → ℂ, IsSectionProfile f c := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, |deriv Real.smoothTransition y| ≤ C := by
    obtain ⟨C, hC⟩ := (((Real.smoothTransition.contDiff (n := ⊤)).continuous_deriv
      (by simp)).bounded_above_of_compact_support (f := deriv Real.smoothTransition)
      (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun y hy => by
        rcases lt_or_ge y 0 with h | h
        · have h' : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
            eventually_of_mem (Iio_mem_nhds h) fun z hz =>
              Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
          rw [h'.deriv_eq, deriv_const]
        · have h' : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
            eventually_of_mem (Ioi_mem_nhds (not_le.1 fun h1 => hy ⟨h, h1⟩)) fun z hz =>
              Real.smoothTransition.one_of_one_le (le_of_lt hz)
          rw [h'.deriv_eq, deriv_const]))
    exact ⟨C, fun y => hC y⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨1 / (32 * (C + 1)), by positivity, by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith, fun f hf hp hfb => ?_⟩
  generalize hη : 1 / (32 * (C + 1)) = η at hfb
  have hη0 : 0 < η := by rw [← hη]; positivity
  -- smooth periodic approximations and their differences
  choose g hgs hgp hgd hgσ using fun n : ℕ =>
    exists_contDiff_periodic_dist_le hf hp (mul_pos hη0 (pow_pos (by norm_num) n) :
      (0 : ℝ) < η * (1 / 4) ^ n) (show (0 : ℝ) < 1 / (n + 1) by positivity)
  let e : ℕ → ℝ → ℂ := fun n t => if n = 0 then g 0 t else g n t - g (n - 1) t
  have hes : ∀ n, ContDiff ℝ ∞ (e n) := fun n => by
    rcases n with _ | n
    · simpa [e] using hgs 0
    · simpa [e] using (hgs (n + 1)).sub (hgs n)
  have hep : ∀ n t, e n (t + 1) = e n t := fun n t => by
    simp only [e, hgp 0 t, hgp n t, hgp (n - 1) t]
  have heb : ∀ n t, ‖e n t‖ ≤ 5 * η * (1 / 4) ^ n := fun n t => by
    rcases n with _ | n
    · have h := hgd 0 t
      simp only [e, if_true, pow_zero, mul_one] at h ⊢
      linarith [hfb t, norm_le_norm_add_norm_sub' (g 0 t) (f t)]
    · have h1 := hgd (n + 1) t
      have h2 := hgd n t
      simp only [e, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      have h3 := norm_sub_le_norm_sub_add_norm_sub (g (n + 1) t) (f t) (g n t)
      rw [norm_sub_rev (f t)] at h3
      rw [pow_succ] at h1 ⊢
      nlinarith [pow_pos (show (0 : ℝ) < 1 / 4 by norm_num) n]
  -- the steps
  let r : ℕ → ℝ := fun n => 9 / 10 * (1 / 2) ^ n
  have hr0 : ∀ n, 0 < r n := fun n => by positivity
  have hrr : ∀ n, r n - r (n + 1) = r (n + 1) := fun n => by simp only [r, pow_succ]; ring
  have hr : ∀ {m n}, m ≤ n → r n ≤ r m := fun h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) (by norm_num)
  let T : ℕ → ℝ → ℝ := fun n ρ => Real.smoothTransition ((r n - ρ) / r (n + 1))
  have hT0 : ∀ n ρ, r n ≤ ρ → T n ρ = 0 := fun n ρ h =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (hr0 _).le)
  have hT1 : ∀ n ρ, ρ ≤ r (n + 1) → T n ρ = 1 := fun n ρ h =>
    Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (hr0 _), one_mul]; linarith [hrr n])
  have hTs : ∀ n, ContDiff ℝ ∞ (T n) := fun n =>
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hTb : ∀ n ρ, ‖T n ρ‖ ≤ 1 := fun n ρ => by
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hTL : ∀ n x y, ‖T n x - T n y‖ ≤ C / r (n + 1) * ‖x - y‖ := fun n x y => by
    have hd : ∀ ρ, HasDerivAt (T n)
        (deriv Real.smoothTransition ((r n - ρ) / r (n + 1)) * (-1 / r (n + 1))) ρ := fun ρ => by
      refine (((Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
        _).hasDerivAt).comp ρ ?_
      exact ((hasDerivAt_id ρ).const_sub (r n)).div_const _
    refine convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ρ _ => (hd ρ).hasDerivWithinAt) (fun ρ _ => ?_) (mem_univ y) (mem_univ x)
    rw [norm_mul, norm_div, norm_neg, norm_one, Real.norm_of_nonneg (hr0 _).le, mul_one_div]
    exact div_le_div_of_nonneg_right (hC _) (hr0 _).le
  let F : ℕ → ℝ × ℝ → ℂ := fun n p => T n p.1 • e n p.2
  have hFs : ∀ n, ContDiff ℝ ∞ (F n) := fun n =>
    ((hTs n).comp contDiff_fst).smul ((hes n).comp contDiff_snd)
  have hFb : ∀ n p, ‖F n p‖ ≤ 5 * η * (1 / 4) ^ n := fun n p => by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hTb n _)).trans (heb n _)
  have hsum : Summable fun n : ℕ => 5 * η * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hFL : ∀ n x y t, ‖F n (x, t) - F n (y, t)‖ ≤ 12 * C * η * (1 / 2) ^ n * ‖x - y‖ :=
    fun n x y t => by
      rw [show F n (x, t) - F n (y, t) = (T n x - T n y) • e n t from (sub_smul _ _ _).symm,
        norm_smul]
      calc ‖T n x - T n y‖ * ‖e n t‖
          ≤ C / r (n + 1) * ‖x - y‖ * (5 * η * (1 / 4) ^ n) :=
            mul_le_mul (hTL n x y) (heb n t) (norm_nonneg _) (by
              have := hr0 (n + 1); positivity)
        _ = 100 / 9 * C * η * (1 / 2) ^ n * ‖x - y‖ := by
            simp only [r, pow_succ]
            rw [show ((1 : ℝ) / 4) ^ n = (1 / 2) ^ n * (1 / 2) ^ n by rw [← mul_pow]; norm_num]
            field_simp
            ring
        _ ≤ 12 * C * η * (1 / 2) ^ n * ‖x - y‖ := by
            gcongr
            norm_num
  let c : ℝ × ℝ → ℂ := fun p => ∑' n, F n p
  let cN : ℕ → ℝ × ℝ → ℂ := fun N p => ∑ n ∈ Finset.range N, F n p
  have hzero : ∀ n ρ t, r n ≤ ρ → F n (ρ, t) = 0 := fun n ρ t h => by
    simp only [F, hT0 n ρ h, zero_smul]
  have hfin : ∀ N p, r N ≤ p.1 → c p = cN N p := fun N p h =>
    tsum_eq_sum fun n hn => hzero n p.1 p.2 ((hr (by simpa using hn)).trans h)
  -- one estimate for all the partial sums
  have hlip : ∀ (s : Finset ℕ) x y t,
      ‖∑ n ∈ s, F n (x, t) - ∑ n ∈ s, F n (y, t)‖ ≤ 3 / 4 * ‖x - y‖ := fun s x y t => by
    have hg2 : ∑ n ∈ s, (1 / 2 : ℝ) ^ n ≤ 2 :=
      ((summable_geometric_two).sum_le_tsum s fun n _ => by positivity).trans_eq
        tsum_geometric_two
    have hCη : 12 * C * η * 2 ≤ 3 / 4 := by
      rw [← hη, show 12 * C * (1 / (32 * (C + 1))) * 2 = 3 / 4 * (C / (C + 1)) by
        field_simp; ring]
      linarith [(div_le_one (by positivity : 0 < C + 1)).2 (by linarith : C ≤ C + 1)]
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ => hFL n x y t).trans ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hg2 (show 0 ≤ 12 * C * η by positivity)]
  have hto : ∀ p, Tendsto (fun N => cN N p) atTop (𝓝 (c p)) := fun p =>
    (Summable.of_norm_bounded hsum fun n => hFb n p).hasSum.tendsto_sum_nat
  have hlipc : ∀ t, LipschitzWith (3 / 4) fun ρ => c (ρ, t) := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact le_of_tendsto' ((hto (x, t)).sub (hto (y, t))).norm fun N => by
        simpa using hlip _ x y t
  have hper : ∀ n ρ t, F n (ρ, t + 1) = F n (ρ, t) := fun n ρ t => by simp only [F, hep]
  refine ⟨c, continuous_tsum (fun n => (hFs n).continuous) hsum hFb,
    fun ρ t => tsum_congr fun n => hper n ρ t, fun t => ?_,
    fun ρ t h => (hfin 0 (ρ, t) (by simpa [r] using h)).trans (by simp [cN]),
    hlipc, fun p hp' => ?_, fun t₀ σ hσ => ?_, fun ρ₀ hρ₀ => ?_⟩
  · refine tendsto_nhds_unique (hto (0, t)) (Tendsto.congr' (f₁ := fun N => g (N - 1) t) ?_ ?_)
    · filter_upwards [eventually_ge_atTop 1] with N hN
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hN
      clear hN
      induction N with
      | zero => simp [cN, F, e, hT1 0 0 (hr0 1).le]
      | succ N ih =>
        simp only [cN, Finset.sum_range_succ _ (N + 1), Nat.add_sub_cancel] at ih ⊢
        rw [← ih]
        simp [F, e, hT1 (N + 1) 0 (hr0 _).le]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun N => norm_nonneg _) (fun N => hgd (N - 1) t) ?_
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        (by norm_num)).comp (tendsto_sub_atTop_nat 1)).const_mul η
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < p.1 / (9 / 10) from
      div_pos hp'.1 (by norm_num)) (show (1 : ℝ) / 2 < 1 by norm_num)
    have hN' : r N < p.1 := by
      rw [lt_div_iff₀' (by norm_num)] at hN
      exact hN
    refine (((ContDiff.sum fun n _ => hFs n).contDiffAt (x := p)).congr_of_eventuallyEq
      (f := cN N) ?_).contDiffWithinAt
    filter_upwards [(continuous_fst.tendsto p).eventually (Ioi_mem_nhds hN')] with q hq
    exact hfin N q (le_of_lt hq)
  · -- near radius zero the slope is between those of late approximations
    have hsucc : ∀ N t, ∑ n ∈ Finset.range (N + 1), e n t = g N t := fun N t => by
      induction N with
      | zero => simp [e]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        simp [e]
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨s', hs', hfs⟩ : ∃ s' > 0, ∀ x ∈ ball t₀ s', ∀ y ∈ ball t₀ s',
        ‖f x - f y - (x - y) • σ‖ ≤ ε / 2 * |x - y| := by
      obtain ⟨s', hs', h⟩ := Metric.eventually_nhds_iff.1
        (hσ.hasStrictFDerivAt.isLittleO.def (half_pos hε))
      exact ⟨s', hs', fun x hx y hy => by
        simpa [Real.norm_eq_abs] using h (y := (x, y)) (max_lt hx hy)⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hs')
    have hsmall : ∀ n, N ≤ n → ∀ t, |t - t₀| < s' / 2 → ‖deriv (g n) t - σ‖ ≤ ε / 2 :=
      fun n hn t ht => hgσ n t₀ s' _ σ (by positivity) hfs t (by
        linarith [Nat.one_div_le_one_div (α := ℝ) hn])
    filter_upwards [inter_mem_nhdsWithin {x : ℝ × ℝ | 0 < x.1} ((isOpen_lt continuous_fst
      continuous_const).inter (isOpen_lt ((continuous_snd.sub continuous_const).abs)
        continuous_const) |>.mem_nhds (show ((0 : ℝ), t₀) ∈
          {x : ℝ × ℝ | x.1 < r (N + 1)} ∩ {x : ℝ × ℝ | |x.2 - t₀| < s' / 2} from
        ⟨hr0 _, by simp [hs']⟩))] with ⟨ρ, t⟩ ⟨hρ0, hρN, ht⟩
    simp only [mem_ofPred_eq] at hρ0 hρN ht ⊢
    -- the step at which the radius lies
    have hex : ∃ m, r (m + 1) < ρ := by
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / (9 / 10) from
        div_pos hρ0 (by norm_num)) (show (1 : ℝ) / 2 < 1 by norm_num)
      rw [lt_div_iff₀' (by norm_num)] at hm
      exact ⟨m, (hr (Nat.le_succ m)).trans_lt hm⟩
    classical
    set m := Nat.find hex with hm
    have hlow : r (m + 1) < ρ := Nat.find_spec hex
    have hNm : N + 1 ≤ m := by
      by_contra h
      exact absurd (hρN.trans_le (hr (not_le.1 h))) hlow.not_gt
    have hupp : ρ ≤ r m := by
      have := Nat.find_min hex (show m - 1 < m by omega)
      rwa [show m - 1 + 1 = m by omega, not_lt] at this
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hc : (fun t => c (ρ, t)) = fun t => (1 - T m ρ) • g k t + T m ρ • g m t :=
        funext fun t => by
      rw [hfin (m + 1) (ρ, t) hlow.le]
      simp only [cN, F]
      rw [Finset.sum_range_succ, hk,
        Finset.sum_congr rfl fun n hn => by
          rw [hT1 n ρ (hupp.trans (hr (by have := Finset.mem_range.1 hn; omega))), one_smul],
        hsucc, show e (k + 1) t = g (k + 1) t - g k t by simp [e]]
      module
    have hd : deriv (fun t => c (ρ, t)) t =
        (1 - T m ρ) • deriv (g k) t + T m ρ • deriv (g m) t := by
      rw [hc]
      exact ((((hgs k).differentiable (by simp) t).hasDerivAt.const_smul (1 - T m ρ)).add
        (((hgs m).differentiable (by simp) t).hasDerivAt.const_smul (T m ρ))).deriv
    have hmem := (convex_closedBall σ (ε / 2))
      (mem_closedBall_iff_norm.2 (hsmall k (by omega) t ht))
      (mem_closedBall_iff_norm.2 (hsmall m (by omega) t ht))
      (sub_nonneg.2 (Real.smoothTransition.le_one ((r m - ρ) / r (m + 1))))
      (Real.smoothTransition.nonneg _) (sub_add_cancel _ _)
    show dist (deriv (fun t => c (ρ, t)) t) σ < ε
    rw [hd]
    exact (mem_closedBall.1 hmem).trans_lt (half_lt_self hε)
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ρ₀ / (9 / 10) from
      div_pos hρ₀ (by norm_num)) (show (1 : ℝ) / 2 < 1 by norm_num)
    rw [lt_div_iff₀' (by norm_num)] at hN
    refine ⟨cN N, r N, hr0 N, ContDiff.sum fun n _ => hFs n,
      fun ρ t => Finset.sum_congr rfl fun n _ => hper n ρ t,
      fun ρ t h => Finset.sum_eq_zero fun n _ => hzero n ρ t
        ((hr (Nat.zero_le n)).trans (by simpa [r] using h)),
      fun t => LipschitzWith.of_dist_le_mul fun x y => ?_,
      fun ρ t h => Finset.sum_congr rfl fun n hn => ?_,
      fun ρ t h => (hfin N (ρ, t) (hN.le.trans h)).symm⟩
    · rw [dist_eq_norm, dist_eq_norm]
      simpa using hlip _ x y t
    · have hnN : r N ≤ r (n + 1) := hr (Finset.mem_range.1 hn)
      simp only [F, hT1 n ρ (h.trans hnN), hT1 n 0 (hr0 _).le]

end Canon

end

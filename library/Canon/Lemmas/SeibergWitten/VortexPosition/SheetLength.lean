/-
The length of sections near a simple sheet whose zeros are near the axis.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.Potential
import Canon.Lemmas.SeibergWitten.VortexPosition.ScaledLimit

/-!
# The length of sections near a simple sheet

If the zeros of the section near a simple sheet are near the axis, in lengths `ρ⁻¹`, then the length
of the section at a point is nearly that of the radial vortex, at the distance of the point from the
axis.

## Main result

* `SeibergWitten.VortexPosition.tendsto_norm_sub_of_zeros`: **the length of the section.**
-/

open Complex EmbeddedContact Filter Metric Set
open SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- The zeros over a small disc are near each other, in lengths `1 / √r`. -/
theorem exists_sqrt_mul_norm_sub_le (K T : ℝ) : ∃ C, 0 < C ∧ ∀ J r δ w A, C ≤ r → C * δ ≤ 1 →
    IsAlongAxis J K → IsNearAxis J K r δ w A → ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ q ∈ ball (0 : ℂ × ℂ) 2,
      ‖p.1‖ ≤ 1 → ‖q.1‖ ≤ 1 → ‖w p‖ ^ 2 < 3 / 4 → ‖w q‖ ^ 2 < 3 / 4 → √r * ‖p.1 - q.1‖ ≤ T →
        √r * ‖p.2 - q.2‖ ≤ C := by
  obtain ⟨C₁, hC₁, hKC₁, hthick⟩ := exists_isThickCurve K
  obtain ⟨δ₁, L, hδ₁, hL, hflat⟩ := exists_flat C₁ one_pos
  refine ⟨C₁ + 1 / δ₁ + (1 / δ₁) ^ 2 + 2 * (L + |T|), by positivity,
    fun J r δ w A hr hδ hJ hw p hp q hq hp1 hq1 hpw hqw hpq => ?_⟩
  have hd : 0 < 1 / δ₁ := by positivity
  have hr1 : 0 < r := by nlinarith [abs_nonneg T, sq_nonneg (1 / δ₁)]
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr1
  have hε : 1 / √r ≤ δ₁ := by
    rw [div_le_iff₀ hr2, ← div_le_iff₀' hδ₁]
    exact Real.le_sqrt_of_sq_le (by nlinarith [abs_nonneg T])
  have hδδ : δ ≤ δ₁ := by
    rcases le_or_gt δ 0 with h | h
    · exact h.trans hδ₁.le
    · have h1 : 1 / δ₁ * δ ≤ 1 := (mul_le_mul_of_nonneg_right (by
        nlinarith [abs_nonneg T, sq_nonneg (1 / δ₁)]) h.le).trans hδ
      rwa [one_div_mul_eq_div, div_le_one hδ₁] at h1
  obtain ⟨c, hc⟩ := hflat J (1 / √r) _ _ (by positivity) hε (hJ.isNearlyStandard.of_le hKC₁)
    hJ.apply_eq (hthick J r w A (by nlinarith [abs_nonneg T, sq_nonneg (1 / δ₁)]) hJ
      hw.isVortexSection)
    (hw.integral_le.trans hKC₁) hw.integral_eq
    (fun p hp => (hw.norm_le p hp.2 hp.1).trans hδδ) q.1 hq1 ((L + |T|) * (1 / √r)) (by
      gcongr
      linarith [abs_nonneg T])
  have h1 := hc p ⟨hpw, hp⟩ (by
    rw [mul_one_div, le_div_iff₀ hr2, mul_comm]
    linarith [le_abs_self T]) hp1
  have h2 := hc q ⟨hqw, hq⟩ (by
    rw [sub_self, norm_zero]
    positivity) hq1
  have h3 := norm_sub_le_norm_sub_add_norm_sub p.2 c q.2
  rw [norm_sub_rev c] at h3
  have h4 : √r * ‖p.2 - q.2‖ ≤ √r * (1 * ((L + |T|) * (1 / √r)) + 1 * ((L + |T|) * (1 / √r))) := by
    gcongr
    exact h3.trans (add_le_add h1 h2)
  refine h4.trans ?_
  have h5 : √r * (1 * ((L + |T|) * (1 / √r)) + 1 * ((L + |T|) * (1 / √r))) = 2 * (L + |T|) := by
    field_simp
    ring
  rw [h5]
  have := sq_nonneg (1 / δ₁)
  linarith

/-- The length of the radial vortex tends to one. -/
theorem tendsto_mul_exp_profile {κ : ℝ} (hκ : 0 < κ) {f : ℂ → ℝ} (hf : IsProfile κ f) :
    Tendsto (fun t : ℝ => t * Real.exp (f t)) atTop (𝓝 1) := by
  obtain ⟨c, hc, -, h⟩ := hf.isVortex.exists_decay hκ
  obtain ⟨C, hC⟩ := h 0
  have h1 : Tendsto (fun t : ℝ => C * Real.exp (-c * t)) atTop (𝓝 0) := by
    have h2 := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_neg_of_pos hc))).const_mul C
    rwa [mul_zero] at h2
  have h2 : Tendsto (fun t : ℝ => 1 - ‖profileSection f t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 0] with t ht
    simpa [Real.norm_of_nonneg ht] using hC t
  have h3 : Tendsto (fun t : ℝ => √(1 - (1 - ‖profileSection f t‖ ^ 2))) atTop (𝓝 √(1 - 0)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub h2)
  rw [sub_zero, Real.sqrt_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [sub_sub_cancel, Real.sqrt_sq (norm_nonneg _), profileSection, norm_mul,
    Complex.norm_of_nonneg ht, Complex.norm_of_nonneg (Real.exp_pos _).le]

section Sheet

variable {K κ : ℝ} {J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {L : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
  {ρ δ : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (hκ : 0 < κ)
  (hρ : Tendsto ρ atTop atTop) (hJ : ∀ n, IsAlongAxis (J n) K)
  (hL : ∀ n ζ x, ‖ζ‖ < 2 → L n (ζ, 0) (I • x) = I • L n (ζ, 0) x)
  (h : ∀ n, IsNearAxis (J n) K (2 * κ * ρ n ^ 2) (δ n) (w n) (A n))
  (ht : ∀ n, HasVortexTrace (L n) K (2 * κ * ρ n ^ 2) (ball 0 2) (w n) (A n))
  (hδ : Tendsto δ atTop (𝓝 0)) (hδρ : ∀ n, 1 ≤ K * δ n * ρ n)

include hκ hρ hJ hL h ht hδ hδρ

/-- The length of the section where the zeros are near the axis, for a subsequence, at points whose
distance from the axis is at most `B / ρ n`. -/
theorem exists_subseq_tendsto_norm_sub {f : ℂ → ℝ} (hf : IsProfile κ f) {ζ z : ℕ → ℂ}
    (hζ : ∀ n, ‖ζ n‖ ≤ 1 / 2)
    (hz : ∀ η > 0, ∀ᶠ n in atTop, ∃ x, w n (ζ n, x) = 0 ∧ ρ n * ‖x‖ ≤ η) {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n ∧ IsLeast {s | ∃ x : ℂ × ℂ, (L n (ζ n, 0) x).2 = ρ n * z n ∧
      s = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} (d n ^ 2)) {B : ℝ} (hB : ∀ n, ‖ρ n * z n‖ ≤ B) :
    ∃ s : ℕ → ℕ, StrictMono s ∧
      Tendsto (fun n => ‖w (s n) (ζ (s n), z (s n))‖ - d (s n) * Real.exp (f (d (s n)))) atTop
        (𝓝 0) := by
  -- the position of the zeros
  have hzero : Tendsto (fun n => ρ n * zeroMoment (w n) (A n) (ζ n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [eventually_norm_sub_zeroMoment_le hκ hρ hJ hL h ht hδ hδρ one_half_lt_one
      (ε := ε / 4) (by positivity), hz (ε / 4) (by positivity), hρ.eventually_ge_atTop (max 1 ε)]
      with n h1 h2 h3
    obtain ⟨x, hx, hxε⟩ := h2
    have hρ0 : 0 < ρ n := one_pos.trans_le ((le_max_left _ _).trans h3)
    have h4 := h1 _ (mem_closedBall_zero_iff.2 (hζ n)) x (mem_ball_zero_iff.2 (by
      by_contra! h5
      nlinarith [(le_max_right _ _).trans h3])) hx
    have h5 := norm_sub_le x (x - zeroMoment (w n) (A n) (ζ n))
    rw [sub_sub_cancel] at h5
    rw [dist_zero_right, norm_mul, Complex.norm_of_nonneg hρ0.le]
    nlinarith
  obtain ⟨s, b, c, hs, hc, hb, hbL, hlim⟩ :=
    exists_subseq_tendsto_profile hκ hρ hJ hL h ht hδ hδρ hf one_half_lt_one hζ
  obtain ⟨Z, -, t, ht', hZ⟩ := (isCompact_closedBall (0 : ℂ) B).tendsto_subseq
    (x := fun n => ρ (s n) * z (s n)) fun n => mem_closedBall_zero_iff.2 (hB _)
  refine ⟨s ∘ t, hs.comp ht', ?_⟩
  have hdb (n : ℕ) : d (s n) = ‖ρ (s n) * z (s n) / b n‖ :=
    (sq_eq_sq₀ (hd _).1 (norm_nonneg _)).1 ((hd (s n)).2.unique (hbL n _))
  have ht1 := ht'.tendsto_atTop
  have h1 : Tendsto (fun n => d (s (t n))) atTop (𝓝 ‖Z / c‖) := by
    simp only [hdb]
    exact (hZ.div (hb.comp ht1) hc).norm
  have hst := hs.tendsto_atTop.comp ht1
  have hy : Tendsto (fun n => ρ (s (t n)) * z (s (t n)) -
      ρ (s (t n)) * zeroMoment (w (s (t n))) (A (s (t n))) (ζ (s (t n)))) atTop (𝓝 Z) := by
    simpa using hZ.sub (hzero.comp hst)
  have hcont : Continuous fun y => ‖profileSection f (y / c)‖ :=
    (hf.isVortex.contDiff_section.continuous.comp (by fun_prop)).norm
  have h2 : Tendsto (fun n => ‖w (s (t n)) (ζ (s (t n)), z (s (t n)))‖) atTop
      (𝓝 ‖profileSection f (Z / c)‖) := by
    have h3 := TendstoUniformlyOn.tendsto_comp (fun v hv => ht1.eventually
      (hlim (‖Z‖ + 1) v hv)) hcont.continuousWithinAt (tendsto_nhdsWithin_iff.2 ⟨hy,
        hy.norm.eventually_le_const (lt_add_one _) |>.mono fun n hn =>
          mem_closedBall_zero_iff.2 hn⟩)
    have h5 : Tendsto (fun n => ρ (s (t n))) atTop atTop := hρ.comp hst
    refine h3.congr' ((h5.eventually_gt_atTop 0).mono fun n hn => ?_)
    dsimp only
    rw [← mul_sub, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 hn.ne'), add_sub_cancel]
  have h4 : Tendsto (fun n => d (s (t n)) * Real.exp (f (d (s (t n))))) atTop
      (𝓝 ‖profileSection f (Z / c)‖) := by
    have h5 : ‖profileSection f (Z / c)‖ = ‖Z / c‖ * Real.exp (f (‖Z / c‖ : ℝ)) := by
      rw [profileSection, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
        hf.eq_of_norm_eq (Z / c) (‖Z / c‖ : ℝ) (by simp)]
    rw [h5]
    have h6 : Continuous fun t : ℝ => t * Real.exp (f t) := by
      have := hf.contDiff.continuous
      fun_prop
    exact (h6.tendsto _).comp h1
  simpa using h2.sub h4

omit hL ht in
/-- **Far from its zeros** in lengths `ρ⁻¹` the section has length one. -/
theorem tendsto_norm_one {ζ z : ℕ → ℂ} (hζ : ∀ n, ‖ζ n‖ ≤ 1 / 2 ∧ ‖z n‖ ≤ 1)
    (hx : ∀ᶠ n in atTop, ∃ x, w n (ζ n, x) = 0 ∧ ρ n * ‖x‖ ≤ 1)
    (hz : Tendsto (fun n => ‖ρ n * z n‖) atTop atTop) :
    Tendsto (fun n => ‖w n (ζ n, z n)‖) atTop (𝓝 1) := by
  have hκ2 : 0 < √(2 * κ) := by positivity
  have hr : Tendsto (fun n => 2 * κ * ρ n ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp hρ).const_mul_atTop (by positivity)
  have hK : 0 < K := by
    obtain ⟨n, hn, hn'⟩ := ((hr.eventually_gt_atTop 0).and (hρ.eventually_gt_atTop 0)).exists
    have h1 := (h n).isVortexSection.nonneg hn (mem_ball_self two_pos)
    refine h1.lt_of_ne fun h2 => ?_
    have h3 := hδρ n
    rw [← h2, zero_mul, zero_mul] at h3
    linarith
  have hKr : Tendsto (fun n => K / (2 * κ * ρ n ^ 2)) atTop (𝓝 0) := hr.const_div_atTop K
  have key : Tendsto (fun n => 1 - ‖w n (ζ n, z n)‖ ^ 2) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨T, hT0, hT⟩ : ∃ T > 0, K * Real.exp (-(√(2 * κ) * T / K)) < ε / 2 := by
      have h1 : Tendsto (fun T => K * Real.exp (-(√(2 * κ) * T / K))) atTop (𝓝 (K * 0)) :=
        ((Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_id.const_mul_atTop hκ2).atTop_div_const hK)))).const_mul K
      rw [mul_zero] at h1
      exact ((eventually_gt_atTop 0).and (h1.eventually_lt_const (half_pos hε))).exists
    obtain ⟨C, hC, hnear⟩ := exists_sqrt_mul_norm_sub_le K (√(2 * κ) * T)
    have hδC : ∀ᶠ n in atTop, C * δ n ≤ 1 := by
      have h2 := hδ.const_mul C
      rw [mul_zero] at h2
      exact (h2.eventually_lt_const one_pos).mono fun n hn => hn.le
    filter_upwards [hr.eventually_ge_atTop C, hδC, hx, hρ.eventually_ge_atTop (max 1 (2 * T)),
      hKr.eventually_lt_const (half_pos hε),
      hz.eventually_gt_atTop (T + C / √(2 * κ) + 1)] with n h1 h2 h3 h4 h5 h6
    obtain ⟨x, hx, hxρ⟩ := h3
    have hρ1 : 1 ≤ ρ n := (le_max_left _ _).trans h4
    have hρT : 2 * T ≤ ρ n := (le_max_right _ _).trans h4
    have hρ0 : 0 < ρ n := one_pos.trans_le hρ1
    have hsqrt : √(2 * κ * ρ n ^ 2) = √(2 * κ) * ρ n := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le]
    have hTρ : T / ρ n ≤ 1 / 2 := (div_le_iff₀ hρ0).2 (by linarith)
    have hp (q : ℂ × ℂ) (hq : q ∈ closedBall (ζ n, z n) (T / ρ n)) :
        ‖q.1 - ζ n‖ ≤ T / ρ n ∧ ‖q.2 - z n‖ ≤ T / ρ n := by
      rw [mem_closedBall_iff_norm] at hq
      exact ⟨(_root_.norm_fst_le (q - (ζ n, z n))).trans hq,
        (_root_.norm_snd_le (q - (ζ n, z n))).trans hq⟩
    have hU : closedBall (ζ n, z n) (T / ρ n) ⊆ ball 0 2 := fun q hq => by
      obtain ⟨e1, e2⟩ := hp q hq
      refine mem_ball_zero_iff.2 (max_lt ?_ ?_)
      · linarith [norm_sub_norm_le q.1 (ζ n), (hζ n).1]
      · linarith [norm_sub_norm_le q.2 (z n), (hζ n).2]
    have hfree (q : ℂ × ℂ) (hq : q ∈ closedBall (ζ n, z n) (T / ρ n)) : 3 / 4 ≤ ‖w n q‖ ^ 2 := by
      by_contra! hwq
      obtain ⟨e1, e2⟩ := hp q hq
      have hx1 : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
      have e3 := hnear (J n) _ (δ n) (w n) (A n) h1 h2 (hJ n) (h n) q (hU hq) (ζ n, x)
        (mem_ball_zero_iff.2 (max_lt ((hζ n).1.trans_lt (by norm_num)) (hx1.trans_lt one_lt_two)))
        (by linarith [norm_sub_norm_le q.1 (ζ n), (hζ n).1]) ((hζ n).1.trans (by norm_num)) hwq
        (by rw [hx]; norm_num) (by
          rw [hsqrt, mul_assoc]
          gcongr
          rwa [mul_comm, ← le_div_iff₀ hρ0])
      rw [hsqrt, mul_assoc, ← le_div_iff₀' hκ2] at e3
      rw [norm_mul, Complex.norm_of_nonneg hρ0.le] at h6
      have e4 := norm_sub_le_norm_sub_add_norm_sub (z n) q.2 x
      have e5 := norm_sub_norm_le (z n) x
      rw [norm_sub_rev (z n) q.2] at e4
      have e6 : ρ n * ‖q.2 - z n‖ ≤ T := by rwa [mul_comm, ← le_div_iff₀ hρ0]
      have e7 : ρ n * ‖z n‖ ≤ ρ n * (‖q.2 - z n‖ + ‖q.2 - x‖ + ‖x‖) := by
        gcongr
        linarith
      simp only [mul_add] at e7
      linarith
    have e1 := ((h n).hasSmallTorsion.le_exp _ _ (by positivity) hU hfree).1
    have e2 := (h n).hasSmallTorsion.le_one_sub (ζ n, z n)
      (hU (mem_closedBall_self (by positivity)))
    rw [hsqrt, show √(2 * κ) * ρ n * (T / ρ n) = √(2 * κ) * T by field_simp, mul_add,
      mul_one_div] at e1
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have h1 : Tendsto (fun n => √(1 - (1 - ‖w n (ζ n, z n)‖ ^ 2))) atTop (𝓝 √(1 - 0)) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub key)
  simpa using h1

/-- **The length of the section** near a simple sheet whose zeros are near the axis is that of the
radial vortex. -/
theorem tendsto_norm_sub_of_zeros {f : ℂ → ℝ} (hf : VortexLine.IsProfile κ f) {ζ z : ℕ → ℂ}
    (hζ : ∀ n, ‖ζ n‖ ≤ 1 / 2 ∧ ‖z n‖ ≤ 1)
    (hz : ∀ η > 0, ∀ᶠ n in atTop, ∃ x, w n (ζ n, x) = 0 ∧ ρ n * ‖x‖ ≤ η) {d : ℕ → ℝ}
    (hd : ∀ n, 0 ≤ d n ∧ IsLeast {s | ∃ x : ℂ × ℂ, (L n (ζ n, 0) x).2 = ρ n * z n ∧
      s = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2} (d n ^ 2)) :
    Tendsto (fun n => ‖w n (ζ n, z n)‖ - d n * Real.exp (f (d n))) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun s hs => ?_
  by_cases hb : Tendsto (fun n => ‖ρ (s n) * z (s n)‖) atTop atTop
  · refine ⟨id, ?_⟩
    have h1 := tendsto_norm_one hκ (hρ.comp hs) (fun n => hJ (s n)) (fun n => h (s n)) (hδ.comp hs)
      (fun n => hδρ (s n)) (fun n => hζ (s n)) (hs.eventually (hz 1 one_pos)) hb
    have h2 (n : ℕ) (x : ℂ × ℂ) :=
      (ht n (ζ n, 0) (mem_ball_zero_iff.2 (max_lt ((hζ n).1.trans_lt (by norm_num)) (by simp)))).1 x
    have hK : 0 < K := by
      have h3 := (h2 0 (1, 0)).1
      have h4 : ‖((1 : ℂ), (0 : ℂ))‖ = 1 := by simp
      rw [h4] at h3
      exact pos_of_mul_pos_left (one_pos.trans_le h3) (norm_nonneg _)
    have h3 (n : ℕ) : ‖ρ n * z n‖ / K ≤ d n := by
      obtain ⟨x, hx, hxd⟩ := (hd n).2.1
      have h4 : ‖x‖ ≤ d n := by
        refine (sq_le_sq₀ (norm_nonneg _) (hd n).1).1 (hxd ▸ ?_)
        rcases max_choice ‖x.1‖ ‖x.2‖ with h | h <;> rw [Prod.norm_def, h] <;>
          linarith [sq_nonneg ‖x.1‖, sq_nonneg ‖x.2‖]
      rw [← hx, div_le_iff₀' hK]
      exact ((_root_.norm_snd_le _).trans (h2 n x).2).trans (by gcongr)
    replace h3 := tendsto_atTop_mono (fun n => h3 (s n)) (hb.atTop_div_const hK)
    simpa using h1.sub ((tendsto_mul_exp_profile hκ hf).comp h3)
  · simp only [Filter.tendsto_atTop, not_forall, not_eventually, not_le] at hb
    obtain ⟨B, hB⟩ := hb
    obtain ⟨t, ht', hB⟩ := extraction_of_frequently_atTop hB
    have hst := hs.comp ht'.tendsto_atTop
    obtain ⟨l, -, hl⟩ := exists_subseq_tendsto_norm_sub hκ (hρ.comp hst) (fun n => hJ (s (t n)))
      (fun n => hL (s (t n))) (fun n => h (s (t n))) (fun n => ht (s (t n))) (hδ.comp hst)
      (fun n => hδρ (s (t n))) hf (fun n => (hζ (s (t n))).1)
      (fun η hη => hst.eventually (hz η hη)) (fun n => hd (s (t n))) fun n => (hB n).le
    exact ⟨t ∘ l, hl⟩

end Sheet

end SeibergWitten.VortexPosition

/-
Solutions near a line of zeros tend to those which do not change along the line.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.Comparison
import Canon.Lemmas.SeibergWitten.ZeroLine.LogRatio
import Canon.Lemmas.SeibergWitten.ZeroLine.MixedLimit

/-!
# The limit of solutions near a line of zeros

Solutions of the Seiberg-Witten equations on larger and larger balls, near a line of zeros, are
nearly holomorphic. So the product of the two parts of the spinor tends to `m z̄`, and the second
part is bounded below. The logarithm of the quotient of the second part and that of the solution
which does not change along the line then satisfies an energy inequality, and tends to zero.

## Main result

* `SeibergWitten.ZeroLine.tendstoUniformlyOn_norm`: near a line of zeros solutions look like the
  solutions that do not change along the line.
-/

open Complex EmbeddedContact Filter MeasureTheory Metric SeibergWitten.VortexLine Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

section Functions

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V} [μ.IsAddHaarMeasure] [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Functions with bounded derivatives tend to zero uniformly if their squares do so in the mean. -/
private theorem eventually_norm_le {f : ℕ → V → E} {B Λ : ℝ}
    (hf : ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : V) (B + 1),
      DifferentiableAt ℝ (f n) p ∧ ‖fderiv ℝ (f n) p‖ ≤ Λ)
    (h0 : Tendsto (fun n => ∫ p in ball 0 (B + 1), ‖f n p‖ ^ 2 ∂μ) atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ n in atTop, ∀ p ∈ closedBall (0 : V) B, ‖f n p‖ ≤ ε := by
  set r := min 1 (ε / (2 * (|Λ| + 1)))
  have hr : 0 < r := by positivity
  have hr1 : 0 < μ.real (ball 0 r) := ENNReal.toReal_pos (measure_ball_pos μ 0 hr).ne'
    measure_ball_lt_top.ne
  filter_upwards [hf, h0.eventually_lt_const (u := (ε / 2) ^ 2 * μ.real (ball 0 r))
    (by positivity)] with n hn hn0 x hx
  by_contra! hx0
  have h1 : ball x r ⊆ ball 0 (B + 1) := ball_subset_ball' (by
    linarith [mem_closedBall.1 hx, min_le_left 1 (ε / (2 * (|Λ| + 1)))])
  have h2 (y : V) (hy : y ∈ ball x r) : (ε / 2) ^ 2 ≤ ‖f n y‖ ^ 2 := by
    have h3 := (convex_closedBall (0 : V) (B + 1)).norm_image_sub_le_of_norm_fderiv_le
      (fun p hp => (hn p hp).1) (fun p hp => (hn p hp).2) (ball_subset_closedBall (h1 hy))
      (ball_subset_closedBall (h1 (mem_ball_self hr)))
    have h4 : Λ * ‖x - y‖ ≤ ε / 2 := calc
      _ ≤ (|Λ| + 1) * (ε / (2 * (|Λ| + 1))) := by
        rw [← dist_eq_norm, dist_comm]
        have h5 := (mem_ball.1 hy).le.trans (min_le_right _ _)
        gcongr
        linarith [le_abs_self Λ]
      _ = ε / 2 := by field_simp
    have h5 := norm_sub_norm_le (f n x) (f n y)
    gcongr
    linarith
  have h3 : IntegrableOn (fun p => ‖f n p‖ ^ 2) (ball 0 (B + 1)) μ :=
    (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) fun p hp =>
      ((hn p hp).1.continuousAt.norm.pow 2).continuousWithinAt).mono_set ball_subset_closedBall
  refine hn0.not_ge ?_
  calc (ε / 2) ^ 2 * μ.real (ball 0 r) = ∫ _ in ball x r, (ε / 2) ^ 2 ∂μ := by
        rw [setIntegral_const, smul_eq_mul, mul_comm, measureReal_def, measureReal_def,
          Measure.addHaar_ball_center μ x]
    _ ≤ ∫ y in ball x r, ‖f n y‖ ^ 2 ∂μ := setIntegral_mono_on (integrableOn_const
        measure_ball_lt_top.ne) (h3.mono_set h1) measurableSet_ball h2
    _ ≤ _ := setIntegral_mono_set h3 (.of_forall fun y => by positivity) (.of_forall h1)

/-- An inequality between the values of functions on balls makes them small. -/
private theorem tendsto_zero_of_le {u : ℕ → ℝ → ℝ} {C : ℝ} (hC : 0 < C) (h0 : ∀ n L, 0 ≤ u n L)
    (hmono : ∀ L L', L ≤ L' → ∀ᶠ n in atTop, u n L ≤ u n L')
    (hgrow : ∀ L, 1 ≤ L → ∀ᶠ n in atTop, u n L ≤ C * L ^ 5)
    (hstep : ∀ L, 1 ≤ L → ∀ ε, 0 < ε → ∀ᶠ n in atTop, u n L ≤ C / L ^ 2 * u n (2 * L) + ε)
    (B : ℝ) : Tendsto (fun n => u n B) atTop (𝓝 0) := by
  have h1 (j : ℕ) {C' : ℝ} (hC' : 0 < C')
      (h2 : ∀ L, 1 ≤ L → ∀ᶠ n in atTop, u n L ≤ C' * L ^ (j + 2)) :
      ∃ C' : ℝ, 0 < C' ∧ ∀ L, 1 ≤ L → ∀ᶠ n in atTop, u n L ≤ C' * L ^ j := by
    refine ⟨C * C' * 2 ^ (j + 2) + 1, by positivity, fun L hL => ?_⟩
    filter_upwards [hstep L hL 1 one_pos, h2 (2 * L) (by linarith)] with n hn hn'
    have h3 : (1 : ℝ) ≤ L ^ j := one_le_pow₀ hL
    calc u n L ≤ C / L ^ 2 * (C' * (2 * L) ^ (j + 2)) + 1 := hn.trans (by gcongr)
      _ = C * C' * 2 ^ (j + 2) * L ^ j + 1 := by
        have : L ≠ 0 := by positivity
        field_simp
        ring
      _ ≤ _ := by linarith
  obtain ⟨C₁, hC₁, h2⟩ := h1 3 hC hgrow
  obtain ⟨C₂, hC₂, h3⟩ := h1 1 hC₁ h2
  refine (tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (h0 n B), fun ε hε => ?_⟩)
  set L := max (max 1 B) (4 * C * C₂ / ε)
  have hL : 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
  filter_upwards [hmono B L ((le_max_right _ _).trans (le_max_left _ _)), hstep L hL (ε / 4)
    (by positivity), h3 (2 * L) (by linarith)] with n hn hn1 hn2
  have h4 : 4 * C * C₂ / ε ≤ L := le_max_right _ _
  have h5 : C / L ^ 2 * (C₂ * (2 * L) ^ 1) ≤ ε / 2 := by
    rw [div_le_iff₀ hε] at h4
    have : 0 < L := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have h6 : C / L ^ 2 * u n (2 * L) ≤ C / L ^ 2 * (C₂ * (2 * L) ^ 1) := by gcongr
  linarith

/-- The difference of two logarithms. -/
private theorem sq_log_sub_log_le {a b δ M : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b)
    (ha' : a ^ 2 ≤ M) (hb' : b ^ 2 ≤ M) : (Real.log a - Real.log b) ^ 2 ≤ M / δ ^ 2 := by
  have h1 {a b : ℝ} (ha : δ ≤ a) (hb : δ ≤ b) : Real.log a - Real.log b ≤ a / δ := by
    rw [← Real.log_div (by linarith) (by linarith)]
    have h2 := Real.log_le_sub_one_of_pos (x := a / b) (div_pos (by linarith) (by linarith))
    have h0 : 0 ≤ a := by linarith
    have h3 : a / b ≤ a / δ := by gcongr
    linarith
  rcases le_total (Real.log b) (Real.log a) with h | h
  · calc _ ≤ (a / δ) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 h) (h1 ha hb) 2
      _ ≤ _ := by rw [div_pow]; gcongr
  · calc _ = (Real.log b - Real.log a) ^ 2 := by ring
      _ ≤ (b / δ) ^ 2 := pow_le_pow_left₀ (sub_nonneg.2 h) (h1 hb ha) 2
      _ ≤ _ := by rw [div_pow]; gcongr

end Functions

section Bounds

variable {κ c K δ R B : ℝ} {m : ℂ} {w : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {α β : ℂ × ℂ → ℂ}
  {p : ℂ × ℂ} (h : IsAlongZeros κ c m K δ R w A α β) (hK : 0 < K) (hB : B < R)
  (hp : p ∈ closedBall (0 : ℂ × ℂ) B)
include h hK hB hp

/-- The spinor and its derivatives are bounded on balls. -/
private theorem bounds (x : ℂ × ℂ) : ‖α p‖ ≤ K * (1 + B) + 1 ∧ ‖β p‖ ≤ K * (1 + B) + 1 ∧
    ‖covariantDeriv A α p x‖ ≤ (K * (1 + B) + 1) * ‖x‖ ∧
      ‖covariantDeriv A β p x‖ ≤ (K * (1 + B) + 1) * ‖x‖ := by
  have hpR := closedBall_subset_ball hB hp
  have h1 : K * (1 + ‖p.2‖) ≤ K * (1 + B) := by
    gcongr
    exact (norm_snd_le p).trans (mem_closedBall_zero_iff.1 hp)
  have h2 := h.norm_sq_le p hpR
  have h3 : 0 ≤ K * (1 + ‖p.2‖) := by positivity
  have h4 := h.norm_covariantDeriv_le p hpR x
  have h5 : K * (1 + ‖p.2‖) * ‖x‖ ≤ (K * (1 + B) + 1) * ‖x‖ := by
    gcongr
    linarith
  refine ⟨?_, ?_, h4.1.trans h5, h4.2.trans h5⟩
  · nlinarith [sq_nonneg ‖β p‖, norm_nonneg (α p)]
  · nlinarith [sq_nonneg ‖α p‖, norm_nonneg (β p)]

/-- The derivative of the product of the two parts is bounded. -/
private theorem norm_fderiv_product_le (hδ : δ ≤ 1) :
    DifferentiableAt ℝ (fun q => conj (α q) * β q - w q) p ∧
      ‖fderiv ℝ (fun q => conj (α q) * β q - w q) p‖ ≤
        2 * (K * (1 + B) + 1) ^ 2 + ‖m‖ + 1 := by
  have hpR := closedBall_subset_ball hB hp
  have hU := isOpen_ball.mem_nhds hpR
  obtain ⟨c', h', -⟩ := h.exists_isSolutionOn
  have hw := (h.contDiffOn_field.contDiffAt hU).differentiableAt (by simp)
  have h1 := ((conjCLE.hasFDerivAt.comp p (h'.differentiableAt_fst hU).hasFDerivAt).mul
    (h'.differentiableAt_snd hU).hasFDerivAt).sub hw.hasFDerivAt
  have h2 : HasFDerivAt (fun q => conj (α q) * β q - w q) _ p := h1
  refine ⟨h2.differentiableAt, ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_⟩
  have h3 : fderiv ℝ (fun q => conj (α q) * β q - w q) p x = conj (covariantDeriv A α p x) * β p +
      conj (α p) * covariantDeriv A β p x - m * conj x.2 - (fderiv ℝ w p x - m * conj x.2) := by
    rw [h2.fderiv]
    simp [covariantDeriv]
    ring
  obtain ⟨h4, h5, h6, h7⟩ := bounds h hK hB hp x
  have h8 := (h.norm_fderiv_sub_le p hpR x).trans
    (mul_le_of_le_one_left (norm_nonneg x) hδ)
  have h9 := norm_snd_le x
  have h10 : 0 ≤ B := (norm_nonneg p).trans (mem_closedBall_zero_iff.1 hp)
  rw [h3]
  calc _ ≤ ‖covariantDeriv A α p x‖ * ‖β p‖ + ‖α p‖ * ‖covariantDeriv A β p x‖ + ‖m‖ * ‖x.2‖ +
        ‖fderiv ℝ w p x - m * conj x.2‖ := by
        refine (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) _) <;> rw [norm_mul, norm_conj]
    _ ≤ (K * (1 + B) + 1) * ‖x‖ * (K * (1 + B) + 1) + (K * (1 + B) + 1) *
        ((K * (1 + B) + 1) * ‖x‖) + ‖m‖ * ‖x‖ + ‖x‖ := by gcongr
    _ = _ := by ring

omit h hK hB hp in
/-- The second part of the spinor of a slice is bounded below and grows slowly. -/
private theorem IsPotential.exists_norm_betaSection_bounds {κ c : ℝ} {m : ℂ} {g : ℂ → ℝ}
    (hg : IsPotential κ c m g) (hm : m ≠ 0) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z,
      δ ≤ ‖betaSection m g z‖ ∧ ‖betaSection m g z‖ ^ 2 ≤ C * (1 + ‖z‖) := by
  obtain ⟨C, hC, h⟩ := hg.exists_bounds hm
  have hμ := norm_pos_iff.2 hm
  refine ⟨√(‖m‖ ^ 2 / C), C, by positivity, hC, fun z => ⟨Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩,
    ?_⟩⟩
  · have h1 : Real.exp (2 * g z) ≤ C := (le_mul_of_one_le_left (Real.exp_pos _).le
      (le_add_of_nonneg_right (norm_nonneg z))).trans (h z).1
    rw [norm_betaSection_sq, Real.exp_neg, ← div_eq_mul_inv]
    gcongr
  · rw [norm_betaSection_sq]
    exact (le_add_of_nonneg_left (by positivity)).trans (h z).2.1

end Bounds

section Limits

variable {κ c K : ℝ} {m : ℂ} {δ R : ℕ → ℝ} {w : ℕ → ℂ × ℂ → ℂ} {A : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}
  {α β : ℕ → ℂ × ℂ → ℂ} (hκ : 0 < κ) (hm : m ≠ 0) (hK : 0 < K) (hδ : Tendsto δ atTop (𝓝 0))
  (hR : Tendsto R atTop atTop)
  (h : ∀ n, IsAlongZeros κ c m K (δ n) (R n) (w n) (A n) (α n) (β n))
include hκ hm hK hδ hR h

/-- The product of the two parts tends to `m z̄`. -/
private theorem eventually_product_sub_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, ‖conj (α n p) * β n p - m * conj p.2‖ ≤ ε := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 := tendsto_integral_mixedDensity hκ hm hK hδ hR h (B + 1)
  have h2 : Tendsto (fun n => ∫ p in ball 0 (B + 1), ‖conj (α n p) * β n p - w n p‖ ^ 2) atTop
      (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun n => integral_nonneg fun p => by positivity) ?_
      (mul_zero (1 / (2 * κ)) ▸ h1.const_mul (1 / (2 * κ)))
    filter_upwards [hR.eventually_gt_atTop (B + 1)] with n hn
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun p => by positivity)
      ((((h n).continuousOn_mixedDensity.mono (closedBall_subset_ball hn)).integrableOn_compact
        (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall |>.const_mul _)
      (.of_forall fun p => ?_)
    beta_reduce
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact le_add_of_nonneg_left (by positivity)
  filter_upwards [hR.eventually_gt_atTop (B + 1), hδ.eventually_lt_const (u := ε / 2)
    (by positivity), eventually_norm_le (f := fun n q => conj (α n q) * β n q - w n q)
    (Λ := 2 * (K * (1 + (B + 1)) + 1) ^ 2 + ‖m‖ + 1) (by
      filter_upwards [hR.eventually_gt_atTop (B + 1),
        hδ.eventually_le_const one_pos] with n hn hn1 p hp
      exact norm_fderiv_product_le (h n) hK hn hp hn1) h2 (ε := ε / 2) (by positivity)]
      with n hn hn1 hn2 p hp
  have h3 := (h n).norm_sub_le p (closedBall_subset_ball (by linarith) hp)
  calc _ = ‖(conj (α n p) * β n p - w n p) + (w n p - m * conj p.2)‖ := by congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (norm_add_le _ _).trans (add_le_add (hn2 p hp) (h3.trans hn1.le))
    _ = ε := add_halves ε

/-- The second part of the spinor is bounded below. -/
private theorem exists_le_norm_snd : ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ B, ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, δ₁ ≤ ‖β n p‖ := by
  obtain ⟨ε, δ₀, hε, hδ₀, H⟩ := exists_le_norm_snd_of_isAlongZeros (κ := κ) (c := c) hm hK
    (lt_add_one K)
  have hμ := norm_pos_iff.2 hm
  refine ⟨min δ₀ √(‖m‖ ^ 2 / (4 * K)), by positivity, fun B => ?_⟩
  filter_upwards [hR.eventually_gt_atTop (max B (K + 1)), eventually_product_sub_le hκ hm hK hδ hR h
    (max B (K + 1)) hε] with n hn hn1 p hp
  have hpB := mem_closedBall_zero_iff.1 hp
  have hBR := (le_max_left B (K + 1)).trans_lt hn
  rcases le_or_gt ‖p.2‖ (K + 1) with h1 | h1
  · refine (min_le_left _ _).trans (H (h n) ((le_max_right _ _).trans_lt hn) p.1
      ((norm_fst_le p).trans_lt (hpB.trans_lt hBR)) (fun z hz => hn1 (p.1, z) ?_) p.2 h1)
    rw [mem_closedBall_zero_iff]
    exact max_le (((norm_fst_le p).trans hpB).trans (le_max_left _ _)) (hz.trans (le_max_right _ _))
  · have hpR := closedBall_subset_ball hBR hp
    obtain ⟨h2, -⟩ := (h n).le_norm_sq p hpR (by linarith)
    have h3 := (h n).norm_sq_le p hpR
    have h4 : 3 / 4 * (‖m‖ * ‖p.2‖) ≤ ‖α n p‖ * ‖β n p‖ := by
      have h5 := norm_sub_norm_le (m * conj p.2) (conj (α n p) * β n p)
      rw [norm_sub_rev, norm_mul, norm_mul, norm_conj, norm_conj] at h5
      linarith
    refine (min_le_right _ _).trans (Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩)
    have h5 : ‖α n p‖ ^ 2 ≤ 2 * K * ‖p.2‖ := by nlinarith [sq_nonneg ‖β n p‖]
    have h6 := pow_le_pow_left₀ (by positivity) h4 2
    have h7 : 9 / 16 * ‖m‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 2 * K * ‖p.2‖ * ‖β n p‖ ^ 2 := by
      calc _ = (3 / 4 * (‖m‖ * ‖p.2‖)) ^ 2 := by ring
        _ ≤ ‖α n p‖ ^ 2 * ‖β n p‖ ^ 2 := h6.trans_eq (mul_pow _ _ _)
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ (by positivity)]
    have h8 : 0 < ‖p.2‖ := by linarith
    have h9 : 9 / 16 * ‖m‖ ^ 2 * ‖p.2‖ ≤ 2 * K * ‖β n p‖ ^ 2 := by
      refine le_of_mul_le_mul_right ?_ h8
      linarith
    nlinarith [sq_nonneg ‖m‖]

/-- The squares of the product and of its limit are near. -/
private theorem eventually_abs_sq_sub_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, |‖conj (α n p) * β n p‖ ^ 2 - ‖m * p.2‖ ^ 2| ≤ ε := by
  have h0 : 0 < 2 * (‖m‖ * |B|) + 1 := by positivity
  filter_upwards [eventually_product_sub_le hκ hm hK hδ hR h B (ε := min 1 (ε /
    (2 * (‖m‖ * |B|) + 1))) (by positivity)] with n hn p hp
  have h1 : ‖m * conj p.2‖ = ‖m * p.2‖ := by rw [norm_mul, norm_mul, norm_conj]
  have h2 := h1 ▸ (abs_norm_sub_norm_le _ _).trans (hn p hp)
  have h3 : ‖m * p.2‖ ≤ ‖m‖ * |B| := by
    rw [norm_mul]
    gcongr
    exact ((norm_snd_le p).trans (mem_closedBall_zero_iff.1 hp)).trans (le_abs_self B)
  have h4 : ‖conj (α n p) * β n p‖ + ‖m * p.2‖ ≤ 2 * (‖m‖ * |B|) + 1 := by
    linarith [(abs_le.1 (h2.trans (min_le_left _ _))).2]
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  calc _ ≤ ε / (2 * (‖m‖ * |B|) + 1) * (2 * (‖m‖ * |B|) + 1) :=
        mul_le_mul (h2.trans (min_le_right _ _)) h4 (by positivity) (by positivity)
    _ = ε := div_mul_cancel₀ ε h0.ne'

variable {g : ℂ → ℝ} (hg : IsPotential κ c m g)
include hg

/-- The logarithm is smooth on balls. -/
private theorem eventually_contDiffAt_logRatio (B : ℝ) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, ContDiffAt ℝ ∞ (logRatio m g (β n)) p := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_snd hκ hm hK hδ hR h
  filter_upwards [h1 B, hR.eventually_gt_atTop B] with n hn hn1 p hp
  obtain ⟨c', h', -⟩ := (h n).exists_isSolutionOn
  exact contDiffAt_logRatio hm hg.contDiff (h'.contDiffOn_second.contDiffAt
    (isOpen_ball.mem_nhds (closedBall_subset_ball hn1 hp)))
      (norm_pos_iff.1 (hδ₁.trans_le (hn p hp)))

/-- The square of the logarithm is integrable on balls. -/
private theorem eventually_integrableOn_logRatio (B : ℝ) : ∀ᶠ n in atTop,
    IntegrableOn (fun p => logRatio m g (β n) p ^ 2) (ball 0 B) := by
  filter_upwards [eventually_contDiffAt_logRatio hκ hm hK hδ hR h hg B] with n hn
  exact (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 _) fun p hp =>
    ((hn p hp).continuousAt.pow 2).continuousWithinAt).mono_set ball_subset_closedBall

/-- The energy inequality in the limit. -/
private theorem exists_integral_logRatio_le : ∃ C : ℝ, 0 < C ∧ ∀ L, 1 ≤ L → ∀ ε, 0 < ε →
    ∀ᶠ n in atTop, ∫ p in ball 0 L, logRatio m g (β n) p ^ 2 ≤
      C / L ^ 2 * (∫ p in ball 0 (2 * L), logRatio m g (β n) p ^ 2) + ε := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_snd hκ hm hK hδ hR h
  obtain ⟨δ₂, _, hδ₂, -, h2⟩ := hg.exists_norm_betaSection_bounds hm
  obtain ⟨C, hC, h3⟩ := exists_integral_logRatio_sq_le
  set d := min δ₁ δ₂
  have hd : 0 < d := lt_min hδ₁ hδ₂
  refine ⟨C / (κ * d ^ 2), by positivity, fun L hL ε hε => ?_⟩
  set V := (volume : Measure (ℂ × ℂ)).real (ball 0 (2 * L))
  have hV : 0 ≤ V := measureReal_nonneg
  set s := d ^ 2 * √(ε / (2 * (V + 1)))
  have hs : 0 < s := by positivity
  have hs1 : κ * (s / d) ^ 2 * V ≤ κ * d ^ 2 * ε / 2 := by
    have h4 : (s / d) ^ 2 = d ^ 2 * (ε / (2 * (V + 1))) := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
    rw [h4]
    calc _ = κ * d ^ 2 * ε / 2 * (V / (V + 1)) := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity)
        (div_le_one_of_le₀ (by linarith) (by positivity))
  filter_upwards [h1 (2 * L), hR.eventually_gt_atTop (2 * L), hδ.eventually_le_const hs,
    eventually_abs_sq_sub_le hκ hm hK hδ hR h (2 * L) (ε := s * d ^ 2) (by positivity),
    eventually_integrableOn_logRatio hκ hm hK hδ hR h hg (2 * L),
    (tendsto_integral_mixedDensity hκ hm hK hδ hR h (2 * L)).eventually_le_const
      (u := κ * d ^ 4 * ε / 4) (by positivity)] with n hn1 hn2 hn3 hn4 hn5 hn6
  have h4 := h3 hκ hm hg (h n) hd hn3 (by linarith) hn2 fun p hp => ⟨(min_le_left _ _).trans
    (hn1 p hp), (min_le_right _ _).trans (h2 p.2).1, hn4 p hp⟩
  have h5 : IntegrableOn (mixedDensity κ (w n) (A n) (α n) (β n)) (ball 0 (2 * L)) :=
    (((h n).continuousOn_mixedDensity.mono (closedBall_subset_ball hn2)).integrableOn_compact
      (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
  have h6 : ∫ p in ball 0 (2 * L), (C / L ^ 2 * logRatio m g (β n) p ^ 2 + 2 / d ^ 2 *
      mixedDensity κ (w n) (A n) (α n) (β n) p + κ * (s / d) ^ 2) =
      C / L ^ 2 * (∫ p in ball 0 (2 * L), logRatio m g (β n) p ^ 2) + 2 / d ^ 2 *
        (∫ p in ball 0 (2 * L), mixedDensity κ (w n) (A n) (α n) (β n) p) +
          κ * (s / d) ^ 2 * V := by
    refine (integral_add ((hn5.const_mul _).add (h5.const_mul _)) (integrableOn_const
      measure_ball_lt_top.ne)).trans (congrArg₂ _ ?_ ?_)
    · exact (integral_add (hn5.const_mul _) (h5.const_mul _)).trans
        (congrArg₂ _ (integral_const_mul _ _) (integral_const_mul _ _))
    · rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h7 : 2 / d ^ 2 * (∫ p in ball 0 (2 * L), mixedDensity κ (w n) (A n) (α n) (β n) p) ≤
      κ * d ^ 2 * ε / 2 := by
    calc _ ≤ 2 / d ^ 2 * (κ * d ^ 4 * ε / 4) := by gcongr
      _ = _ := by field_simp; ring
  rw [h6] at h4
  refine le_of_mul_le_mul_left (h4.trans ?_) (by positivity : 0 < κ * d ^ 2)
  rw [mul_add, ← mul_assoc (κ * d ^ 2), show κ * d ^ 2 * (C / (κ * d ^ 2) / L ^ 2) = C / L ^ 2 by
    field_simp]
  linarith

/-- The logarithm grows slowly. -/
private theorem exists_integral_logRatio_le_pow : ∃ C : ℝ, 0 < C ∧ ∀ L, 1 ≤ L → ∀ᶠ n in atTop,
    ∫ p in ball 0 L, logRatio m g (β n) p ^ 2 ≤ C * L ^ 5 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_snd hκ hm hK hδ hR h
  obtain ⟨δ₂, C, hδ₂, hC, h2⟩ := hg.exists_norm_betaSection_bounds hm
  set d := min δ₁ δ₂
  have hd : 0 < d := lt_min hδ₁ hδ₂
  set N := max K C
  have hN : 0 < N := hK.trans_le (le_max_left _ _)
  set V := (volume : Measure (ℂ × ℂ)).real (ball 0 1)
  have hV : 0 < V := ENNReal.toReal_pos (measure_ball_pos _ 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨2 * N / d ^ 2 * V, by positivity, fun L hL => ?_⟩
  filter_upwards [h1 L, hR.eventually_gt_atTop L] with n hn hn1
  have h3 (p : ℂ × ℂ) (hp : p ∈ ball (0 : ℂ × ℂ) L) :
      ‖logRatio m g (β n) p ^ 2‖ ≤ 2 * N * L / d ^ 2 := by
    have hpL := (norm_snd_le p).trans (mem_ball_zero_iff.1 hp).le
    have h4 := (h n).norm_sq_le p (ball_subset_ball hn1.le hp)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_log_sub_log_le hd ((min_le_left _ _).trans (hn p (ball_subset_closedBall hp)))
      ((min_le_right _ _).trans (h2 p.2).1) ?_ ((h2 p.2).2.trans ?_)
    · calc ‖β n p‖ ^ 2 ≤ K * (1 + ‖p.2‖) := by linarith [sq_nonneg ‖α n p‖]
        _ ≤ N * (L + L) := by gcongr; exact le_max_left _ _
        _ = _ := by ring
    · calc C * (1 + ‖p.2‖) ≤ N * (L + L) := by gcongr; exact le_max_right _ _
        _ = _ := by ring
  refine (Real.le_norm_self _).trans
    ((norm_setIntegral_le_of_norm_le_const measure_ball_lt_top h3).trans_eq ?_)
  rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ (by linarith : 0 < L), Module.finrank_prod,
    Complex.finrank_real_complex, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  change 2 * N * L / d ^ 2 * (L ^ (2 + 2) * V) = _
  ring

/-- The logarithm tends to zero in the mean. -/
private theorem tendsto_integral_logRatio (B : ℝ) :
    Tendsto (fun n => ∫ p in ball 0 B, logRatio m g (β n) p ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC, h1⟩ := exists_integral_logRatio_le hκ hm hK hδ hR h hg
  obtain ⟨C', hC', h2⟩ := exists_integral_logRatio_le_pow hκ hm hK hδ hR h hg
  refine tendsto_zero_of_le (u := fun n L => ∫ p in ball 0 L, logRatio m g (β n) p ^ 2)
    (add_pos hC hC') (fun n L => integral_nonneg fun p => by positivity) (fun L L' hL => ?_)
    (fun L hL => ?_) (fun L hL ε hε => ?_) B
  · filter_upwards [eventually_integrableOn_logRatio hκ hm hK hδ hR h hg L'] with n hn
    exact setIntegral_mono_set hn (.of_forall fun p => by positivity)
      (.of_forall (ball_subset_ball hL))
  · filter_upwards [h2 L hL] with n hn
    exact hn.trans (by gcongr; linarith)
  · filter_upwards [h1 L hL ε hε] with n hn
    refine hn.trans ?_
    gcongr
    linarith

/-- The logarithm tends to zero uniformly on balls. -/
private theorem eventually_abs_logRatio_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, |logRatio m g (β n) p| ≤ ε := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_snd hκ hm hK hδ hR h
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : ℂ) (B + 1)).exists_bound_of_continuousOn
    (hg.contDiff.continuous_fderiv (by simp)).continuousOn
  refine eventually_norm_le (f := fun n => logRatio m g (β n))
    (Λ := (K * (1 + (B + 1)) + 1) / δ₁ + G) ?_ (by
      simpa using tendsto_integral_logRatio hκ hm hK hδ hR h hg (B + 1)) hε
  filter_upwards [h1 (B + 1), hR.eventually_gt_atTop (B + 1),
    eventually_contDiffAt_logRatio hκ hm hK hδ hR h hg (B + 1)] with n hn hn1 hn2 p hp
  obtain ⟨c', h', -⟩ := (h n).exists_isSolutionOn
  have hz := (norm_snd_le p).trans (mem_closedBall_zero_iff.1 hp)
  have hB : 0 ≤ B + 1 := (norm_nonneg _).trans hz
  have hG0 := (norm_nonneg _).trans (hG p.2 (mem_closedBall_zero_iff.2 hz))
  refine ⟨(hn2 p hp).differentiableAt (by simp), ContinuousLinearMap.opNorm_le_bound _
    (by positivity) fun x => ?_⟩
  rw [fderiv_logRatio (A := A n) hm (hg.contDiff.differentiable (by simp) _)
    (h'.differentiableAt_snd (isOpen_ball.mem_nhds (closedBall_subset_ball hn1 hp)))
    (norm_pos_iff.1 (hδ₁.trans_le (hn p hp))), add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans ?_)
    (((fderiv ℝ g p.2).le_of_opNorm_le (hG p.2 (mem_closedBall_zero_iff.2 hz)) x.2).trans ?_))
  · rw [norm_div, div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (bounds (h n) hK hn1 hp x).2.2.2 hδ₁ (hn p hp)
  · gcongr
    exact norm_snd_le x

/-- The norm of the second part tends to that of a slice. -/
private theorem eventually_abs_norm_snd_sub_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, |‖β n p‖ - ‖betaSection m g p.2‖| ≤ ε := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_snd hκ hm hK hδ hR h
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    (f := betaSection m g) (by
      have := hg.contDiff.continuous
      unfold betaSection
      fun_prop)
  filter_upwards [h1 B, eventually_abs_logRatio_le hκ hm hK hδ hR h hg B
    (ε := min 1 (ε / (2 * (|M| + 1)))) (by positivity)] with n hn hn1 p hp
  have h2 : 0 < ‖betaSection m g p.2‖ := norm_pos_iff.2
    (mul_ne_zero hm (ofReal_ne_zero.2 (Real.exp_ne_zero _)))
  have h3 : ‖β n p‖ = ‖betaSection m g p.2‖ * Real.exp (logRatio m g (β n) p) := by
    rw [logRatio, Real.exp_sub, Real.exp_log (hδ₁.trans_le (hn p hp)), Real.exp_log h2]
    field_simp
  have h4 := hM p.2 (mem_closedBall_zero_iff.2 ((norm_snd_le p).trans
    (mem_closedBall_zero_iff.1 hp)))
  calc |‖β n p‖ - ‖betaSection m g p.2‖| =
        ‖betaSection m g p.2‖ * |Real.exp (logRatio m g (β n) p) - 1| := by
        rw [h3, ← mul_sub_one, abs_mul, abs_of_pos h2]
    _ ≤ (|M| + 1) * (2 * (ε / (2 * (|M| + 1)))) := by
        refine mul_le_mul (by linarith [le_abs_self M]) ((Real.abs_exp_sub_one_le
          ((hn1 p hp).trans (min_le_left _ _))).trans ?_) (abs_nonneg _) (by positivity)
        gcongr
        exact (hn1 p hp).trans (min_le_right _ _)
    _ = ε := by field_simp

/-- The norm of the first part tends to that of a slice. -/
private theorem eventually_abs_norm_fst_sub_le (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop,
    ∀ p ∈ closedBall (0 : ℂ × ℂ) B, |‖α n p‖ - ‖profileSection g p.2‖| ≤ ε := by
  obtain ⟨δ₁, hδ₁, h1⟩ := exists_le_norm_snd hκ hm hK hδ hR h
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B).exists_bound_of_continuousOn
    (f := profileSection g) (by
      have := hg.contDiff.continuous
      unfold profileSection
      fun_prop)
  filter_upwards [h1 B, eventually_product_sub_le hκ hm hK hδ hR h B (ε := ε * δ₁ / 2)
    (by positivity), eventually_abs_norm_snd_sub_le hκ hm hK hδ hR h hg B
    (ε := ε * δ₁ / (2 * (|M| + 1))) (by positivity)] with n hn hn1 hn2 p hp
  have h2 : ‖m * conj p.2‖ = ‖profileSection g p.2‖ * ‖betaSection m g p.2‖ := by
    rw [profileSection, betaSection, ← norm_mul, norm_mul, norm_conj, ← norm_mul]
    congr 1
    rw [mul_mul_mul_comm, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      mul_one, mul_comm]
  have h3 := (abs_norm_sub_norm_le _ _).trans (hn1 p hp)
  rw [h2, norm_mul, norm_conj] at h3
  have h4 := hM p.2 (mem_closedBall_zero_iff.2 ((norm_snd_le p).trans
    (mem_closedBall_zero_iff.1 hp)))
  have h5 : ‖profileSection g p.2‖ * |‖β n p‖ - ‖betaSection m g p.2‖| ≤ ε * δ₁ / 2 := calc
    _ ≤ (|M| + 1) * (ε * δ₁ / (2 * (|M| + 1))) := mul_le_mul (by linarith [le_abs_self M])
      (hn2 p hp) (abs_nonneg _) (by positivity)
    _ = _ := by field_simp
  refine le_of_mul_le_mul_right ?_ hδ₁
  calc |‖α n p‖ - ‖profileSection g p.2‖| * δ₁ ≤
        |‖α n p‖ - ‖profileSection g p.2‖| * ‖β n p‖ := by gcongr; exact hn p hp
    _ = |(‖α n p‖ * ‖β n p‖ - ‖profileSection g p.2‖ * ‖betaSection m g p.2‖) -
        ‖profileSection g p.2‖ * (‖β n p‖ - ‖betaSection m g p.2‖)| := by
        rw [← abs_of_nonneg (norm_nonneg (β n p)), ← abs_mul, abs_of_nonneg (norm_nonneg (β n p))]
        congr 1
        ring
    _ ≤ ε * δ₁ / 2 + ε * δ₁ / 2 := by
        refine (abs_sub _ _).trans (add_le_add h3 ?_)
        rwa [abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ = ε * δ₁ := add_halves _

/-- **Near a line of zeros** solutions look like the solutions that do not change along the line. -/
theorem tendstoUniformlyOn_norm (B : ℝ) :
    TendstoUniformlyOn (fun n p => ‖α n p‖) (fun p => ‖profileSection g p.2‖) atTop
        (closedBall 0 B) ∧
      TendstoUniformlyOn (fun n p => ‖β n p‖) (fun p => ‖betaSection m g p.2‖) atTop
        (closedBall 0 B) ∧
      TendstoUniformlyOn (fun n p => conj (α n p) * β n p) (fun p => m * conj p.2) atTop
        (closedBall 0 B) := by
  simp only [Metric.tendstoUniformlyOn_iff, dist_eq_norm']
  refine ⟨fun ε hε => ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [eventually_abs_norm_fst_sub_le hκ hm hK hδ hR h hg B
      (half_pos hε)] with n hn p hp
    exact (hn p hp).trans_lt (half_lt_self hε)
  · filter_upwards [eventually_abs_norm_snd_sub_le hκ hm hK hδ hR h hg B
      (half_pos hε)] with n hn p hp
    exact (hn p hp).trans_lt (half_lt_self hε)
  · filter_upwards [eventually_product_sub_le hκ hm hK hδ hR h B (half_pos hε)] with n hn p hp
    exact (hn p hp).trans_lt (half_lt_self hε)

end Limits

end SeibergWitten.ZeroLine

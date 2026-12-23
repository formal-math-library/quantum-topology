/-
Solutions of the Seiberg-Witten equations near a flat zero of the field.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.AllScales
import Canon.Lemmas.SeibergWitten.FlatRay.CriticalScale

/-!
# Near a flat zero of the field

The field of a flat ray vanishes at the points of the ray where its length does. Near such a point
we look at a solution on the scale `κ ^ (-1 / 3)`, on which the equations have the parameter one. If
the solution is near the ray at the scale one, it is on large balls a solution along a line of
zeros, for a perturbation that is nearly constant along the line and nearly linear across it.

## Main results

* `SeibergWitten.FlatRay.exists_isAlongZeros`: **near a flat zero of the field**.
-/

open Complex EmbeddedContact Metric Set SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

variable {κ l : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}

/-- A solution that is near the ray at the scale one is near it down to the critical scale. -/
theorem exists_isRaySolutionTo : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L δ : ℝ, 2 ≤ L ∧ 0 < δ ∧ δ ≤ 1 / 100 ∧
    ∀ C, ∃ N : ℝ, 1 ≤ N ∧ ∀ {κ l m : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, 0 < l → l ^ 3 * κ = 1 → N * l ≤ m → ContDiff ℝ ∞ k →
      (∀ t, |t - b.im| < L → ∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n k t| ≤ δ) → |k b.im| ≤ C * l →
      IsRaySolution D L κ (zoomProfile b.im 1 k) (zoomForm b 1 A) (zoomSection b 1 α)
        (zoomSection b 1 β) → IsRaySolutionTo D L m κ k A α β b := by
  obtain ⟨D₀, H⟩ := exists_isRaySolution_zoom
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L₀, H⟩ := H D hD
  obtain ⟨δ, K, hδ, hK, H⟩ := H (max L₀ 2) (le_max_left _ _)
  have hL : 2 ≤ max L₀ 2 := le_max_right _ _
  generalize max L₀ 2 = L at *
  have hL' : 1 / (200 * L) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  refine ⟨L, min δ (1 / (200 * L)), hL, by positivity, (min_le_right _ _).trans hL', fun C =>
    ⟨1 + K + (200 + δ⁻¹) * |C|, ?_, fun {κ l m k α β A b} hl hκ hm hk hkδ hC h n hn => ?_⟩⟩
  · have : 0 ≤ (200 + δ⁻¹) * |C| := by positivity
    linarith
  have hC0 : 0 ≤ 200 * |C| := by positivity
  have hC1 : 0 ≤ δ⁻¹ * |C| := by positivity
  rw [add_mul (200 : ℝ)] at hm
  set N := 1 + K + (200 * |C| + δ⁻¹ * |C|) with hN
  have hN0 : 1 ≤ N := by linarith
  have h0 : (1 / 2 ^ n : ℝ) ^ 3 = 1 / 8 ^ n := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm n 3, pow_mul]
    norm_num
  have hs : 0 < (1 / 2 ^ n : ℝ) := by positivity
  have hs1 : (1 / 2 ^ n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ one_le_two
  have h1 := hm.trans hn
  have h2 : |k b.im| / (1 / 2 ^ n) ≤ |C| / N := by
    rw [div_le_div_iff₀ hs (by linarith)]
    have h3 : |k b.im| ≤ |C| * l := hC.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hl.le)
    nlinarith [abs_nonneg C]
  have h3 : L * min δ (1 / (200 * L)) ≤ 1 / 200 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq ?_
    field_simp
  refine ⟨.zoom hk hs hs1 hkδ ((min_le_right _ _).trans hL') ?_, ?_⟩
  · have h4 : |C| / N ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  · have h4 := H hk (fun t ht i hi hi' => (hkδ t ht i hi hi').trans (min_le_left _ _)) h n ?_ ?_
    · rwa [h0, one_div_mul_eq_div]
    · have h5 : (N * l) ^ 3 ≤ 1 / 8 ^ n := by
        rw [← h0]
        gcongr
      have hκ0 : 0 < κ := by
        by_contra h6
        nlinarith [pow_pos hl 3]
      have h6 : N ^ 3 ≤ 1 / 8 ^ n * κ := by
        have h7 := mul_le_mul_of_nonneg_right h5 hκ0.le
        rwa [mul_pow, mul_assoc, hκ, mul_one] at h7
      have h7 : K ≤ N ^ 3 := by nlinarith [pow_le_pow_right₀ hN0 (show 1 ≤ 3 by norm_num)]
      rw [one_div_mul_eq_div] at h6
      exact (le_div_iff₀ (by positivity)).1 (h7.trans h6)
    · rw [div_div_eq_mul_div, div_one] at h2
      refine h2.trans ?_
      rw [div_le_iff₀ (by linarith), ← inv_mul_le_iff₀ hδ]
      linarith

/-- The derivative of the component across the first factor. -/
theorem norm_fderiv_raySnd_sub_le (hk : ContDiff ℝ ∞ k) (p x : ℂ × ℂ) :
    ‖fderiv ℝ (raySnd k) p x - -(I / 2) * conj x.2‖ ≤
      (|iteratedDeriv 2 k p.1.im| * |p.2.re| + |deriv k p.1.im|) / 2 * ‖x‖ := by
  have hk1 : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk).2
  have h1 : HasFDerivAt (fun q : ℂ × ℂ => deriv k q.1.im)
      (deriv (deriv k) p.1.im • imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) p :=
    ((hk1.differentiable (by simp)).differentiableAt.hasDerivAt).comp_hasFDerivAt p
      (imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℂ × ℂ => q.2.re) (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    (reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℂ => conj q.2)
      ((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) p :=
    ((conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h4 := ((h3.sub (ofRealCLM.hasFDerivAt.comp p (h1.mul h2))).const_mul (-(I / 2)))
  have h5 : fderiv ℝ (raySnd k) p x - -(I / 2) * conj x.2 = I / 2 *
      (deriv k p.1.im * x.2.re + p.2.re * (deriv (deriv k) p.1.im * x.1.im) : ℝ) := by
    have h6 : fderiv ℝ (raySnd k) p x = _ := congrArg (fun L => L x) h4.fderiv
    rw [h6]
    simp
    ring
  have h6 : iteratedDeriv 2 k = deriv (deriv k) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h5, h6, norm_mul, norm_div, norm_I, norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
  have h7 : |x.1.im| ≤ ‖x‖ := (abs_im_le_norm _).trans (norm_fst_le x)
  have h8 : |x.2.re| ≤ ‖x‖ := (abs_re_le_norm _).trans (norm_snd_le x)
  have h9 := abs_add_le (deriv k p.1.im * x.2.re) (p.2.re * (deriv (deriv k) p.1.im * x.1.im))
  rw [abs_mul, abs_mul, abs_mul] at h9
  have h10 : |deriv k p.1.im| * |x.2.re| ≤ |deriv k p.1.im| * ‖x‖ := by gcongr
  have h11 : |p.2.re| * (|deriv (deriv k) p.1.im| * |x.1.im|) ≤
      |p.2.re| * (|deriv (deriv k) p.1.im| * ‖x‖) := by gcongr
  linarith

/-- The component of the field across the first factor is nearly a multiple of `z̄`. -/
theorem norm_raySnd_sub (k : ℝ → ℝ) (p : ℂ × ℂ) :
    ‖raySnd k p - -(I / 2) * conj p.2‖ = |deriv k p.1.im * p.2.re| / 2 := by
  have h1 : raySnd k p - -(I / 2) * conj p.2 = I / 2 * (deriv k p.1.im * p.2.re : ℝ) := by
    rw [raySnd]
    ring
  rw [h1, norm_mul, norm_div, norm_I, norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
  ring

private theorem iteratedDeriv_two_zoomProfile (hl : 0 < l) (t₀ t : ℝ) :
    iteratedDeriv 2 (zoomProfile t₀ l k) t = l * iteratedDeriv 2 k (t₀ + l * t) := by
  have h1 : deriv (zoomProfile t₀ l k) = fun x => deriv k (t₀ + l * x) :=
    funext (deriv_zoomProfile hl.ne' t₀)
  have h2 := deriv_comp_mul_left l (fun s => deriv k (t₀ + s)) t
  rw [deriv_comp_const_add, smul_eq_mul] at h2
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, h1, h2]

/-- The length of the field changes little along the ray. -/
private theorem abs_comp_sub_le {R ε t₀ t : ℝ} (hk : ContDiff ℝ ∞ k) (hl : 0 < l) (hR : 0 < R)
    (h : ∀ t, |t - t₀| ≤ R * l → |deriv k t| * (R + 1) ≤ ε) (ht : |t| ≤ R) :
    |deriv k (t₀ + l * t)| * (R + 1) ≤ ε ∧ |k (t₀ + l * t) - k t₀| ≤ ε * l := by
  have hlt : |t₀ + l * t - t₀| ≤ R * l := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hl, mul_comm]
    gcongr
  refine ⟨h _ hlt, ?_⟩
  have h1 := (convex_closedBall t₀ (R * l)).norm_image_sub_le_of_norm_deriv_le
    (𝕜 := ℝ) (f := k) (C := ε / (R + 1)) (x := t₀) (y := t₀ + l * t)
    (fun x _ => (hk.differentiable (by simp)).differentiableAt) (fun x hx => by
      rw [le_div_iff₀ (by positivity)]
      exact h x (by simpa [Real.dist_eq] using hx)) (mem_closedBall_self (by positivity))
      (by rwa [mem_closedBall, Real.dist_eq])
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
  have h0 : 0 ≤ ε := (by positivity : 0 ≤ |deriv k t₀| * (R + 1)).trans (h t₀ (by
    rw [sub_self, abs_zero]
    positivity))
  refine h1.trans ((mul_le_mul_of_nonneg_left hlt (by positivity)).trans ?_)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h2 : 0 ≤ ε * l := by positivity
  linarith

/-- A solution at the critical scale is a solution along a line of zeros, if its size is known. -/
private theorem isAlongZeros_of_le {M B K R ε : ℝ} (hM : 1 ≤ M) (hB : 0 < B)
    (hK : 2 * M + 12 * (B * M + 1) ≤ K) (hε : 0 < ε) (hR : 0 < R) (hk : ContDiff ℝ ∞ k)
    (hkR : ∀ t, |t| ≤ R → |deriv k t| * (R + 1) ≤ ε / 2 ∧ |k t - k 0| ≤ ε / 2 ∧
      |iteratedDeriv 2 k t| * R ≤ ε ∧ |deriv k t| ≤ 1 / 100)
    (h : IsSolutionOn 1 (rayFst k) (raySnd k) (ball 0 R) A α β)
    (hsize : ∀ p ∈ ball (0 : ℂ × ℂ) R, ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ B * (M + ‖p.2‖) ∧
      gradientSq A α p + gradientSq A β p ≤ B ∧ ∀ i j, |MovingField.curvature A i j p| ≤ B)
    (hzero : ∀ p ∈ ball (0 : ℂ × ℂ) R, 2 * M ≤ ‖p.2‖ →
      ‖conj (α p) * β p - raySnd k p‖ ≤ ‖p.2‖ / 16 ∧ ‖p.2‖ / 8 ≤ ‖α p‖ ^ 2)
    (hξ : ∃ ξ : ℂ × ℂ → ℝ, ContDiffOn ℝ ∞ ξ {p ∈ ball 0 R | K < ‖p.2‖} ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) R, K < ‖p.2‖ → α p * ‖p.2‖ = ‖α p‖ * p.2 * exp (I * ξ p)) :
    IsAlongZeros 1 (k 0) (-(I / 2)) K ε R (raySnd k) A α β := by
  have him : ∀ p ∈ ball (0 : ℂ × ℂ) R, |p.1.im| ≤ R ∧ |p.2.re| ≤ R := fun p hp => by
    rw [mem_ball_zero_iff] at hp
    exact ⟨(abs_im_le_norm _).trans ((norm_fst_le p).trans hp.le),
      (abs_re_le_norm _).trans ((norm_snd_le p).trans hp.le)⟩
  have hBM : B ≤ B * M := le_mul_of_one_le_right hB.le hM
  have hKx (x : ℝ) (hx : x ≤ K) (p : ℂ × ℂ) : x ≤ K * (1 + ‖p.2‖) := by
    have := mul_nonneg (show 0 ≤ K by linarith) (norm_nonneg p.2)
    linarith
  refine ⟨(contDiff_raySnd hk).contDiffOn, fun p hp => ?_, fun p hp x => ?_,
    ⟨rayFst k, h, fun p hp => (hkR _ (him p hp).1).2.1.trans (by linarith)⟩,
    fun p hp => ?_, fun p hp x => ?_, fun p hp x y => ?_, fun p hp hp' => ?_, hξ⟩
  · have h1 := (hkR _ (him p hp).1).1
    rw [norm_raySnd_sub, abs_mul]
    have h2 := mul_le_mul_of_nonneg_left (show |p.2.re| ≤ R + 1 by linarith [(him p hp).2])
      (abs_nonneg (deriv k p.1.im))
    linarith
  · refine (norm_fderiv_raySnd_sub_le hk p x).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    obtain ⟨h1, -, h2, -⟩ := hkR _ (him p hp).1
    have h3 := mul_le_mul_of_nonneg_left (him p hp).2 (abs_nonneg (iteratedDeriv 2 k p.1.im))
    have h4 := mul_le_mul_of_nonneg_left (show 1 ≤ R + 1 by linarith) (abs_nonneg (deriv k p.1.im))
    linarith
  · refine (hsize p hp).1.trans ?_
    have h3 : ‖p.2‖ ≤ M * ‖p.2‖ := le_mul_of_one_le_left (norm_nonneg _) hM
    have h4 := mul_le_mul_of_nonneg_left h3 hB.le
    have h5 := mul_le_mul_of_nonneg_right (show B * M ≤ K by linarith) (norm_nonneg p.2)
    linarith
  · have h1 := (hsize p hp).2.1
    have h2 : ∀ η : ℂ × ℂ → ℂ, gradientSq A η p ≤ B →
        ‖covariantDeriv A η p x‖ ≤ K * (1 + ‖p.2‖) * ‖x‖ := fun η hη => by
      refine (norm_covariantDeriv_apply_le A η p x).trans
        (mul_le_mul_of_nonneg_right (hKx _ ?_ p) (norm_nonneg x))
      have h3 := sum_norm_covariantDeriv_sq_le A η p
      have h4 : ∑ i, ‖covariantDeriv A η p (axis i)‖ ≤ 1 + B :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (by nlinarith [sq_nonneg (1 - B)])
      linarith
    exact ⟨h2 _ (by linarith [gradientSq_nonneg (A := A) (p := p) β]),
      h2 _ (by linarith [gradientSq_nonneg (A := A) (p := p) α])⟩
  · refine (abs_connectionCurvature_le (hsize p hp).2.2 x y).trans ?_
    have := hKx (12 * B) (by linarith) p
    gcongr
  · obtain ⟨h1, h2⟩ := hzero p hp (by linarith)
    have h3 : ‖-(I / 2)‖ = 1 / 2 := by simp
    rw [h3]
    refine ⟨?_, Eq.trans_le (by ring) h2⟩
    have h4 := norm_add_le (conj (α p) * β p - raySnd k p) (raySnd k p - -(I / 2) * conj p.2)
    rw [sub_add_sub_cancel, norm_raySnd_sub, abs_mul] at h4
    have h5 := mul_le_mul (hkR _ (him p hp).1).2.2.2 (abs_re_le_norm p.2) (abs_nonneg _)
      (by norm_num)
    linarith [norm_nonneg p.2]

/-- The scale at which solutions near a flat zero of the field are solutions along a line. -/
theorem scale_bounds {T : ℝ} (hT : 0 < T) (hκ : T ^ 3 ≤ κ) (hl : l = κ ^ (-(1 / 3) : ℝ)) :
    0 < l ∧ l ^ 3 * κ = 1 ∧ l * T ≤ 1 := by
  have hκ0 : 0 < κ := (by positivity : 0 < T ^ 3).trans_le hκ
  have hl0 : 0 < l := hl ▸ Real.rpow_pos_of_pos hκ0 _
  have hκl : l ^ 3 * κ = 1 := by
    rw [hl, ← Real.rpow_natCast, ← Real.rpow_mul hκ0.le]
    norm_num
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hκ0.ne']
  refine ⟨hl0, hκl, le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_⟩
  rw [mul_pow, one_pow, ← hκl]
  gcongr

/-- **Near a flat zero of the field** solutions are solutions along a line of zeros. -/
theorem exists_isAlongZeros : ∃ D₀ : ℝ, ∀ D, D₀ ≤ D → ∃ L δ : ℝ, 0 < δ ∧ ∀ C, ∃ K : ℝ, 0 < K ∧
    ∀ δ' R, 0 < δ' → δ' ≤ 1 → 0 < R → ∃ K' : ℝ, ∀ {κ l : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ}
      {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {b : ℂ}, K' ≤ κ → l = κ ^ (-(1 / 3) : ℝ) → ContDiff ℝ ∞ k →
      (∀ t, |t - b.im| < L + 1 → ∀ n, 1 ≤ n → n ≤ 4 → |iteratedDeriv n k t| ≤ δ) →
      (∀ t, |t - b.im| ≤ R * l → |deriv k t| * (R + 1) ≤ δ' / 2) → |k b.im| ≤ C * l →
      (∀ b' ∈ ball b 1, IsRaySolution D L κ (zoomProfile b'.im 1 k) (zoomForm b' 1 A)
        (zoomSection b' 1 α) (zoomSection b' 1 β)) →
      IsAlongZeros 1 (k b.im / l) (-(I / 2)) K δ' R (raySnd (zoomProfile b.im l k)) (zoomForm b l A)
        (zoomSection b l α) (zoomSection b l β) := by
  obtain ⟨D₀, H⟩ := exists_isRaySolutionTo
  obtain ⟨N₀, H'⟩ := IsRaySolutionTo.exists_zoom_le
  refine ⟨D₀, fun D hD => ?_⟩
  obtain ⟨L, δ, hL, hδ, hδ1, H⟩ := H D hD
  refine ⟨L, δ, hδ, fun C => ?_⟩
  obtain ⟨N, hN, H⟩ := H (C + 1)
  have hM1 : 1 ≤ max N N₀ := hN.trans (le_max_left _ _)
  have hNM : N ≤ max N N₀ := le_max_left _ _
  obtain ⟨B, hB, H'⟩ := H' _ (le_max_right N N₀) hM1
  generalize max N N₀ = M at *
  obtain ⟨K, hK⟩ : ∃ K, 2 * M + 12 * (B * M + 1) ≤ K := ⟨_, le_rfl⟩
  have hBM : 0 ≤ B * M := by positivity
  have hK0 : 0 < K := by linarith
  have hKM : 2 * M ≤ K := by linarith
  refine ⟨K, hK0, fun δ' R hδ' hδ'1 hR => ?_⟩
  refine ⟨(10 * (K + R + R / δ')) ^ 3, fun {κ l k α β A b} hκ hl hk hkδ hkR hC h => ?_⟩
  obtain ⟨hl0, hκl, hlT⟩ := scale_bounds (by positivity) hκ hl
  have hlK : l * K ≤ 1 / 10 := by
    have : 0 ≤ l * (R + R / δ') := by positivity
    linarith
  have hlR : l * R ≤ 1 / 10 := by
    have : 0 ≤ l * (K + R / δ') := by positivity
    linarith
  have hlδ : l * R ≤ δ' := by
    have h1 : l * (R / δ') ≤ 1 := by
      have : 0 ≤ l * (K + R) := by positivity
      have : 0 ≤ l * (R / δ') := by positivity
      linarith
    rwa [mul_div_assoc', div_le_one hδ'] at h1
  clear hlT hκ hl
  have hk1 (t : ℝ) (ht : |t| ≤ R) := abs_comp_sub_le hk hl0 hR hkR ht
  have hlx {x : ℝ} (hx : x ≤ R) : l * x ≤ 1 / 10 := (mul_le_mul_of_nonneg_left hx hl0.le).trans hlR
  have hto (x : ℂ) (hx : ‖x‖ < R) : IsRaySolutionTo D L (M * l) κ k A α β (b + l * x) := by
    have h2 : (b + l * x).im = b.im + l * x.im := by simp
    have h3 : |x.im| ≤ R := (abs_im_le_norm _).trans hx.le
    refine H hl0 hκl (mul_le_mul_of_nonneg_right hNM hl0.le) hk (fun t ht => hkδ t ?_) ?_ (h _ ?_)
    · rw [h2] at ht
      have h5 := abs_add_le (t - (b.im + l * x.im)) (l * x.im)
      rw [abs_mul, abs_of_pos hl0, show t - (b.im + l * x.im) + l * x.im = t - b.im by ring] at h5
      linarith [hlx h3]
    · rw [h2]
      have h5 := abs_add_le (k (b.im + l * x.im) - k b.im) (k b.im)
      rw [sub_add_cancel] at h5
      have h6 := mul_le_mul_of_nonneg_right (show δ' / 2 ≤ 1 by linarith) hl0.le
      linarith [(hk1 _ h3).2]
    · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hl0.le]
      linarith [hlx hx.le]
  have hkz : ContDiff ℝ ∞ (zoomProfile b.im l k) :=
    (hk.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const l
  have hk0 : zoomProfile b.im l k 0 = k b.im / l := by rw [zoomProfile, mul_zero, add_zero]
  have hb := h b (mem_ball_self one_pos)
  have hsize (p : ℂ × ℂ) (hp : p ∈ ball 0 R) := H' hl0 hκl hL (by
    have := mul_le_mul_of_nonneg_left hKM hl0.le
    linarith) (hto p.1 ((norm_fst_le p).trans_lt (mem_ball_zero_iff.1 hp))) (by
    linarith [hlx ((norm_snd_le p).trans (mem_ball_zero_iff.1 hp).le)])
  rw [← hk0]
  refine isAlongZeros_of_le hM1 hB hK hδ' hR hkz (fun t ht => ?_) ?_ (fun p hp => (hsize p hp).1)
    (fun p hp => (hsize p hp).2) (exists_phase_zoom hl0 hL (m := M * l) (by positivity)
      (by linarith) hK0.le (by linarith) ?_ hb hto)
  · have h1 := hkδ (b.im + l * t) (by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hl0]
      linarith [hlx ht])
    have h2 := h1 1 le_rfl (by norm_num)
    rw [iteratedDeriv_one] at h2
    rw [hk0, zoomProfile, ← sub_div, abs_div, abs_of_pos hl0, div_le_iff₀ hl0,
      deriv_zoomProfile hl0.ne', iteratedDeriv_two_zoomProfile hl0, abs_mul, abs_of_pos hl0]
    refine ⟨(hk1 t ht).1, (hk1 t ht).2, ?_, h2.trans hδ1⟩
    have h3 := mul_le_mul_of_nonneg_right ((h1 2 (by norm_num) (by norm_num)).trans hδ1)
      (show 0 ≤ l * R by positivity)
    linarith
  · have h1 := isSolutionOn_zoom hb.isSolutionOn hl0 0
    rw [zero_im, zoomProfile_zoomProfile, zoomForm_zoomForm, zoomSection_zoomSection _ zero_le_one,
      zoomSection_zoomSection _ zero_le_one, one_mul, hκl] at h1
    refine h1.mono fun p hp => ?_
    have h2 (z : ℂ) (hz : ‖z‖ ≤ ‖p‖) : ‖l • z‖ < 2 := by
      rw [norm_smul, Real.norm_of_nonneg hl0.le]
      linarith [hlx (hz.trans (mem_ball_zero_iff.1 hp).le)]
    rw [mem_preimage, Prod.mk_zero_zero, zero_add]
    exact ⟨mem_ball_zero_iff.2 ((h2 p.1 (norm_fst_le p)).trans_le hL),
      mem_ball_zero_iff.2 (h2 p.2 (norm_snd_le p))⟩
  · have := mul_le_mul_of_nonneg_left hKM hl0.le
    linarith

end SeibergWitten.FlatRay

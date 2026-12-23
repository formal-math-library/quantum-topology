/-
The uniqueness of gauges near an approximate solution.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.StartGauge
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# The uniqueness of gauges near an approximate solution

On the product of the line with a closed framed three-manifold let a pair be near an approximate
solution whose spinor has mass. Gauge transforms of the pair that are small variations of the
approximate solution, almost orthogonal to the gauge orbit, are almost the same. So they hardly
change in time if the pair and the approximate solution do not.

## Main results

* `SeibergWitten.VortexSurface.exists_abs_phase_sub_le`: two such gauges.
* `SeibergWitten.VortexSurface.exists_abs_deriv_phase_le`: pairs that do not change in time.
* `SeibergWitten.VortexSurface.exists_isGaugeVariation_abs_deriv_le`: gauges near a start.
-/

open Complex Manifold MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

private theorem abs_re_le_norm (q : ℍ[ℝ]) : |q.re| ≤ ‖q‖ := by
  simpa [Quaternion.inner_def] using abs_real_inner_le_norm q 1

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The self-dual part of the derivative of a gradient is of order one. -/
private theorem exists_norm_im_le [CompactSpace Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) : ∃ c, 0 ≤ c ∧
      ∀ x : ℝ → Y → ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × Y => x z.1 z.2) →
        ∀ t y, ‖(∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e x t y)) t y
          (unit k)).im‖ ≤ c * ‖pathGradient e x t y‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_pathDerivs_sub_le he ℝ
  refine ⟨32 * C, by positivity, fun x hx t y => ?_⟩
  set D : Fin 4 → Fin 4 → ℝ := fun k l => pathDerivs e x [k, l] t y
  have h1 (k : Fin 4) := pathDeriv_sum_clm (e := e)
    (fun l => ContinuousLinearMap.toSpanSingleton ℝ (star (unit l)))
      (f := fun l t y => pathDeriv e x t y (unit l)) (fun l => contMDiff_pathDeriv he hx (unit l))
        t y (unit k)
  have h2 (t : ℝ) (y : Y) : star (pathGradient e x t y) =
      ∑ l, ContinuousLinearMap.toSpanSingleton ℝ (star (unit l)) (pathDeriv e x t y (unit l)) := by
    simp [pathGradient, star_sum]
  have h3 (q : ℍ[ℝ]) : q.im = (1 / 2 : ℝ) • (q - star q) := by
    ext <;> simp <;> ring
  have h4 : ∑ k, unit k * pathDeriv e (fun t y => star (pathGradient e x t y)) t y (unit k) =
      ∑ k, ∑ l, D k l • (unit k * star (unit l)) := by
    simp only [h2, h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact mul_smul_comm (D k l) (unit k) (star (unit l))
  have h5 : star (∑ k, ∑ l, D k l • (unit k * star (unit l))) =
      ∑ k, ∑ l, D l k • (unit k * star (unit l)) := by
    rw [star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => (star_sum _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [Quaternion.star_smul, star_mul, star_star]
  have h6 (k l : Fin 4) : ‖(D k l - D l k) • (unit k * star (unit l))‖ ≤
      C * (4 * ‖pathGradient e x t y‖) := by
    rw [norm_smul, norm_mul, norm_star, norm_unit, norm_unit, mul_one, mul_one]
    exact (h x k l hx t y).trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun l _ =>
      abs_pathDeriv_le_norm_pathGradient x t y l).trans_eq (by simp)) hC)
  rw [h3, h4, h5, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← sub_smul]
  have h7 := norm_sum_le_of_le _ fun k (_ : k ∈ Finset.univ) =>
    norm_sum_le_of_le _ fun l (_ : l ∈ Finset.univ) => h6 k l
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  rw [norm_smul]
  norm_num at h7 ⊢
  linarith

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
  [BorelSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

/-- **Nearly orthogonal gauges are almost unique** if the spinor has mass. -/
theorem exists_abs_phase_sub_le (K : ℝ) : ∃ C δ Λ₀ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (Λ : ℝ → Y → ℝ) (A φ A' φ' : ℝ → Y → ℍ[ℝ]) (θ₁ θ₂ : ℝ → Y → ℝ) (V₁ V₂ : ℝ → Y → SpinorPair)
      (η : ℝ), IsSlowScale e K Λ₀ Λ → HasScaleMass K Λ φ e →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      IsGaugeVariation he u A φ A' φ' θ₁ V₁ → IsGaugeVariation he u A φ A' φ' θ₂ V₂ →
      (∀ t y, ‖φ t y‖ ≤ K * Λ t y ∧ ‖V₁ t y‖ ≤ δ * Λ t y ∧ |θ₂ t y - θ₁ t y| ≤ δ ∧
        |(pathHessian he u 1 A φ V₁ t y).fst.re| ≤ η ∧
        |(pathHessian he u 1 A φ V₂ t y).fst.re| ≤ η) → (∃ M, ∀ t y, ‖V₂ t y‖ ≤ M) →
      ∀ t y, |θ₂ t y - θ₁ t y| ≤ C * η ∧
        ‖pathGradient e (fun t y => θ₂ t y - θ₁ t y) t y‖ ≤ C * η * Λ t y := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨c₀, hc₀⟩ := isCompact_univ.exists_bound_of_continuousOn (f := sliceTerm u 0 he)
    (contMDiff_sliceTerm_of_direction hn ⟨contMDiff_const, contMDiff_const⟩).continuous.continuousOn
  obtain ⟨c₁, hc₁, h₁⟩ := exists_norm_im_le he
  obtain ⟨C, Λ₁, hC, H⟩ := exists_norm_sq_le_of_hasScaleMass he K (|c₀| + c₁)
  obtain ⟨k, hk⟩ : ∃ k, k = |K| + 1 := ⟨_, rfl⟩
  have hk1 : 1 ≤ k := by linarith [abs_nonneg K]
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ > 0, δ ≤ 1 ∧ 4 * (C + 1) * (k * (1 + 2 * k)) * δ ≤ 1 :=
    ⟨min 1 (1 / (4 * (C + 1) * (k * (1 + 2 * k)))), by positivity, min_le_left _ _, by
      rw [← le_div_iff₀' (by positivity)]
      exact min_le_right _ _⟩
  refine ⟨4 * (C + 1), δ, max Λ₁ (max 1 (8 * (C + 1) * (|c₀| * k))), by positivity, hδ0,
    fun Λ A φ A' φ' θ₁ θ₂ V₁ V₂ η hΛ hm hφ h h' hV ⟨M, hM⟩ => ?_⟩
  have hΛ1 (t : ℝ) (y : Y) : 1 ≤ Λ t y ∧ 8 * (C + 1) * (|c₀| * k) ≤ Λ t y :=
    max_le_iff.1 ((le_max_right _ _).trans (hΛ.le t y))
  have hΛ0 (t : ℝ) (y : Y) : 0 < Λ t y := one_pos.trans_le (hΛ1 t y).1
  obtain ⟨x, hx⟩ : ∃ x : ℝ → Y → ℝ, x = fun t y => θ₂ t y - θ₁ t y := ⟨_, rfl⟩
  have hxs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => x p.1 p.2 :=
    hx ▸ h'.contMDiff_phase.sub h.contMDiff_phase
  obtain ⟨p, hp⟩ : ∃ p : ℝ → Y → ℍ[ℝ], p = fun t y => star (pathGradient e x t y) := ⟨_, rfl⟩
  have hps : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun q : ℝ × Y => p q.1 q.2 :=
    hp ▸ contMDiff_star_quaternion (contMDiff_pathGradient he hxs)
  -- the difference of the variations
  obtain ⟨D, hD⟩ : ∃ D : ℝ → Y → SpinorPair, D = fun t y => V₂ t y - V₁ t y := ⟨_, rfl⟩
  have hDs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun q : ℝ × Y => D q.1 q.2 :=
    hD ▸ h'.contMDiff_variation.sub h.contMDiff_variation
  have hD1 (t : ℝ) (y : Y) : (D t y).fst = p t y := by
    have h3 := pathGradient_add (e := e) (h.contMDiff_phase.mdifferentiableAt (x := (t, y))
      (by simp)) (hxs.mdifferentiableAt (by simp))
    simp only [hx, add_sub_cancel] at h3
    have h4 : (2 : ℝ) • (star (V₂ t y).fst - star (V₁ t y).fst) =
        (2 : ℝ) • (pathGradient e θ₂ t y - pathGradient e θ₁ t y) := by
      rw [two_smul, two_smul, ← two_mul, ← two_mul, mul_sub, mul_sub,
        ← sub_sub_sub_cancel_left _ _ (A t y), ← h.form_eq, ← h'.form_eq]
      abel
    rw [hD, hp, hx, WithLp.sub_fst, ← star_star ((V₂ t y).fst - _), star_sub,
      smul_right_injective _ two_ne_zero h4, h3, add_sub_cancel_left]
  have hD2 (t : ℝ) (y : Y) : |‖φ t y‖ ^ 2 * x t y + ⟪(D t y).snd, φ t y * imQ (direction he u y)⟫| ≤
      |x t y| * ‖φ t y‖ * (‖(V₁ t y).snd‖ + 2 * |x t y| * ‖φ t y + (V₁ t y).snd‖) ∧
        ‖(D t y).snd‖ ≤ 2 * |x t y| * ‖φ t y + (V₁ t y).snd‖ := by
    have hn1 := direction_sq_add_sq_add_sq he u (hu0 y)
    have hx1 : |x t y| ≤ 1 := hx ▸ (hV t y).2.2.1.trans hδ1
    have h2 : φ t y + (V₂ t y).snd =
        spinorSMul (direction he u y) (exp (I * x t y)) (φ t y + (V₁ t y).snd) := by
      rw [← h.spinor_eq, ← h'.spinor_eq, spinorSMul_spinorSMul hn1, ← exp_add, hx]
      push_cast
      ring_nf
    have h3 : (D t y).snd =
        spinorSMul (direction he u y) (exp (I * x t y)) (φ t y + (V₁ t y).snd) -
          (φ t y + (V₁ t y).snd) := by
      rw [← h2, hD, WithLp.sub_snd, add_sub_add_left_eq_sub]
    refine ⟨?_, h3 ▸ norm_spinorSMul_exp_sub_le hn1 _ _⟩
    have h4 := abs_newton_le hn1 (s := -x t y) (t := 0) (by rwa [abs_neg]) (by simp) (φ t y)
      (φ t y + (V₁ t y).snd)
    have h5 : spinorSMul (direction he u y) I (φ t y) = -(φ t y * imQ (direction he u y)) := by
      simp [spinorSMul]
    have h6 (q : ℍ[ℝ]) : spinorSMul (direction he u y) (exp ((0 : ℝ) * I)) q = q := by
      simp [spinorSMul]
    rw [h5, h6, zero_sub, neg_neg, mul_comm _ I, ← h3, inner_neg_left, mul_neg, ← neg_add, abs_neg,
      abs_neg, add_sub_cancel_left, abs_zero, mul_zero, zero_mul, add_zero, real_inner_comm] at h4
    exact h4
  have hD3 (t : ℝ) (y : Y) : |(∑ k, unit k * pathDeriv e p t y (unit k)).re - ‖φ t y‖ ^ 2 * x t y| ≤
      2 * η + |c₀| * ‖D t y‖ +
        |‖φ t y‖ ^ 2 * x t y + ⟪(D t y).snd, φ t y * imQ (direction he u y)⟫| := by
    have h2 (k : Fin 4) : (unit k).im + ((1 * (unit k).re : ℝ) : ℍ[ℝ]) = unit k := by
      rw [one_mul, add_comm, Quaternion.re_add_im]
    have h3 := pathHessian_fst (he := he) (u := u) (A := A) (φ := φ) (s := 1)
      (hDs.mdifferentiableAt (x := (t, y)) (by simp))
    have h4 := congrArg (fun V : SpinorPair => V.fst.re) (pathHessian_sub (he := he) (u := u)
      (s := 1) (A := A) (φ := φ) (h'.contMDiff_variation.mdifferentiableAt (x := (t, y)) (by simp))
        (h.contMDiff_variation.mdifferentiableAt (by simp)))
    have h5 := congrArg (fun q : ℍ[ℝ] => q.re) h3
    simp only [h2, hD1, Quaternion.re_add, ← Quaternion.inner_def, WithLp.sub_fst,
      Quaternion.re_sub] at h4 h5
    have h6 := (abs_re_le_norm _).trans ((WithLp.norm_fst_le _ _).trans
      (((sliceTerm u 0 he y).le_opNorm (D t y)).trans (mul_le_mul_of_nonneg_right
        ((hc₀ y trivial).trans (le_abs_self c₀)) (norm_nonneg _))))
    rw [← hD] at h4
    obtain ⟨-, -, -, h7, h8⟩ := hV t y
    rw [abs_le] at h6 h7 h8
    have h9 := neg_abs_le (‖φ t y‖ ^ 2 * x t y + ⟪(D t y).snd, φ t y * imQ (direction he u y)⟫)
    have h10 := le_abs_self (‖φ t y‖ ^ 2 * x t y + ⟪(D t y).snd, φ t y * imQ (direction he u y)⟫)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have key (S : ℝ) (hS : ∀ t y, |x t y| ≤ S) (t : ℝ) (y : Y) :
      |x t y| ≤ S / 2 + 2 * (C + 1) * η ∧ ‖p t y‖ ≤ (S / 2 + 2 * (C + 1) * η) * Λ t y := by
    obtain ⟨B, hB⟩ : ∃ B, B = S / (2 * (C + 1)) + 2 * η := ⟨_, rfl⟩
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hV t y).2.2.2.1
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS t y)
    have hB0 : 0 ≤ B := hB ▸ by positivity
    have h2 := H B φ p Λ x (hΛ.mono (le_max_left _ _)) hφ hps hxs hm (fun t y => ⟨(hV t y).1, by
      simpa [hp] using mul_nonneg hB0 (hΛ0 t y).le, ?_⟩) ?_ t y
    · have h3 : C * (B * Λ t y) ^ 2 ≤ ((C + 1) * (B * Λ t y)) ^ 2 := by
        rw [mul_pow (C + 1)]
        exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      have h4 : (C + 1) * B = S / 2 + 2 * (C + 1) * η := by
        rw [hB]
        field_simp
      have h5 : ‖p t y‖ ≤ (C + 1) * (B * Λ t y) :=
        le_of_sq_le_sq (by linarith [sq_nonneg (Λ t y * x t y)]) (by
          have := hΛ0 t y
          positivity)
      have h6 : |Λ t y * x t y| ≤ (C + 1) * (B * Λ t y) :=
        abs_le_of_sq_le_sq (by linarith [sq_nonneg ‖p t y‖]) (by
          have := hΛ0 t y
          positivity)
      rw [abs_mul, abs_of_pos (hΛ0 t y)] at h6
      rw [← h4]
      exact ⟨le_of_mul_le_mul_left (h6.trans_eq (by ring)) (hΛ0 t y), h5.trans_eq (by ring)⟩
    · have h3 (q : ℍ[ℝ]) (r : ℝ) : ‖q - (r : ℍ[ℝ])‖ ≤ |q.re - r| + ‖q.im‖ := by
        have h4 : q - (r : ℍ[ℝ]) = ((q.re - r : ℝ) : ℍ[ℝ]) + q.im := by
          ext <;> simp
        rw [h4]
        exact (norm_add_le _ _).trans_eq (by rw [Quaternion.norm_coe, Real.norm_eq_abs])
      have h4 := h₁ x hxs t y
      rw [← norm_star (pathGradient e x t y),
        ← show p t y = star (pathGradient e x t y) from hp ▸ rfl, ← hp] at h4
      have h5 : ‖D t y‖ ≤ ‖p t y‖ + ‖(D t y).snd‖ := by
        have h5 := norm_add_le (WithLp.toLp 2 ((D t y).fst, 0) : SpinorPair)
          (WithLp.toLp 2 (0, (D t y).snd))
        rw [WithLp.norm_toLp_fst, WithLp.norm_toLp_snd, ← WithLp.toLp_add, Prod.mk_add_mk, add_zero,
          zero_add, hD1] at h5
        rwa [← hD1] at h5 ⊢
      obtain ⟨h6, h7⟩ := hD2 t y
      obtain ⟨h8, h9, h10, -⟩ := hV t y
      have h11 := hD3 t y
      have h12 : K * Λ t y ≤ |K| * Λ t y :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (hΛ0 t y).le
      have h13 := (WithLp.norm_snd_le _ _).trans h9
      have h14 : δ * Λ t y ≤ Λ t y := mul_le_of_le_one_left (hΛ0 t y).le hδ1
      have h15 : ‖φ t y‖ ≤ k * Λ t y := by rw [hk]; linarith [hΛ0 t y]
      have h16 : ‖φ t y + (V₁ t y).snd‖ ≤ k * Λ t y :=
        (norm_add_le _ _).trans (by rw [hk]; linarith)
      rw [← show x t y = θ₂ t y - θ₁ t y from hx ▸ rfl] at h10
      obtain ⟨h17, h18⟩ := hΛ1 t y
      refine (h3 _ _).trans ?_
      have hx0 := abs_nonneg (x t y)
      have h19 : |x t y| * ‖φ t y‖ * (‖(V₁ t y).snd‖ + 2 * |x t y| * ‖φ t y + (V₁ t y).snd‖) ≤
          |x t y| * (k * Λ t y) * (δ * Λ t y + 2 * δ * (k * Λ t y)) := by
        gcongr
      have h20 : |c₀| * ‖D t y‖ ≤ |c₀| * ‖p t y‖ + |c₀| * (2 * |x t y| * (k * Λ t y)) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right (h7.trans
          (mul_le_mul_of_nonneg_left h16 (by positivity))) _)) (abs_nonneg _)
      have h21 : |x t y| * Λ t y ^ 2 ≤ S * Λ t y ^ 2 :=
        mul_le_mul_of_nonneg_right (hS t y) (sq_nonneg _)
      have h22 := mul_le_mul_of_nonneg_right h18 (mul_nonneg hx0 (hΛ0 t y).le)
      have h23 := mul_le_mul_of_nonneg_right hδ (mul_nonneg hx0 (sq_nonneg (Λ t y)))
      have h24 : |c₀| * (2 * |x t y| * (k * Λ t y)) + |x t y| * (k * Λ t y) *
          (δ * Λ t y + 2 * δ * (k * Λ t y)) ≤ S / (2 * (C + 1)) * Λ t y ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have h25 : 2 * η * 1 ≤ 2 * η * Λ t y ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ h17) (by positivity)
      have h26 : 0 ≤ (|c₀| + c₁) * |x t y| := by positivity
      rw [hB]
      linarith
    · have := isFiniteMeasure_frameVolume he
      obtain ⟨L, hL⟩ := hΛ.exists_le
      have h3 (t : ℝ) (y : Y) : ‖p t y‖ ≤ M + δ * L := by
        rw [← hD1, hD]
        exact (WithLp.norm_fst_le _ _).trans ((norm_sub_le _ _).trans (add_le_add (hM t y)
          ((hV t y).2.1.trans (mul_le_mul_of_nonneg_left (hL t y) hδ0.le))))
      have h4 : Continuous fun z : ℝ × Y => (1 + z.1 ^ 2) ^ 2 := by fun_prop
      refine ((integrable_inv_one_add_sq.comp_fst (frameVolume e)).const_mul
        ((M + δ * L) ^ 2 + S ^ 2)).mono' (((hps.continuous.norm.pow 2).add
          (hxs.continuous.pow 2)).div h4 fun z => by positivity).aestronglyMeasurable
            (ae_of_all _ fun z => ?_)
      have h5 : 1 + z.1 ^ 2 ≤ (1 + z.1 ^ 2) ^ 2 := le_self_pow₀ (by nlinarith) two_ne_zero
      have h6 := pow_le_pow_left₀ (norm_nonneg _) (h3 z.1 z.2) 2
      have h7 := pow_le_pow_left₀ (abs_nonneg _) (hS z.1 z.2) 2
      rw [sq_abs] at h7
      rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv]
      gcongr
  -- the largest difference
  have hbdd : BddAbove (range fun q : ℝ × Y => |x q.1 q.2|) :=
    ⟨δ, forall_mem_range.2 fun q => hx ▸ (hV q.1 q.2).2.2.1⟩
  intro t y
  have hS (t : ℝ) (y : Y) : |x t y| ≤ ⨆ q : ℝ × Y, |x q.1 q.2| := le_ciSup hbdd (t, y)
  have : Nonempty (ℝ × Y) := ⟨(t, y)⟩
  have h2 : ⨆ q : ℝ × Y, |x q.1 q.2| ≤ (⨆ q : ℝ × Y, |x q.1 q.2|) / 2 + 2 * (C + 1) * η :=
    ciSup_le fun q => (key _ hS q.1 q.2).1
  obtain ⟨h3, h4⟩ := key _ hS t y
  rw [← hx, ← show x t y = θ₂ t y - θ₁ t y from hx ▸ rfl]
  refine ⟨by linarith, ?_⟩
  rw [← norm_star, ← show p t y = star (pathGradient e x t y) from hp ▸ rfl]
  exact h4.trans (mul_le_mul_of_nonneg_right (by linarith) (hΛ0 t y).le)

/-- **The gauge of a pair that does not change in time** hardly changes in time if it is nearly
orthogonal. -/
theorem exists_abs_deriv_phase_le (K : ℝ) : ∃ δ Λ₀ : ℝ, 0 < δ ∧ ∀ (Λ : ℝ → Y → ℝ)
    (A φ A' φ' : Y → ℍ[ℝ]), IsSlowScale e K Λ₀ Λ → HasScaleMass K Λ (fun _ => φ) e →
      Continuous A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → Continuous A' →
      (∀ t y, ‖φ y‖ ≤ K * Λ t y) → ∀ η : ℝ, 0 < η → ∃ η' : ℝ, 0 < η' ∧
      ∀ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair),
        IsGaugeVariation he u (fun _ => A) (fun _ => φ) (fun _ => A') (fun _ => φ') θ V →
        (∀ t y, ‖V t y‖ ≤ δ * Λ t y ∧
          |(pathHessian he u 1 (fun _ => A) (fun _ => φ) V t y).fst.re| ≤ η') →
        ∀ t y, |deriv (fun s => θ s y) t| ≤ η := by
  obtain ⟨C, δ, Λ₀, hC, hδ, H⟩ := exists_abs_phase_sub_le (he := he) hu hu0 K
  refine ⟨δ, Λ₀, hδ, fun Λ A φ A' φ' hΛ hm hA hφ hA' hK η hη => ?_⟩
  obtain ⟨L, hL⟩ := hΛ.exists_le
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hA'.sub hA).continuousOn
  obtain ⟨N, hN, hMN⟩ : ∃ N > 0, |M| + 2 * δ * |L| ≤ N := ⟨|M| + 2 * δ * |L| + 1, by positivity,
    by linarith⟩
  obtain ⟨c, hc, hcN⟩ : ∃ c > 0, N * c ≤ δ := ⟨δ / N, by positivity, (mul_div_cancel₀ _ hN.ne').le⟩
  refine ⟨η / (C * (1 / c + |L|)), by positivity, fun θ V h hV t y => ?_⟩
  have hd (t : ℝ) (y : Y) : |deriv (fun s => θ s y) t| ≤ N := by
    have h1 := congrArg (fun q : ℍ[ℝ] => q.re) (h.form_eq t y)
    simp only [pathGradient_eq, two_mul, Quaternion.re_sub, Quaternion.re_add, Quaternion.re_coe,
      imQ_re, Quaternion.re_star, add_zero] at h1
    have h2 := (abs_re_le_norm _).trans (hM y trivial)
    have h3 := (abs_re_le_norm _).trans ((WithLp.norm_fst_le _ _).trans ((hV t y).1.trans
      (mul_le_mul_of_nonneg_left ((hL t y).trans (le_abs_self L)) hδ.le)))
    rw [Pi.sub_apply, Quaternion.re_sub] at h2
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [le_abs_self M]
  have hθ (y : Y) : Differentiable ℝ fun s => θ s y :=
    (contMDiff_iff_contDiff.1 (h.contMDiff_phase.comp
      (contMDiff_id.prodMk contMDiff_const))).differentiable (by simp)
  -- the translates
  have key (s : ℝ) (hs : s ∈ Icc 0 c) : |θ (s + t) y - θ t y| ≤ C * (η / (C * (1 / c + |L|))) ∧
      |deriv (fun s => θ s y) (s + t) - deriv (fun s => θ s y) t| ≤
        C * (η / (C * (1 / c + |L|))) * |L| := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × Y => (s + p.1, p.2) :=
      (contMDiff_const.add contMDiff_fst).prodMk contMDiff_snd
    have h2 := H Λ (fun _ => A) (fun _ => φ) (fun _ => A') (fun _ => φ') θ (fun r => θ (s + r)) V
      (fun r => V (s + r)) _ hΛ hm (hφ.comp contMDiff_snd) h ⟨h.contMDiff_phase.comp h1,
        h.contMDiff_variation.comp h1, fun t y => ?_, fun t y => h.spinor_eq (s + t) y⟩
      (fun t y => ⟨hK t y, (hV t y).1, ?_, (hV t y).2, ?_⟩) ⟨δ * L, fun t y => (hV _ y).1.trans
        (mul_le_mul_of_nonneg_left (hL _ y) hδ.le)⟩ t y
    · refine ⟨h2.1, ?_⟩
      have h3 := (abs_re_le_norm _).trans (h2.2.trans (mul_le_mul_of_nonneg_left
        ((hL t y).trans (le_abs_self L)) (by positivity)))
      have h4 := (((hθ y (s + t)).hasDerivAt.comp_const_add s t).sub (hθ y t).hasDerivAt).deriv
      rw [pathGradient_eq, Quaternion.re_add, Quaternion.re_coe, imQ_re, add_zero] at h3
      exact h4 ▸ h3
    · have h3 : pathGradient e (fun r => θ (s + r)) t y = pathGradient e θ (s + t) y := by
        simp only [pathGradient, pathDeriv_comp_add]
      rw [h3]
      exact h.form_eq (s + t) y
    · have h3 := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le (f := fun s => θ s y)
        (fun r _ => hθ y r) (fun r _ => hd r y) (mem_univ t) (mem_univ (s + t))
      rw [add_sub_cancel_right, Real.norm_of_nonneg hs.1] at h3
      exact h3.trans ((mul_le_mul_of_nonneg_left hs.2 hN.le).trans hcN)
    · have h3 : pathHessian he u 1 (fun _ => A) (fun _ => φ) (fun r => V (s + r)) t y =
          pathHessian he u 1 (fun _ => A) (fun _ => φ) V (s + t) y := by
        simp only [pathHessian, pathDeriv_comp_add]
      rw [h3]
      exact (hV _ y).2
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_deriv_eq_slope (fun s => θ s y) (lt_add_of_pos_right t hc)
    (hθ y).continuous.continuousOn (hθ y).differentiableOn
  have h1 := (key c ⟨hc.le, le_rfl⟩).1
  have h2 := (key (r - t) ⟨by linarith, by linarith⟩).2
  rw [sub_add_cancel, hr, add_sub_cancel_left] at h2
  rw [add_comm c t] at h1
  have h3 := abs_sub_abs_le_abs_sub (deriv (fun s => θ s y) t) ((θ (t + c) y - θ t y) / c)
  rw [abs_sub_comm, abs_div, abs_of_pos hc] at h3
  have h4 := div_le_div_of_nonneg_right h1 hc.le
  have h5 : C * (η / (C * (1 / c + |L|))) / c + C * (η / (C * (1 / c + |L|))) * |L| = η := by
    field_simp
  linarith

/-- **Gauges near a start** that hardly change in time if the pairs do not. -/
theorem exists_isGaugeVariation_abs_deriv_le (K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧
    ∀ τ : ℝ, 0 < τ → 4 * τ ≤ 1 → ∃ ρ₀ : ℝ, ∀ (ρ : ℝ) (v m w : ℝ → Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ)
      {k : ℕ} (W : Fin k → ℝ → Y → SpinorPair) (A φ A' φ' : ℝ → Y → ℍ[ℝ]), ρ₀ ≤ ρ →
      IsMovingStart he u w v m K τ ρ χ W A φ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A' p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ' p.1 p.2) →
      (∀ t y, ‖pathError he u w A' φ' t y‖ ≤ ε * localScale w (ρ ^ 2) t y ^ 2 ∧
        ‖A' t y - A t y‖ ≤ ε * localScale w (ρ ^ 2) t y ∧
        ‖φ' t y - φ t y‖ ≤ ε * localScale w (ρ ^ 2) t y) → ∀ η : ℝ, 0 < η →
      ∃ (θ : ℝ → Y → ℝ) (V : ℝ → Y → SpinorPair), IsGaugeVariation he u A φ A' φ' θ V ∧
        (∀ t y, ‖V t y‖ ≤ δ * localScale w (ρ ^ 2) t y ∧
          |(pathHessian he u 1 A φ V t y).fst.re| ≤ η) ∧
        ((∀ t, A t = A 0 ∧ φ t = φ 0 ∧ A' t = A' 0 ∧ φ' t = φ' 0) →
          ∀ t y, |deriv (fun s => θ s y) t| ≤ η) := by
  obtain ⟨δ₁, Λ₀, hδ₁, H₁⟩ := exists_abs_deriv_phase_le (he := he) hu hu0 (2 * |K|)
  obtain ⟨ε, hε, H⟩ := exists_isGaugeVariation_of_isMovingStart (he := he) hu hu0 K
    (lt_min hδ hδ₁)
  refine ⟨ε, hε, fun τ hτ hτ1 => ?_⟩
  obtain ⟨ρ₁, H⟩ := H τ hτ hτ1
  obtain ⟨ρ₂, H2⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (y := 2 / 3) (by norm_num)).eventually_ge_atTop Λ₀)
  refine ⟨max 1 (max ρ₁ ρ₂), fun ρ v m w χ k W A φ A' φ' hρ h hA' hφ' hd η hη => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ1, hρ₁, hρ₂⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hΛ0 (t : ℝ) (y : Y) : 0 < localScale w (ρ ^ 2) t y := localScale_pos (by positivity)
  by_cases hs : ∀ t, A t = A 0 ∧ φ t = φ 0 ∧ A' t = A' 0 ∧ φ' t = φ' 0
  · obtain ⟨A, rfl⟩ : ∃ A₀, A = fun _ => A₀ := ⟨A 0, funext fun t => (hs t).1⟩
    obtain ⟨φ, rfl⟩ : ∃ φ₀, φ = fun _ => φ₀ := ⟨φ 0, funext fun t => (hs t).2.1⟩
    obtain ⟨A', rfl⟩ : ∃ A₀, A' = fun _ => A₀ := ⟨A' 0, funext fun t => (hs t).2.2.1⟩
    obtain ⟨φ', rfl⟩ : ∃ φ₀, φ' = fun _ => φ₀ := ⟨φ' 0, funext fun t => (hs t).2.2.2⟩
    have hK : K ≤ 2 * |K| := by linarith [le_abs_self K, abs_nonneg K]
    have hw := h.contMDiff_perturbation
    have hY {f : Y → ℍ[ℝ]} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × Y => f p.2) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f :=
      hf.comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    obtain ⟨η', hη', H₁⟩ := H₁ (localScale w (ρ ^ 2)) A φ A' φ'
      ⟨contMDiff_localScale (by positivity) hw, fun t y => (H2 ρ hρ₂).trans
        (rpow_le_localScale_sq hρ0.le), ⟨_, fun t y => localScale_le_mul hρ1
          (h.norm_perturbation_le t y)⟩, ρ ^ 2, fun t y => ⟨le_localScale_pow_three (sq_nonneg ρ),
            fun i => (localScale_mul_abs_pathDeriv_le (by positivity) hw
              (h.norm_pathDeriv_le t y i)).trans (mul_le_mul_of_nonneg_right
                (by linarith [le_abs_self K]) (sq_nonneg ρ))⟩⟩
      (fun f hf => (h.pathMean_scale_le f hf).trans (mul_le_mul_of_nonneg_right hK
        (by positivity))) (hY h.contMDiff_form).continuous (hY h.contMDiff_spinor)
      (hY hA').continuous (fun t y => (h.norm_spinor_le t y).trans
        (mul_le_mul_of_nonneg_right hK (hΛ0 t y).le)) η hη
    obtain ⟨θ, V, h1, h2⟩ := H ρ v m w χ W _ _ _ _ hρ₁ h hA' hφ' hd (min η η') (lt_min hη hη')
    exact ⟨θ, V, h1, fun t y => ⟨(h2 t y).1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (hΛ0 t y).le), (h2 t y).2.trans (min_le_left _ _)⟩, fun _ => H₁ θ V h1 fun t y =>
        ⟨(h2 t y).1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hΛ0 t y).le),
          (h2 t y).2.trans (min_le_right _ _)⟩⟩
  · obtain ⟨θ, V, h1, h2⟩ := H ρ v m w χ W A φ A' φ' hρ₁ h hA' hφ' hd η hη
    exact ⟨θ, V, h1, fun t y => ⟨(h2 t y).1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      (hΛ0 t y).le), (h2 t y).2⟩, fun h => (hs h).elim⟩

end SeibergWitten.VortexSurface

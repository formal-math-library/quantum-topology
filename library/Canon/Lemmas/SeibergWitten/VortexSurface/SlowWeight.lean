/-
Weights on the line that change slowly, and their products with variations.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FixesTime
import Canon.Lemmas.SeibergWitten.VortexSurface.LocalMeans
import Canon.Lemmas.SeibergWitten.VortexSurface.PathMean
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules
import Canon.Lemmas.SeibergWitten.VortexSurface.WindowNorms
import Canon.Lemmas.SeibergWitten.VortexSurface.Windows

/-!
# Weights that change slowly

Variations on the product of the line with a closed three-manifold need not be in `L²`. We multiply
them with weights that decay slowly away from a given time.

## Main results

* `SeibergWitten.VortexSurface.abs_integral_inner_smul_le`: products with a field that is zero at
  large times.
* `SeibergWitten.VortexSurface.pathMean_deriv_smul_le`: the derivative of a weight.
* `SeibergWitten.VortexSurface.windowFour_le_two_mul`: norms on intervals.
* `SeibergWitten.VortexSurface.exists_weight_of_lt`: the weights.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Functions that decay slowly away from `s` and vanish far away. -/
private theorem exists_weight : ∃ M : ℝ, 0 ≤ M ∧ ∀ κ l s : ℝ, 0 ≤ κ → 1 ≤ l → ∃ b : ℝ → ℝ,
    ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ t, b t ∈ Set.Icc 0 1) ∧
      (∀ t, 2 * l ≤ |t - s| → b t = 0) ∧
        (∀ t, |t - s| ≤ l → Real.exp (-(κ * (1 + |t - s|))) ≤ b t) ∧
        (∀ t, |deriv b t| ≤ κ * b t + M * Real.exp (-(κ * l))) ∧
        (M ≤ l → κ * ∫ t, (b t ^ 2 + deriv b t ^ 2) ≤ 1 + (κ + 1) ^ 2) := by
  let β : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hβ : ContDiff ℝ ∞ β := β.contDiff
  obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖deriv β t‖ ≤ M :=
    (hβ.continuous_deriv (by simp)).bounded_above_of_compact_support β.hasCompactSupport.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, fun κ l s hκ hl => ?_⟩
  have hl0 : 0 < l := by linarith
  have h1 (t : ℝ) : 0 < 1 + (t - s) ^ 2 := by positivity
  have h2 (t : ℝ) : |t - s| ≤ √(1 + (t - s) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => Real.exp (-(κ * √(1 + (t - s) ^ 2))) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t => β (l⁻¹ * (t - s)) := ⟨_, rfl⟩
  have hfs : ContDiff ℝ ∞ f := by
    rw [hf]
    exact (contDiff_const.mul ((contDiff_const.add ((contDiff_id.sub contDiff_const).pow 2)).sqrt
      fun t => (h1 t).ne')).neg.exp
  have hgs : ContDiff ℝ ∞ g := by
    rw [hg]
    exact hβ.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hf0 (t : ℝ) : 0 < f t := by rw [hf]; positivity
  have hf1 (t : ℝ) : f t ≤ 1 := by
    rw [hf]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hg1 (t : ℝ) : g t ∈ Set.Icc 0 1 := by rw [hg]; exact ⟨β.nonneg, β.le_one⟩
  have hfd (t : ℝ) : |deriv f t| ≤ κ * f t := by
    have h3 : HasDerivAt (fun t => √(1 + (t - s) ^ 2)) ((2 * (t - s)) / (2 * √(1 + (t - s) ^ 2)))
        t := by
      have h4 := (((hasDerivAt_id t).sub_const s).pow 2).const_add 1
      simpa using h4.sqrt (h1 t).ne'
    have h4 : HasDerivAt f (f t * -(κ * ((2 * (t - s)) / (2 * √(1 + (t - s) ^ 2))))) t := by
      rw [hf]
      exact (h3.const_mul κ).neg.exp
    rw [h4.deriv, abs_mul, abs_of_pos (hf0 t), mul_comm, abs_neg, abs_mul, abs_of_nonneg hκ,
      mul_div_mul_left _ _ two_ne_zero, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hκ ?_) (hf0 t).le
    exact div_le_one_of_le₀ (h2 t) (Real.sqrt_nonneg _)
  have hgd (t : ℝ) : |deriv g t| ≤ M / l ∧ (|t - s| < l → deriv g t = 0) := by
    have h3 : HasDerivAt g (deriv β (l⁻¹ * (t - s)) * (l⁻¹ * 1)) t := by
      rw [hg]
      exact (hβ.differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).sub_const s).const_mul l⁻¹)
    rw [h3.deriv, mul_one]
    refine ⟨?_, fun ht => ?_⟩
    · rw [abs_mul, abs_of_pos (inv_pos.2 hl0), div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hM _) (inv_nonneg.2 hl0.le)
    · have h4 : l⁻¹ * (t - s) ∈ Metric.ball (0 : ℝ) β.rIn := by
        rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hl0)]
        exact (inv_mul_lt_iff₀ hl0).2 (by rwa [mul_one])
      rw [(β.eventuallyEq_one_of_mem_ball h4).deriv_eq]
      simp
  have hg0 (t : ℝ) (ht : 2 * l ≤ |t - s|) : f t * g t = 0 := by
    have h3 : g t = 0 := by
      rw [hg]
      refine β.zero_of_le_dist ?_
      rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hl0)]
      exact (le_inv_mul_iff₀ hl0).2 (by rwa [mul_comm])
    rw [h3, mul_zero]
  have hd (t : ℝ) : |deriv (fun t => f t * g t) t| ≤ κ * (f t * g t) + |deriv g t| * f t := by
    have h3 : deriv (fun t => f t * g t) t = deriv f t * g t + f t * deriv g t :=
      deriv_mul (hfs.differentiable (by simp) t) (hgs.differentiable (by simp) t)
    rw [h3]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (hg1 t).1, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hfd t) (hg1 t).1
    · rw [abs_mul, abs_of_pos (hf0 t), mul_comm]
  refine ⟨fun t => f t * g t, hfs.mul hgs, HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := s - 2 * l) (b := s + 2 * l)) fun t ht => ?_, fun t =>
      ⟨mul_nonneg (hf0 t).le (hg1 t).1, mul_le_one₀ (hf1 t) (hg1 t).1 (hg1 t).2⟩, hg0,
    fun t ht => ?_, fun t => (hd t).trans (add_le_add_right ?_ _), fun hMl => ?_⟩
  · have h3 := abs_lt.1 (not_le.1 fun h => ht (hg0 t h))
    exact ⟨by linarith, by linarith⟩
  · have h3 : g t = 1 := by
      rw [hg]
      refine β.one_of_mem_closedBall ?_
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hl0)]
      exact (inv_mul_le_iff₀ hl0).2 (by rwa [mul_one])
    change _ ≤ f t * g t
    rw [h3, mul_one, hf]
    have h4 : √(1 + (t - s) ^ 2) ≤ 1 + |t - s| :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [abs_nonneg (t - s), sq_abs (t - s)]⟩
    exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left h4 hκ))
  · rcases lt_or_ge |t - s| l with h4 | h4
    · rw [(hgd t).2 h4, abs_zero, zero_mul]
      positivity
    · refine mul_le_mul ((hgd t).1.trans (div_le_self hM0 hl)) ?_ (hf0 t).le hM0
      rw [hf]
      exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (h4.trans (h2 t)) hκ))
  · rcases hκ.eq_or_lt with rfl | hκ
    · simp
    have h3 : ∫ t, Real.exp (-(2 * κ) * |t - s|) = κ⁻¹ := by
      rw [integral_sub_right_eq_self (fun t => Real.exp (-(2 * κ) * |t|)) s,
        integral_comp_abs (f := fun t => Real.exp (-(2 * κ) * t)),
        integral_exp_mul_Ioi (by linarith) 0]
      simp
      field_simp
    have h4 : Integrable fun t => Real.exp (-(2 * κ) * |t - s|) :=
      .of_integral_ne_zero (by rw [h3]; positivity)
    have h5 := integral_mono_of_nonneg (μ := volume)
      (f := fun t => (f t * g t) ^ 2 + deriv (fun t => f t * g t) t ^ 2)
      (.of_forall fun t => by positivity) (h4.const_mul (1 + (κ + 1) ^ 2)) (.of_forall fun t => ?_)
    · rw [integral_const_mul, h3] at h5
      refine (mul_le_mul_of_nonneg_left h5 hκ.le).trans_eq ?_
      field_simp
    · have h6 : f t ^ 2 ≤ Real.exp (-(2 * κ) * |t - s|) := by
        rw [hf, ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (h2 t) hκ.le
        push_cast
        linarith
      have h7 : f t * g t ≤ f t := mul_le_of_le_one_right (hf0 t).le (hg1 t).2
      have h8 : |deriv (fun t => f t * g t) t| ≤ (κ + 1) * f t := (hd t).trans (by
        have h9 := mul_le_mul_of_nonneg_right ((hgd t).1.trans (div_le_one_of_le₀ hMl hl0.le))
          (hf0 t).le
        linarith [mul_le_mul_of_nonneg_left h7 hκ.le])
      have h9 := pow_le_pow_left₀ (mul_nonneg (hf0 t).le (hg1 t).1) h7 2
      have h10 := pow_le_pow_left₀ (abs_nonneg _) h8 2
      rw [sq_abs, mul_pow] at h10
      have h11 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ 1 + (κ + 1) ^ 2)
      linarith

/-- The choice of the length on which weights decay. -/
private theorem exists_forall_mul_add_le {κ θ τ τ' : ℝ} (hκ : 0 < κ) (hθ : 0 < θ) (hθ1 : θ < 1)
    (hθ' : θ ≤ τ' - τ) (k C : ℝ) : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → 1 ≤ ρ ∧ k ≤ ρ ^ θ ∧
      2 * ρ ^ θ + 1 ≤ ρ / 2 ∧ C * (ρ ^ (θ / 2) * ρ ^ (τ - 1) + Real.exp (-(κ * ρ ^ θ)) * ρ ^ 3) ≤
        ρ ^ (τ' - 1) := by
  have h1 : ∀ᶠ ρ : ℝ in atTop, 2 * |C| ≤ ρ ^ (θ / 2) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  have h2 : ∀ᶠ ρ : ℝ in atTop, 6 ≤ ρ ^ (1 - θ) :=
    (tendsto_rpow_atTop (by linarith)).eventually_ge_atTop _
  have h3 : ∀ᶠ ρ : ℝ in atTop, ‖Real.exp (-κ * ρ ^ θ)‖ ≤ 1 * ‖(ρ ^ θ) ^ ((τ' - 5) / θ)‖ :=
    (tendsto_rpow_atTop hθ).eventually ((isLittleO_exp_neg_mul_rpow_atTop hκ _).bound one_pos)
  obtain ⟨ρ₀, h⟩ := eventually_atTop.1 (((tendsto_rpow_atTop hθ).eventually_ge_atTop k).and
    (h1.and (h2.and (h3.and (eventually_ge_atTop (max 6 (2 * |C|)))))))
  refine ⟨ρ₀, fun ρ hρ => ?_⟩
  obtain ⟨h0, h1, h2, h3, h4⟩ := h ρ hρ
  have h5 := (le_max_left _ _).trans h4
  have h6 := (le_max_right _ _).trans h4
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : 1 ≤ ρ := by linarith
  refine ⟨hρ1, h0, ?_, ?_⟩
  · have h7 : ρ ^ θ * ρ ^ (1 - θ) = ρ := by rw [← Real.rpow_add hρ0, add_sub_cancel, Real.rpow_one]
    have h8 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ρ ^ θ)
    linarith
  · have h7 : ρ ^ (θ / 2) * ρ ^ (θ / 2) * ρ ^ (τ - 1) ≤ ρ ^ (τ' - 1) := by
      rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
      exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
    have h8 : Real.exp (-(κ * ρ ^ θ)) ≤ ρ ^ (τ' - 5) := by
      rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
        ← Real.rpow_mul hρ0.le, mul_div_cancel₀ _ hθ.ne', neg_mul] at h3
      exact h3
    have h9 : ρ ^ (τ' - 5) * ρ ^ 3 * ρ = ρ ^ (τ' - 1) := by
      rw [mul_assoc, ← pow_succ, ← Real.rpow_natCast, ← Real.rpow_add hρ0]
      norm_num
      ring_nf
    have h10 : 0 ≤ ρ ^ (θ / 2) * ρ ^ (τ - 1) := by positivity
    have h11 : 0 ≤ Real.exp (-(κ * ρ ^ θ)) * ρ ^ 3 := by positivity
    have h12 := mul_le_mul_of_nonneg_right h1 h10
    have h13 := mul_le_mul_of_nonneg_right h6 h11
    have h14 := mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ ρ ^ 3 * ρ)
    have h15 := mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg h10 h11)
    linarith

/-- A function that changes slowly is nearly constant on an interval. -/
private theorem abs_sub_le_of_abs_deriv_le {b : ℝ → ℝ} {κ K ε : ℝ} (hb : Differentiable ℝ b)
    (hκ : 0 ≤ κ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hκK : K * κ ≤ 1 / 4) (hb0 : ∀ t, 0 ≤ b t)
    (h : ∀ t, |deriv b t| ≤ κ * b t + ε) {t : ℝ} (ht : t ∈ Set.Icc (-K) K) :
    |b t - b 0| ≤ 2 * K * (κ * b 0 + ε) := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-K) K := ⟨by linarith, hK⟩
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t, ht⟩
    (hb.continuous.sub continuous_const).abs.continuousOn (f := fun t => |b t - b 0|)
  have hm' (x : ℝ) (hx : x ∈ Set.Icc (-K) K) : |b x - b 0| ≤ |b s - b 0| := hm hx
  have h1 := (convex_Icc (-K) K).norm_image_sub_le_of_norm_deriv_le (f := b)
    (C := κ * (b 0 + |b s - b 0|) + ε) (fun x _ => hb x) (fun x hx => by
      refine (h x).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ hκ) le_rfl)
      linarith [hm' x hx, le_abs_self (b x - b 0)]) h0 hs
  have h2 : ‖s - 0‖ ≤ K := by
    rw [sub_zero]
    exact abs_le.2 hs
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity [hb0 0] : 0 ≤ κ * (b 0 + |b s - b 0|) + ε)
  have h4 := mul_le_mul_of_nonneg_right hκK (abs_nonneg (b s - b 0))
  rw [Real.norm_eq_abs] at h1
  have h5 := hm' t ht
  have h6 : 0 ≤ K * (κ * b 0 + ε) := mul_nonneg hK (add_nonneg (mul_nonneg hκ (hb0 0)) hε)
  linarith

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

include he

/-- The product of a field `W` that is zero at large times with a variation, when a weight that
changes slowly is added. -/
theorem abs_integral_inner_smul_le {K κ ε δ η m : ℝ} {b : ℝ → ℝ}
    {W V : ℝ → Y → SpinorPair} (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hκK : K * κ ≤ 1 / 4) (hδκ : δ + 2 * K * κ ≤ 1) (hW : IsCompactPath W)
    (hW0 : ∀ t y, K ≤ |t| → W t y = 0) (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
    (hb : ContDiff ℝ ∞ b) (hb0 : HasCompactSupport b) (hb1 : ∀ t, b t ∈ Set.Icc 0 1)
    (hbd : ∀ t, |deriv b t| ≤ κ * b t + ε)
    (hm : m = √(∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e))))
    (h : |∫ p : ℝ × Y, ⟪W p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e W * (δ * m + η)) :
    |∫ p : ℝ × Y, ⟪W p.1 p.2, b p.1 • V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      pathMean e W * (3 * (δ + 2 * K * κ) * pathMean e (fun t y => b t • V t y) + η +
        8 * K * ε * m) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, b₀ = b 0 := ⟨_, rfl⟩
  have h0 : 0 ≤ b₀ ∧ b₀ ≤ 1 := hb₀ ▸ hb1 0
  have h1 {t : ℝ} (ht : t ∈ Set.Icc (-K) K) : |b t - b₀| ≤ 2 * K * (κ * b₀ + ε) := hb₀ ▸
    abs_sub_le_of_abs_deriv_le (hb.differentiable (by simp)) hκ hK hε hκK (fun t => (hb1 t).1) hbd
      ht
  have hm0 : 0 ≤ m := hm ▸ Real.sqrt_nonneg _
  -- the variation is not much larger than its product with the weight
  have h2 : b₀ * m ≤ 3 * pathMean e (fun t y => b t • V t y) + 6 * K * ε * m := by
    have hi {f : ℝ × Y → SpinorPair} (hf : Continuous f) :
        IntegrableOn (fun p => ‖f p‖ ^ 2) (Set.Icc (-K) K ×ˢ Set.univ)
          (volume.prod (frameVolume e)) := by
      have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
      exact (hf.norm.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    have i1 := hi hV
    have hc := hb0.isCompactPath_smul hb.continuous hV
    have i2 := setIntegral_mono_on (i1.const_mul (b₀ ^ 2))
      (((hi hc.1).const_mul 8).add (i1.const_mul (32 * (K * ε) ^ 2))) (measurableSet_Icc.prod .univ)
      fun p hp => ?_
    · have i3 : ∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖b p.1 • V p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e)) ≤ pathMean e (fun t y => b t • V t y) ^ 2 := by
        rw [pathMean, Real.sq_sqrt (integral_nonneg fun p => by positivity)]
        exact setIntegral_le_integral ((hc.memLp he 2).integrable_norm_pow two_ne_zero)
          (.of_forall fun p => by positivity)
      have i4 : ∫ p in Set.Icc (-K) K ×ˢ Set.univ, ‖V p.1 p.2‖ ^ 2
          ∂(volume.prod (frameVolume e)) = m ^ 2 := by
        rw [hm, Real.sq_sqrt (integral_nonneg fun p => by positivity)]
      have i5 := pathMean_nonneg (e := e) fun t y => b t • V t y
      have i6 : 0 ≤ K * ε := by positivity
      simp only [Pi.add_apply] at i2
      rw [integral_add ((hi hc.1).const_mul 8) (i1.const_mul _), integral_const_mul,
        integral_const_mul, integral_const_mul, i4] at i2
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      have i7 := mul_nonneg i5 (mul_nonneg i6 hm0)
      nlinarith [sq_nonneg (K * ε * m), sq_nonneg (pathMean e fun t y => b t • V t y)]
    · have i3 := h1 hp.1
      have i4 : b₀ ≤ 2 * b p.1 + 4 * (K * ε) := by
        have := mul_le_mul_of_nonneg_right hκK h0.1
        linarith [neg_abs_le (b p.1 - b₀)]
      simp only [Pi.add_apply]
      rw [norm_smul, Real.norm_of_nonneg (hb1 p.1).1]
      have i5 : b₀ ^ 2 ≤ 8 * b p.1 ^ 2 + 32 * (K * ε) ^ 2 := by
        nlinarith [h0.1, (hb1 p.1).1, sq_nonneg (b p.1 - 2 * (K * ε)), mul_nonneg hK hε]
      have i6 := mul_le_mul_of_nonneg_right i5 (sq_nonneg ‖V p.1 p.2‖)
      linarith
  have h3 : |∫ p : ℝ × Y, ⟪W p.1 p.2, b p.1 • V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| ≤
      b₀ * |∫ p : ℝ × Y, ⟪W p.1 p.2, V p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
        2 * K * (κ * b₀ + ε) * (pathMean e W * m) := by
    have hi {f : ℝ × Y → ℝ} (hf : Continuous f) : Integrable (fun p => f p * ⟪W p.1 p.2, V p.1 p.2⟫)
        (volume.prod (frameVolume e)) := by
      refine (hf.mul (hW.1.inner hV)).integrable_of_hasCompactSupport
        (hW.2.mono fun p hp h0 => hp ?_)
      change f p * ⟪W p.1 p.2, V p.1 p.2⟫ = 0
      rw [show W p.1 p.2 = 0 from h0, inner_zero_left, mul_zero]
    have i1 (p : ℝ × Y) : ⟪W p.1 p.2, b p.1 • V p.1 p.2⟫ =
        b₀ * ⟪W p.1 p.2, V p.1 p.2⟫ + (b p.1 - b₀) * ⟪W p.1 p.2, V p.1 p.2⟫ := by
      rw [real_inner_smul_right]
      ring
    have i2 := hi (f := fun p => b p.1 - b₀)
      ((hb.continuous.comp continuous_fst).sub continuous_const)
    rw [integral_congr_ae (.of_forall i1), integral_add (hi (f := fun _ => b₀) continuous_const) i2,
      integral_const_mul]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul, abs_of_nonneg h0.1]) ?_)
    have i3 := hW.integral_norm_mul_norm_le_of_eq_zero he hW0 hV
    rw [← hm] at i3
    have i4 : 0 ≤ 2 * K * (κ * b₀ + ε) := by have := h0.1; positivity
    refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (.of_forall fun _ =>
      abs_nonneg _) (((hW.1.norm.mul hV.norm).integrable_of_hasCompactSupport
        hW.2.norm.mul_right).const_mul (2 * K * (κ * b₀ + ε))) (.of_forall fun p => ?_))).trans ?_
    · simp only
      rw [abs_mul]
      by_cases hp : |p.1| < K
      · exact mul_le_mul (h1 ⟨(abs_lt.1 hp).1.le, (abs_lt.1 hp).2.le⟩) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) i4
      · rw [hW0 _ _ (not_lt.1 hp), inner_zero_left, abs_zero, mul_zero]
        exact mul_nonneg i4 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left i3 i4
  have hW1 := pathMean_nonneg (e := e) W
  have h4 : b₀ * (δ * m + η) + 2 * K * (κ * b₀ + ε) * m ≤
      3 * (δ + 2 * K * κ) * pathMean e (fun t y => b t • V t y) + η + 8 * K * ε * m := by
    have i1 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ δ + 2 * K * κ)
    have i2 := mul_le_mul_of_nonneg_right h0.2 hη
    have i3 := mul_le_mul_of_nonneg_right hδκ (by positivity : 0 ≤ 6 * K * ε * m)
    linarith
  refine h3.trans ?_
  have i4 := mul_le_mul_of_nonneg_left h h0.1
  have i5 := mul_le_mul_of_nonneg_left h4 hW1
  linarith

/-- The derivative of a weight that changes slowly. -/
theorem pathMean_deriv_smul_le {κ ε l r s : ℝ} {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair}
    (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hl : 0 ≤ l) (hr : 0 ≤ r) (hV : Continuous fun p : ℝ × Y => V p.1 p.2)
    (hVr : ∀ t y, ‖V t y‖ ≤ r) (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hb1 : ∀ t, b t ∈ Set.Icc 0 1) (hb0 : ∀ t, l ≤ |t - s| → b t = 0)
    (hbd : ∀ t, |deriv b t| ≤ κ * b t + ε) :
    pathMean e (fun t y => deriv b t • V t y) ≤ 2 * κ * pathMean e (fun t y => b t • V t y) +
      2 * ε * r * √(2 * l * (frameVolume e).real Set.univ) := by
  have := isFiniteMeasure_frameVolume he
  have hc := hbc.isCompactPath_smul hb.continuous hV
  have hd (t : ℝ) (ht : l < |t - s|) : deriv b t = 0 := by
    have h1 : b =ᶠ[nhds t] fun _ => 0 := (((continuous_id.sub continuous_const).abs.tendsto
      t).eventually (lt_mem_nhds ht)).mono fun x hx => hb0 x hx.le
    rw [h1.deriv_eq, deriv_const]
  have hi := (hc.memLp he 2).integrable_norm_pow two_ne_zero
  have hS : (volume.prod (frameVolume e)) (Set.Icc (s - l) (s + l) ×ˢ Set.univ) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)
  have h1 : ∫ p : ℝ × Y, ‖deriv b p.1 • V p.1 p.2‖ ^ 2 ∂(volume.prod (frameVolume e)) ≤
      2 * κ ^ 2 * pathMean e (fun t y => b t • V t y) ^ 2 +
        2 * (ε * r) ^ 2 * (2 * l * (frameVolume e).real Set.univ) := by
    have h2 := integral_mono_of_nonneg (μ := volume.prod (frameVolume e))
      (f := fun p : ℝ × Y => ‖deriv b p.1 • V p.1 p.2‖ ^ 2) (g := fun p : ℝ × Y =>
        2 * κ ^ 2 * ‖b p.1 • V p.1 p.2‖ ^ 2 + (Set.Icc (s - l) (s + l) ×ˢ Set.univ).indicator
          (fun _ => 2 * (ε * r) ^ 2) p) (.of_forall fun p => by positivity)
      ((hi.const_mul _).add ((integrableOn_const hS.ne).integrable_indicator
        (measurableSet_Icc.prod .univ))) (.of_forall fun p => ?_)
    · refine h2.trans_eq ?_
      rw [integral_add (hi.const_mul _) ((integrableOn_const hS.ne).integrable_indicator
        (measurableSet_Icc.prod .univ)), integral_const_mul,
        integral_indicator (measurableSet_Icc.prod .univ), setIntegral_const, measureReal_prod_prod,
        Real.volume_real_Icc, max_eq_left (by linarith), pathMean,
        Real.sq_sqrt (integral_nonneg fun p => by positivity), smul_eq_mul]
      ring
    · simp only
      by_cases hp : |p.1 - s| ≤ l
      · have h3 : p ∈ Set.Icc (s - l) (s + l) ×ˢ (Set.univ : Set Y) :=
          ⟨⟨by linarith [(abs_le.1 hp).1], by linarith [(abs_le.1 hp).2]⟩, trivial⟩
        rw [Set.indicator_of_mem h3, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_of_nonneg (hb1 p.1).1]
        have h4 := mul_le_mul_of_nonneg_right (hbd p.1) (norm_nonneg (V p.1 p.2))
        have h5 := mul_le_mul_of_nonneg_left (hVr p.1 p.2) hε
        have h6 : |deriv b p.1| * ‖V p.1 p.2‖ ≤ κ * (b p.1 * ‖V p.1 p.2‖) + ε * r := by linarith
        refine (pow_le_pow_left₀ (by positivity) h6 2).trans ?_
        nlinarith [sq_nonneg (κ * (b p.1 * ‖V p.1 p.2‖) - ε * r)]
      · rw [hd p.1 (not_le.1 hp), zero_smul, norm_zero, zero_pow two_ne_zero]
        exact add_nonneg (by positivity) (Set.indicator_nonneg (fun _ _ => by positivity) _)
  have h2 := pathMean_nonneg (e := e) fun t y => b t • V t y
  have h3 : 0 ≤ 2 * l * (frameVolume e).real Set.univ := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, h1.trans ?_⟩
  have h4 := Real.sq_sqrt h3
  have h5 := Real.sqrt_nonneg (2 * l * (frameVolume e).real Set.univ)
  have h6 : 0 ≤ κ * pathMean e (fun t y => b t • V t y) *
      (ε * r * √(2 * l * (frameVolume e).real Set.univ)) := by positivity
  calc _ = 2 * (κ * pathMean e (fun t y => b t • V t y)) ^ 2 +
      2 * (ε * r * √(2 * l * (frameVolume e).real Set.univ)) ^ 2 := by
        rw [mul_pow _ (√_), h4]
        ring
    _ ≤ _ := by
      nlinarith [sq_nonneg (κ * pathMean e (fun t y => b t • V t y)),
        sq_nonneg (ε * r * √(2 * l * (frameVolume e).real Set.univ))]

omit [T2Space Y] in
/-- Products with a weight of functions that are small on all intervals. -/
private theorem pathMean_smul_le_of_windowMean_le {l s B R : ℝ} {b : ℝ → ℝ} {n : ℕ}
    {F : ℝ → Y → SpinorPair} (hb : Continuous b) (hb1 : ∀ t, b t ∈ Set.Icc 0 1)
    (hb0 : ∀ t, l ≤ |t - s| → b t = 0) (hF : Continuous fun p : ℝ × Y => F p.1 p.2) (hn : l ≤ n)
    (hR : |s| + l + 1 ≤ R) (hB : 0 ≤ B) (h : ∀ x, |x| ≤ R → windowMean e F x ≤ B) :
    pathMean e (fun t y => b t • F t y) ≤ √(2 * n) * B := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → Y → SpinorPair, f = fun t y => b t • F t y := ⟨_, rfl⟩
  have hfc : Continuous fun p : ℝ × Y => f p.1 p.2 := by
    rw [hf]
    exact (hb.comp continuous_fst).smul hF
  rw [← hf, ← pathMean_comp_add he s f]
  refine pathMean_le_of_windowMean_le he (f := fun t => f (s + t))
    (hfc.comp ((continuous_const.add continuous_fst).prodMk continuous_snd)) (fun t y ht => ?_)
    fun x => ?_
  · rw [hf]
    simp only
    rw [hb0 _ (by rw [add_sub_cancel_left]; linarith), zero_smul]
  · rw [windowMean_comp_add he s f x]
    rcases le_or_gt |s + x| R with hx | hx
    · refine (windowMean_le_add he hF hF hfc zero_le_one le_rfl (fun t y => ?_) (s + x)).trans ?_
      · rw [hf, norm_smul, zero_mul, add_zero, Real.norm_of_nonneg (hb1 t).1]
        exact mul_le_mul_of_nonneg_right (hb1 t).2 (norm_nonneg _)
      · linarith [h _ hx]
    · rw [windowMean, setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_, Real.sqrt_zero]
      · exact hB
      · have h1 : l ≤ |p.1 - s| := by
          have h2 := hp.1.1
          have h3 := hp.1.2
          rcases lt_abs.1 hx with h4 | h4
          · linarith [le_abs_self (p.1 - s), le_abs_self s]
          · linarith [neg_abs_le (p.1 - s), neg_abs_le s]
        rw [hf]
        simp only
        rw [hb0 _ h1, zero_smul, norm_zero, zero_pow two_ne_zero]

/-- A function on an interval where a weight is not small. -/
theorem windowFour_le_two_mul {b : ℝ → ℝ} {s : ℝ} {F : ℝ → Y → SpinorPair}
    (hb : Continuous b) (hb0 : HasCompactSupport b)
    (hb1 : ∀ t, |t - s| ≤ 1 → 1 / 2 ≤ b t) (hF : Continuous fun p : ℝ × Y => F p.1 p.2) :
    windowFour e F s ≤ 2 * pathFour e fun t y => b t • F t y := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ → Y → SpinorPair, G = fun t y => b t • F t y := ⟨_, rfl⟩
  have hc : IsCompactPath G := hG ▸ hb0.isCompactPath_smul hb hF
  have i1 := (memLp_window he hF s 4).integrable_norm_pow four_ne_zero
  have i2 := (memLp_window he hc.1 s 4).integrable_norm_pow four_ne_zero
  have h1 : ∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, ‖F p.1 p.2‖ ^ 4 ∂(volume.prod (frameVolume e)) ≤
      ∫ p in Set.Icc s (s + 1) ×ˢ Set.univ, 16 * ‖G p.1 p.2‖ ^ 4
        ∂(volume.prod (frameVolume e)) := by
    refine setIntegral_mono_on i1 (i2.const_mul 16) (measurableSet_Icc.prod .univ) fun p hp => ?_
    have h2 := hb1 p.1 (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩)
    have h3 : ‖F p.1 p.2‖ ≤ 2 * ‖G p.1 p.2‖ := by
      rw [hG, norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith [norm_nonneg (F p.1 p.2)]
    refine (pow_le_pow_left₀ (norm_nonneg _) h3 4).trans_eq ?_
    rw [mul_pow]
    norm_num
  rw [← hG]
  rw [integral_const_mul] at h1
  have h2 := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h1)
  rw [Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num),
    Real.sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left (hc.windowFour_le_pathFour he s) zero_le_two)

omit [T2Space Y] in
/-- **Weights on the line** that change slowly: functions `G` which are small on all intervals
remain small, and all other terms are small. -/
theorem exists_weight_of_lt {k κ τ τ' : ℝ} (hκ : 0 < κ) (hκk : κ * (1 + k) ≤ 1 / 2)
    (hτ : τ < τ') (C : ℝ) : ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ (ρ R s : ℝ) (G : ℝ → Y → SpinorPair), ρ₀ ≤ ρ →
      ρ ≤ R → |s| ≤ R / 2 → Continuous (fun p : ℝ × Y => G p.1 p.2) →
      (∀ x, |x| ≤ R → windowMean e G x ≤ ρ ^ (τ - 1)) → ∃ (b : ℝ → ℝ) (ε l : ℝ), 0 ≤ ε ∧ 0 ≤ l ∧
        ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (∀ t, b t ∈ Set.Icc 0 1) ∧
        (∀ t, l ≤ |t - s| → b t = 0) ∧ (∀ t, |t - s| ≤ k → 1 / 2 ≤ b t) ∧
        (∀ t, |deriv b t| ≤ κ * b t + ε) ∧
        κ * ∫ t, (b t ^ 2 + deriv b t ^ 2) ≤ 1 + (κ + 1) ^ 2 ∧
        C * (pathMean e (fun t y => b t • G t y) +
          2 * ε * ρ ^ 2 * √(2 * l * (frameVolume e).real Set.univ) + ρ ^ (τ - 1) + ε * ρ ^ 2) ≤
            ρ ^ (τ' - 1) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨M, hM0, hM⟩ := exists_weight
  obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ = (frameVolume e).real Set.univ := ⟨_, rfl⟩
  have hv0 : 0 ≤ v₀ := hv₀ ▸ measureReal_nonneg
  obtain ⟨θ, hθ0, hθ1, hθ2⟩ : ∃ θ, 0 < θ ∧ θ < 1 ∧ θ ≤ τ' - τ :=
    ⟨min (τ' - τ) (1 / 2), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
  obtain ⟨ρ₀, hρ₀⟩ := exists_forall_mul_add_le hκ hθ0 hθ1 hθ2 (max k M)
    (|C| * (4 + 5 * M * (1 + v₀)))
  refine ⟨ρ₀, (hρ₀ ρ₀ le_rfl).1, fun ρ R s G hρ hR hs hGc hG => ?_⟩
  obtain ⟨hρ1, hρk, hρ2, hρ3⟩ := hρ₀ ρ hρ
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = ρ ^ θ := ⟨_, rfl⟩
  have hl1 : 1 ≤ l := hl ▸ Real.one_le_rpow hρ1 hθ0.le
  rw [← hl] at hρk hρ2 hρ3
  obtain ⟨b, hb, hbc, hb1, hb0, hb2, hbd, hbi⟩ := hM κ l s hκ.le hl1
  refine ⟨b, M * Real.exp (-(κ * l)), 2 * l, by positivity, by positivity, hb, hbc, hb1, hb0,
    fun t ht => ?_, hbd, hbi ((le_max_right k M).trans hρk), ?_⟩
  · refine le_trans ?_ (hb2 t (ht.trans ((le_max_left k M).trans hρk)))
    have i1 := mul_le_mul_of_nonneg_left (add_le_add_right ht 1) hκ.le
    linarith [Real.add_one_le_exp (-(κ * (1 + |t - s|)))]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(κ * l)) * ρ ^ 3 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ρ ^ (θ / 2) * ρ ^ (τ - 1) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have hη : ρ ^ (τ - 1) ≤ P := by
    rw [hP]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hρ1 (by positivity))
  have hl2 : l ≤ ρ ^ 2 := by nlinarith
  have hg : pathMean e (fun t y => b t • G t y) ≤ 3 * P := by
    refine (pathMean_smul_le_of_windowMean_le he hb.continuous hb1 hb0 hGc (Nat.le_ceil (2 * l))
      (by linarith) (by positivity) hG).trans ?_
    rw [hP, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by positivity)
    have i1 : (3 * ρ ^ (θ / 2)) ^ 2 = 9 * l := by
      rw [mul_pow, ← Real.rpow_natCast (ρ ^ (θ / 2)), ← Real.rpow_mul hρ0.le, hl]
      norm_num
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * l)]
  have hT : 2 * (M * Real.exp (-(κ * l))) * ρ ^ 2 * √(2 * (2 * l) * (frameVolume e).real Set.univ) ≤
      4 * M * (1 + v₀) * E := by
    have i1 : √(2 * (2 * l) * (frameVolume e).real Set.univ) ≤ 2 * ρ * (1 + v₀) := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [← hv₀]
      have i2 := mul_le_mul hl2 (by nlinarith : v₀ ≤ (1 + v₀) ^ 2) hv0 (sq_nonneg ρ)
      linarith
    refine (mul_le_mul_of_nonneg_left i1 (by positivity)).trans_eq ?_
    rw [hE]
    ring
  have hε : M * Real.exp (-(κ * l)) * ρ ^ 2 ≤ M * (1 + v₀) * E := by
    have i1 : ρ ^ 2 ≤ (1 + v₀) * ρ ^ 3 := by
      have i2 := pow_le_pow_right₀ hρ1 (by norm_num : 2 ≤ 3)
      nlinarith [(by positivity : 0 ≤ v₀ * ρ ^ 3)]
    refine (mul_le_mul_of_nonneg_left i1 (by positivity)).trans_eq ?_
    rw [hE]
    ring
  rw [← hE, ← hP] at hρ3
  refine le_trans ?_ hρ3
  have i1 : 0 ≤ 5 * M * (1 + v₀) * P + 4 * E := by positivity
  rw [mul_assoc |C|]
  refine (mul_le_mul_of_nonneg_right (le_abs_self C) ?_).trans
    (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C))
  have i2 := pathMean_nonneg (e := e) fun t y => b t • G t y
  positivity

end SeibergWitten.VortexSurface

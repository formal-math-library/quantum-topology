/-
Gradients of dense cylinder functions tend to the derivatives of functions of based transports.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.TubeLimit

/-!
# Limits of cylinder functions

For flat loops `c` at a point and an invariant function `h` of as many quaternions, the derivative
`loopVariation e h c A b` of `h` of the transports along `b` is the limit of the pairings of `b`
with the gradients at `A` of a sequence of the cylinder functions of a perturbation space, for
all `A` and `b` at once and with a bound by a multiple of the supremum of `b`.

## Main results

* `FarTopology.InstantonClosed.exists_seq_tendsto_l2Inner_grad`: the limit.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed Metric

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o) {l : ℕ}

/-- The derivative along `b` of the function `h` of the transports of `A` along the paths `c`. -/
def loopVariation (h : (Fin l → ℍ[ℝ]) → ℝ) (c : Fin l → ℝ → M) (A b : Form M) : ℝ :=
  fderiv ℝ h (fun j => curveTransport e A (c j) 1)
    (fun j => -(curveTransport e A (c j) 1 * curveVariation e A b (c j) 1))

variable [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- Along a tube sequence the pairings with the gradients tend to the derivative of `h` of the
transports, with a uniform bound. -/
theorem IsTubeSequence.tendsto_l2Inner_grad [Nonempty M] {P : PerturbationSpace e}
    {c : Fin l → ℝ → M} {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h) {i : ℕ → ℕ}
    {hl : ∀ k, (P.data (i k)).l = l} {ε : ℕ → ℝ} {C : ℝ} (hi : IsTubeSequence e P c h i hl ε C) :
    (∀ A b : Form M, IsConnection A → IsConnection b →
        Tendsto (fun k => l2Inner e (P.grad (i k) A) b) atTop
          (𝓝 (loopVariation e h c A b))) ∧
      ∃ K, ∀ k (A b : Form M) (R : ℝ), IsConnection A → IsConnection b →
        (∀ a x, ‖b a x‖ ≤ R) → |l2Inner e (P.grad (i k) A) b| ≤ K * R := by
  obtain ⟨hε, hεlim, hC, hnear, hμk, halong, hulim⟩ := hi
  set F : ℕ → CylinderData M := fun k => P.data (i k)
  set μ := (P.data 0).μ
  have hε0 : ∀ k, 0 ≤ ε k := fun k => (hε k).1
  have hε1 : ∀ k, ε k ≤ 1 := fun k => (hε k).2
  set u : ℕ → Form M → Form M → EuclideanSpace ℝ (Fin 2) →
      (Fin l → ℍ[ℝ]) × (Fin l → ℍ[ℝ]) := fun k A b y =>
    discData e A b (fun j => (F k).q (Fin.cast (hl k).symm j)) y
  obtain ⟨H, hH0, hH⟩ : ∃ H, 0 ≤ H ∧ ∀ w : Fin l → ℍ[ℝ], ‖w‖ ≤ 2 → ‖fderiv ℝ h w‖ ≤ H := by
    obtain ⟨H, hH⟩ := (isCompact_closedBall (0 : Fin l → ℍ[ℝ]) 2).exists_bound_of_continuousOn
      (hh.continuous_fderiv (by simp)).continuousOn
    exact ⟨max H 0, le_max_right _ _, fun w hw =>
      (hH w (mem_closedBall_zero_iff.2 hw)).trans (le_max_left _ _)⟩
  set B : ℝ := 2 * Real.pi * C
  have hB : 0 ≤ B := by positivity
  have hub : ∀ k A b R, IsConnection A → (∀ a x, ‖b a x‖ ≤ R) → 0 ≤ R → ∀ y, ‖y‖ ≤ 1 →
      ‖(u k A b y).1‖ ≤ 1 ∧ ‖(u k A b y).2‖ ≤ B * R := by
    intro k A b R hA hR hR0 y hy
    refine ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
      (norm_curveTransport e (contMDiff_line (F k) _ y) hA _).le,
      (pi_norm_le_iff_of_nonneg (mul_nonneg hB hR0)).2 fun j => ?_⟩
    simp only [u, discData, norm_neg, norm_mul, norm_curveTransport e (contMDiff_line (F k) _ y) hA,
      one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * R) fun σ hσ => ?_).trans
      (le_of_eq ?_)
    · rw [uIoc_of_le Real.two_pi_pos.le] at hσ
      simp only [norm_mul, norm_star, norm_curveTransport e (contMDiff_line (F k) _ y) hA, one_mul,
        mul_one]
      exact halong k b R hR j y hy σ ⟨hσ.1.le, hσ.2⟩
    · rw [sub_zero, abs_of_nonneg Real.two_pi_pos.le]
      ring
  have hdiff : ∀ k A b R, IsConnection A → (∀ a x, ‖b a x‖ ≤ R) → 0 ≤ R → ∀ y, ‖y‖ ≤ 1 →
      |discVariation e A b (F k) y - fderiv ℝ h (u k A b y).1 (u k A b y).2| ≤ ε k * (B * R) := by
    intro k A b R hA hR hR0 y hy
    obtain ⟨hw, hv⟩ := hub k A b R hA hR hR0 y hy
    have h' := hnear k 1 (by omega) (u k A b y).1 (hw.trans one_le_two)
    refine (abs_fderiv_sub_le (h := h) (hl k) (discData e A b (F k).q y).1
      (discData e A b (F k).q y).2 h').trans (mul_le_mul_of_nonneg_left ?_ (hε0 k))
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hB hR0)).2 fun j => ?_
    have h2 := (norm_le_pi_norm (u k A b y).2 (Fin.cast (hl k) j)).trans hv
    simpa [u, discData] using h2
  have hbound : ∀ k A b R, IsConnection A → (∀ a x, ‖b a x‖ ≤ R) → 0 ≤ R → ∀ y, ‖y‖ ≤ 1 →
      |discVariation e A b (F k) y| ≤ (H + 1) * (B * R) := by
    intro k A b R hA hR hR0 y hy
    obtain ⟨hw, hv⟩ := hub k A b R hA hR hR0 y hy
    have h1 := ((fderiv ℝ h (u k A b y).1).le_opNorm _).trans
      (mul_le_mul (hH _ (hw.trans one_le_two)) hv (norm_nonneg _) hH0)
    rw [Real.norm_eq_abs] at h1
    have h2 := (hdiff k A b R hA hR hR0 y hy).trans
      (mul_le_of_le_one_left (mul_nonneg hB hR0) (hε1 k))
    rw [add_mul, one_mul]
    linarith [abs_sub_abs_le_abs_sub (discVariation e A b (F k) y)
      (fderiv ℝ h (u k A b y).1 (u k A b y).2)]
  have heq : ∀ k A b, IsConnection A → IsConnection b →
      l2Inner e (P.grad (i k) A) b = ∫ y, discVariation e A b (F k) y * (F k).μ y :=
    fun k A b hA hb => ((P.isGradient (i k) A hA).2 b hb fun a =>
      HasCompactSupport.of_compactSpace (b a)).unique (hasDerivAt_eval_discVariation e (F k) hA hb)
  refine ⟨fun A b hA hb => ?_, (H + 1) * B, fun k A b R hA hb hR => ?_⟩
  · obtain ⟨R, hR0, hR⟩ := hb.exists_norm_le
    obtain ⟨m, hm⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      ).exists_bound_of_continuousOn (P.data 0).contDiff_μ.continuous.continuousOn
    simp only [fun k => heq k A b hA hb]
    have hone : loopVariation e h c A b = ∫ y, loopVariation e h c A b * μ y := by
      rw [integral_const_mul, (P.data 0).integral_μ, mul_one]
    rw [hone]
    refine tendsto_integral_filter_of_dominated_convergence
      ((closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
        fun _ => (H + 1) * (B * R) * (|m| + 1))
      (Eventually.of_forall fun k => ((continuous_discVariation e (F k) hA hb).mul
        (F k).contDiff_μ.continuous).aestronglyMeasurable)
      (Eventually.of_forall fun k => ae_of_all _ fun y => ?_)
      ((integrableOn_const (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
        ).measure_lt_top.ne).integrable_indicator measurableSet_closedBall)
      (ae_of_all _ fun y => ?_)
    · by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
      · rw [indicator_of_mem hy, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_mul (hbound k A b R hA hR hR0.le y (mem_closedBall_zero_iff.1 hy)) ?_
          (abs_nonneg _) (mul_nonneg (by linarith) (mul_nonneg hB hR0.le))
        linarith [abs_sub_abs_le_abs_sub ((F k).μ y) (μ y), hμk k y, hε1 k,
          (Real.norm_eq_abs (μ y)).symm.le.trans ((hm y hy).trans (le_abs_self m))]
      · simp [indicator_of_notMem hy, density_eq_zero (F k) (y := y)
          fun h => hy (mem_closedBall_zero_iff.2 h)]
    · by_cases hy : ‖y‖ ≤ 1
      · refine Tendsto.mul ?_ (tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (fun _ => norm_nonneg _) (fun k => hμk k y) hεlim))
        have hfc : Continuous fun z : (Fin l → ℍ[ℝ]) × (Fin l → ℍ[ℝ]) => fderiv ℝ h z.1 z.2 :=
          ((hh.continuous_fderiv (by simp)).comp continuous_fst).clm_apply continuous_snd
        have h1 := (hfc.tendsto _).comp (hulim A b hA hb y hy)
        have h2 : Tendsto (fun k => discVariation e A b (F k) y -
            fderiv ℝ h (u k A b y).1 (u k A b y).2) atTop (𝓝 0) :=
          squeeze_zero_norm (fun k => hdiff k A b R hA hR hR0.le y hy)
            (by simpa using hεlim.mul_const (B * R))
        simpa [Function.comp_def, loopVariation, u, F] using h2.add h1
      · simp [density_eq_zero (F _) hy, density_eq_zero (P.data 0) hy, μ, F]
  · rw [heq k A b hA hb, ← Real.norm_eq_abs]
    obtain ⟨x⟩ := ‹Nonempty M›
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0 x)
    refine (norm_integral_le_of_norm_le (g := fun y => (H + 1) * (B * R) * (F k).μ y)
      ((integrable_density (F k)).const_mul _) (ae_of_all _ fun y => ?_)).trans (le_of_eq ?_)
    · by_cases hy : ‖y‖ ≤ 1
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg ((F k).nonneg_μ y)]
        exact mul_le_mul_of_nonneg_right (hbound k A b R hA hR hR0 y hy) ((F k).nonneg_μ y)
      · simp [density_eq_zero (F k) (y := y) hy]
    · rw [integral_const_mul, (F k).integral_μ, mul_one]
      ring

/-- **Gradients of dense cylinder functions tend to the derivatives of functions of based
transports**, for all connections and forms at once, with a uniform bound. -/
theorem exists_seq_tendsto_l2Inner_grad (P : PerturbationSpace e) {x₀ : M} {c : Fin l → ℝ → M}
    (hc : ∀ j, IsFlatPath x₀ x₀ (c j)) {h : (Fin l → ℍ[ℝ]) → ℝ} (hh : ContDiff ℝ ∞ h)
    (hinv : ∀ (g : ℍ[ℝ]) (w : Fin l → ℍ[ℝ]), ‖g‖ = 1 → h (fun j => g * w j * star g) = h w) :
    ∃ i : ℕ → ℕ, (∀ A b : Form M, IsConnection A → IsConnection b →
        Tendsto (fun k => l2Inner e (P.grad (i k) A) b) atTop
          (𝓝 (loopVariation e h c A b))) ∧
      ∃ K, ∀ k (A b : Form M) (R : ℝ), IsConnection A → IsConnection b →
        (∀ a x, ‖b a x‖ ≤ R) → |l2Inner e (P.grad (i k) A) b| ≤ K * R := by
  obtain ⟨i, hl, ε, C, hi⟩ := exists_isTubeSequence e P hc hh hinv
  have : Nonempty M := ⟨x₀⟩
  exact ⟨i, hi.tendsto_l2Inner_grad e hh⟩

end FarTopology.InstantonClosed

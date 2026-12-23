/-
The trivial connection under small perturbations.
-/
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.InstantonFloer.PerturbationLipschitz

/-!
# Bounds of the gradient in square mean

* `FarTopology.InstantonClosed.exists_l2_lipschitz`: the gradient is Lipschitz in square mean, with
  constant a multiple of the norm.
* `FarTopology.InstantonClosed.exists_l2_gradientDeriv_le`: the derivative of the gradient is
  bounded in square mean by a multiple of the norm.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- **The gradient is Lipschitz in square mean**, with constant a multiple of the norm. -/
theorem exists_l2_lipschitz : ∃ K : ℝ, 0 ≤ K ∧ ∀ (π : P.Element) A A', IsConnection A →
    IsConnection A' →
      ∫ x, ∑ a, ‖(P.gradient π A - P.gradient π A') a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
        (K * P.norm π) ^ 2 * ∫ x, ∑ a, ‖(A - A') a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
  obtain ⟨K, hK⟩ := P.exists_lipschitz_gradient
  refine ⟨|K|, abs_nonneg _, fun π A A' hA hA' => ?_⟩
  have hN : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  have hs : ∀ b : Form M, sobolevNorm e 0 2 b =
      Real.sqrt (∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun) := fun b => by
    rw [sobolevNorm_zero_order, Real.sqrt_eq_rpow]
    simp only [Real.rpow_two]
  have h := (hK π 2 A A' (by norm_num) hA hA').trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self K) hN) (by rw [hs]; exact Real.sqrt_nonneg _))
  rw [hs, hs, Real.sqrt_le_left (by positivity)] at h
  exact h.trans_eq (by rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => by positivity)])

/-- **The derivative of the gradient is bounded in square mean** by a multiple of the norm. -/
theorem exists_l2_gradientDeriv_le [CompactSpace M] : ∃ K : ℝ, 0 ≤ K ∧ ∀ (π : P.Element) A b,
    IsConnection A → IsConnection b →
      ∫ x, ∑ a, ‖P.gradientDeriv π A b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun ≤
        (K * P.norm π) ^ 2 * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂Manifold.frameVolume e.toFun := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have : IsFiniteMeasure (Manifold.frameVolume e.toFun) :=
    ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K, hK0, hK⟩ := exists_l2_lipschitz P
  obtain ⟨K₁, hK₁0, hK₁⟩ := norm_iteratedDeriv_grad_le P 1
  refine ⟨K, hK0, fun π A b hA hb => ?_⟩
  obtain ⟨R, hR, hbR⟩ := hb.exists_norm_le
  set ν := Manifold.frameVolume e.toFun
  set s : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hs0 : ∀ n, s n ≠ 0 := fun n => by positivity
  have hst : Tendsto s atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds), Eventually.of_forall hs0⟩
  set Q : ℕ → Form M := fun n => (s n)⁻¹ • (P.gradient π (A + s n • b) - P.gradient π A)
  have hQc : ∀ n a, Continuous (Q n a) := fun n a =>
    ((P.isConnection_gradient π (hA.add (hb.smul _)) a).1.continuous.sub
      (P.isConnection_gradient π hA a).1.continuous).const_smul ((s n)⁻¹)
  have hint : ∀ n, ∫ x, ∑ a, ‖Q n a x‖ ^ 2 ∂ν ≤
      (K * P.norm π) ^ 2 * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν := fun n => by
    have h := hK π _ _ (hA.add (hb.smul (s n))) hA
    simp only [add_sub_cancel_left] at h
    have e1 : ∀ (c : ℝ) (p : Form M),
        ∫ x, ∑ a, ‖(c • p) a x‖ ^ 2 ∂ν = c ^ 2 * ∫ x, ∑ a, ‖p a x‖ ^ 2 ∂ν := fun c p => by
      simp [norm_smul, mul_pow, ← Finset.mul_sum, integral_const_mul]
    rw [e1] at h
    rw [e1]
    calc (s n)⁻¹ ^ 2 * _ ≤ (s n)⁻¹ ^ 2 * ((K * P.norm π) ^ 2 *
          ((s n) ^ 2 * ∫ x, ∑ a, ‖b a x‖ ^ 2 ∂ν)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by
          have := hs0 n
          field_simp
  set L : ℝ := K₁ * R * ∑' i, P.weight i * |π.1 i|
  have hderiv : ∀ (r : ℝ) a x,
      ‖∑' i, π.1 i • _root_.deriv (fun t : ℝ => P.grad i (A + t • b) a x) r‖ ≤ L := by
    intro r a x
    refine tsum_of_norm_bounded ((π.2.hasSum).mul_left (K₁ * R)) fun i => ?_
    have h := hK₁ i A b R hA hb hR hbR r a x
    rw [iteratedDeriv_one, pow_one] at h
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (by ring)
  have hbd : ∀ n a x, ‖Q n a x‖ ≤ L := by
    intro n a x
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r : ℝ => P.gradient π (A + r • b) a x)
      (fun r _ => (hasDerivAt_gradient P π hA hb r a x).hasDerivWithinAt)
      (fun r _ => hderiv r a x) convex_univ (mem_univ 0) (mem_univ (s n))
    simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs] at h
    have hsp : 0 < |s n| := abs_pos.2 (hs0 n)
    simp only [Q, Pi.smul_apply, Pi.sub_apply, norm_smul, norm_inv, Real.norm_eq_abs]
    rw [inv_mul_le_iff₀ hsp]
    linarith [h]
  have hlim : ∀ a x, Tendsto (fun n => Q n a x) atTop (𝓝 (P.gradientDeriv π A b a x)) := by
    intro a x
    have h := ((hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_gradient_zero P π hA hb a x)).comp hst)
    refine h.congr fun n => ?_
    simp [slope, Q]
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => ∑ _a : Fin 3, L ^ 2)
    (fun n => (continuous_finsetSum _ fun a _ => (hQc n a).norm.pow 2).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)) hint
  · rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _)]
    exact Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (norm_nonneg _) (hbd n a x) 2
  · exact tendsto_finsetSum _ fun a _ => (hlim a x).norm.pow 2

end FarTopology.InstantonClosed

end

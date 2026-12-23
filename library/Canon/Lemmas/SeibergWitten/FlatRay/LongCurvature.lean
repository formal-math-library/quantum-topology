/-
The curvature of solutions that are nearly as long as the field off a flat ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.LongOffRay
import Canon.Lemmas.SeibergWitten.FlatRay.RayVacuum
import Canon.Lemmas.SeibergWitten.MovingField.CurvatureLaplacian
import Canon.Lemmas.SeibergWitten.MovingField.SpinorNearZeros

/-!
# The curvature of long solutions

The equations give the curvature of a solution in terms of the spinor and of its components in the
time, whose integral is bounded by the energy. So the integral of the curvature is at most a
multiple of `κ`.

## Main result

* `SeibergWitten.FlatRay.exists_integral_curvature_le_of_isLongOffRay`
-/

open Complex EmbeddedContact MeasureTheory Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.FlatRay

/-- The curvature of a solution in terms of its components in the time. -/
private theorem sum_abs_curvature_le {κ : ℝ} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)} {p : ℂ × ℂ} (h : IsSolutionOn κ c w U A α β)
    (hp : p ∈ U) (hκ : 0 ≤ κ) : ∑ i, ∑ j, |MovingField.curvature A i j p| ≤
      4 * ∑ j, |MovingField.curvature A 0 j p| +
        κ * (2 * |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c p| + 8 * ‖conj (α p) * β p - w p‖) := by
  have h0 (i j : Fin 4) : |MovingField.curvature A i j p| = |MovingField.curvature A j i p| := by
    rw [← abs_neg]
    exact congrArg abs (neg_sub _ _)
  have h1 (i : Fin 4) : MovingField.curvature A i i p = 0 := sub_self _
  have h2 : MovingField.curvature A 0 1 p + MovingField.curvature A 2 3 p =
    κ * (‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c p) := h.trace_eq p hp
  have h3 : (MovingField.curvature A 0 2 p - MovingField.curvature A 1 3 p : ℂ) +
      I * (MovingField.curvature A 0 3 p + MovingField.curvature A 1 2 p) =
        2 * κ * I * (conj (α p) * β p - w p) := h.curvature_eq p hp
  have h4 : |MovingField.curvature A 0 1 p + MovingField.curvature A 2 3 p| =
      κ * |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - c p| := by rw [h2, abs_mul, abs_of_nonneg hκ]
  have h5 : ‖(MovingField.curvature A 0 2 p - MovingField.curvature A 1 3 p : ℂ) +
      I * (MovingField.curvature A 0 3 p + MovingField.curvature A 1 2 p)‖ =
        2 * κ * ‖conj (α p) * β p - w p‖ := by
    rw [h3]
    simp [abs_of_nonneg hκ]
  have h6 : |MovingField.curvature A 0 2 p - MovingField.curvature A 1 3 p| ≤
      2 * κ * ‖conj (α p) * β p - w p‖ := by simpa using (abs_re_le_norm _).trans_eq h5
  have h7 : |MovingField.curvature A 0 3 p + MovingField.curvature A 1 2 p| ≤
      2 * κ * ‖conj (α p) * β p - w p‖ := by simpa using (abs_im_le_norm _).trans_eq h5
  have h8 (x y : ℝ) : |y| ≤ |x| + |x + y| := by
    have := abs_sub (x + y) x
    rw [add_sub_cancel_left] at this
    linarith
  simp only [Fin.sum_univ_four, h1, abs_zero, h0 1 0, h0 2 0, h0 3 0, h0 2 1, h0 3 1, h0 3 2]
  have h9 := h8 (MovingField.curvature A 0 2 p) (-MovingField.curvature A 1 3 p)
  rw [abs_neg, ← sub_eq_add_neg] at h9
  linarith [h8 (MovingField.curvature A 0 1 p) (MovingField.curvature A 2 3 p),
    h8 (MovingField.curvature A 0 3 p) (MovingField.curvature A 1 2 p)]

/-- **The integral of the curvature** of a solution of bounded energy. -/
theorem exists_integral_curvature_le_of_isLongOffRay (D L : ℝ) {r : ℝ} (hr : 0 < r) : ∃ D' : ℝ,
    ∀ {ε κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ}, 1 ≤ κ →
      IsFlatProfile (1 / 100) L k → IsLongOffRay D ε L κ k A α β → ∀ Q, IsCompact Q →
        Q ⊆ ball 0 (L - r) ×ˢ ball 0 (2 - r) →
          ∫ p in Q, ∑ i, ∑ j, |MovingField.curvature A i j p| ≤ D' * κ := by
  obtain ⟨K, hK, H⟩ := exists_norm_sq_le_sqrt_add 10 hr
  refine ⟨4 * D + (64 + 10 * K) * volume.real (closedBall (0 : ℂ × ℂ) (|L| + 2)),
    fun {ε κ k α β A} hκ hk h Q hQ hQL => ?_⟩
  have hκ0 : 0 < κ := by linarith
  set U := ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 with hUdef
  have hU : IsOpen U := isOpen_ball.prod isOpen_ball
  have hQU (p) (hp : p ∈ Q) : closedBall p r ⊆ U := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm] at hx
    have h1 : ‖x.1 - p.1‖ ≤ ‖x - p‖ := norm_fst_le (x - p)
    have h2 : ‖x.2 - p.2‖ ≤ ‖x - p‖ := norm_snd_le (x - p)
    have h3 := mem_ball_zero_iff.1 (hQL hp).1
    have h4 := mem_ball_zero_iff.1 (hQL hp).2
    rw [hUdef, Set.mem_prod, mem_ball_zero_iff, mem_ball_zero_iff]
    constructor <;>
      linarith [norm_le_norm_add_norm_sub' x.1 p.1, norm_le_norm_add_norm_sub' x.2 p.2]
  have hQ1 : Q ⊆ U := fun p hp => hQU p hp (mem_closedBall_self hr.le)
  have hα := h.isSolutionOn
  have hF (i j) : ContinuousOn (MovingField.curvature A i j) Q := fun p hp =>
    (contDiffAt_curvature (hα.contDiffOn_form.contDiffAt (hU.mem_nhds (hQ1 hp))) i
      j).continuousAt.continuousWithinAt
  have hD {η : ℂ × ℂ → ℂ} (hη : ContDiffOn ℝ ∞ η U) :
      ContinuousOn (fun p => covariantDeriv A η p (axis 0)) Q := fun p hp =>
    (contDiffAt_covariantDeriv (hα.contDiffOn_form.contDiffAt (hU.mem_nhds (hQ1 hp)))
      (hη.contDiffAt (hU.mem_nhds (hQ1 hp))) _).continuousAt.continuousWithinAt
  have hD1 := hD hα.contDiffOn_first
  have hD2 := hD hα.contDiffOn_second
  have h1 : IntegrableOn (fun p => ∑ j, MovingField.curvature A 0 j p ^ 2 +
      κ * (‖covariantDeriv A α p (axis 0)‖ ^ 2 + ‖covariantDeriv A β p (axis 0)‖ ^ 2)) Q :=
    ContinuousOn.integrableOn_compact hQ (by fun_prop)
  have h2 : IntegrableOn (fun _ : ℂ × ℂ => (64 + 10 * K) * κ) Q :=
    continuousOn_const.integrableOn_compact hQ
  refine (setIntegral_mono_on (ContinuousOn.integrableOn_compact hQ (by fun_prop))
    ((h1.const_mul 4).add h2) hQ.measurableSet fun p hp => ?_).trans ?_
  · have hpU := hQ1 hp
    have hp1 := mem_ball_zero_iff.1 hpU.1
    have hp2 := mem_ball_zero_iff.1 hpU.2
    have h3 : ‖α p‖ ^ 2 + ‖β p‖ ^ 2 ≤ rayLength k p + K * κ ^ (-(1 / 3) : ℝ) :=
      H κ hκ hU ((contDiff_rayFst hk.contDiff).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
        ((contDiff_raySnd hk.contDiff).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn
        (fun q hq n hn => hk.norm_iteratedFDeriv_le (mem_ball_zero_iff.1 hq.1)
          (mem_ball_zero_iff.1 hq.2) (by lia)) hα (hQU p hp)
    have h4 := mul_le_of_le_one_right hK.le
      (Real.rpow_le_one_of_one_le_of_nonpos hκ (by norm_num : (-(1 / 3) : ℝ) ≤ 0))
    have h5 := hk.rayLength_le hp1
    have h6 := sum_abs_curvature_le hα hpU hκ0.le
    have h7 : |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p| ≤ ‖α p‖ ^ 2 + ‖β p‖ ^ 2 + 1 := by
      have h8 := abs_le.1 (hk.abs_rayFst_le hp1)
      exact abs_le.2 ⟨by linarith [sq_nonneg ‖α p‖], by linarith [sq_nonneg ‖β p‖]⟩
    have h8 : ‖conj (α p) * β p - raySnd k p‖ ≤ ‖α p‖ ^ 2 + ‖β p‖ ^ 2 + 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_conj]
      nlinarith [(hk.norm_raySnd_bounds hp1).2, sq_nonneg (‖α p‖ - ‖β p‖)]
    have h9 : ∑ j, |MovingField.curvature A 0 j p| ≤
        ∑ j, MovingField.curvature A 0 j p ^ 2 + 4 := by
      have h9 (x : ℝ) : |x| ≤ x ^ 2 + 1 := by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
      refine (Finset.sum_le_sum fun j _ => h9 _).trans_eq ?_
      rw [Finset.sum_add_distrib]
      norm_num
    have h10 : 0 ≤ κ * (‖covariantDeriv A α p (axis 0)‖ ^ 2 +
      ‖covariantDeriv A β p (axis 0)‖ ^ 2) := by positivity
    have h11 := mul_le_mul_of_nonneg_left (show 2 * |‖α p‖ ^ 2 - ‖β p‖ ^ 2 - rayFst k p| +
      8 * ‖conj (α p) * β p - raySnd k p‖ ≤ 10 * (3 + K) + 18 by linarith) hκ0.le
    simp only [Pi.add_apply]
    linarith
  · rw [integral_add' (h1.const_mul 4) h2, integral_const_mul, setIntegral_const, smul_eq_mul]
    have h3 : volume.real Q ≤ volume.real (closedBall (0 : ℂ × ℂ) (|L| + 2)) := by
      refine measureReal_mono (fun p hp => ?_) (isCompact_closedBall _ _).measure_lt_top.ne
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      exact max_le (by linarith [mem_ball_zero_iff.1 (hQ1 hp).1, le_abs_self L])
        (by linarith [mem_ball_zero_iff.1 (hQ1 hp).2, abs_nonneg L])
    have h4 := h.integral_le Q hQ hQ1
    have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (64 + 10 * K) * κ by positivity)
    linarith

end SeibergWitten.FlatRay

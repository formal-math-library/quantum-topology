/-
Balls in spaces whose volume grows at most linearly.
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Linear growth bounds the small balls

Let `μ` be a measure on an unbounded metric space in which the ball of radius `t r` about any point
has at least the fraction `t ^ n` of the mass of the concentric ball of radius `r`, as in the
inequality of Bishop and Gromov. If the balls about one point `y` have mass at most `a L + W`, then
the ball of radius `r` about `y` has mass at most `4 n a r`: seen from a point at distance `ℓ`, it
lies in an annulus with the fraction `r / ℓ` of a ball of mass `O(a ℓ + W)`.

* `Riemannian.measure_ball_le_of_linear_growth`: the bound.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Riemannian

/-- `1 - t ^ n ≤ n (1 - t)` for `0 ≤ t`. -/
theorem one_sub_pow_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) : 1 - t ^ n ≤ n * (1 - t) := by
  have h := one_add_mul_le_pow (a := t - 1) (by linarith) n
  rw [add_sub_cancel] at h
  linarith

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {n : ℕ}

/-- **Linear growth bounds the small balls.** -/
theorem measure_ball_le_of_linear_growth
    (hBG : ∀ o : X, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ R : ℝ,
      ENNReal.ofReal t ^ n * μ (Metric.closedBall o R) ≤ μ (Metric.closedBall o (t * R)))
    {y : X} (hunb : ∀ ℓ : ℝ, ∃ x, ℓ ≤ dist y x) {a W : ℝ} (ha : 0 ≤ a) (hW : 0 ≤ W)
    (hlin : ∀ L : ℝ, 0 ≤ L → μ (Metric.closedBall y L) ≤ ENNReal.ofReal (a * L + W))
    {r : ℝ} (hr : 0 < r) : μ (Metric.ball y r) ≤ ENNReal.ofReal (4 * n * a * r) := by
  -- the bound from one point at distance `ℓ`
  have key : ∀ x, r < dist y x → μ (Metric.ball y r) ≤
      ENNReal.ofReal (n * (2 * r / dist y x) * (a * (2 * dist y x + r) + W)) := by
    intro x hx
    set ℓ := dist y x with hℓ
    have hℓ0 : 0 < ℓ := hr.trans hx
    set B₀ := Metric.closedBall x (ℓ - r)
    set B₁ := Metric.closedBall x (ℓ + r)
    have hfin : μ B₁ ≤ ENNReal.ofReal (a * (2 * ℓ + r) + W) := by
      refine (measure_mono ?_).trans (hlin _ (by linarith))
      exact Metric.closedBall_subset_closedBall' (by rw [dist_comm x y, ← hℓ]; linarith)
    have hB₁ : μ B₁ ≠ ⊤ := (hfin.trans_lt ENNReal.ofReal_lt_top).ne
    have hsub : B₀ ⊆ B₁ := Metric.closedBall_subset_closedBall (by linarith)
    have hB₀ : μ B₀ ≠ ⊤ := ne_top_of_le_ne_top hB₁ (measure_mono hsub)
    have hdisj : Disjoint (Metric.ball y r) B₀ := disjoint_left.2 fun z hz hz' => by
      have h1 := dist_triangle y z x
      rw [dist_comm y z, ← hℓ] at h1
      linarith [Metric.mem_ball.1 hz, Metric.mem_closedBall.1 hz']
    have hball : Metric.ball y r ⊆ B₁ := fun z hz => by
      have h1 := dist_triangle z y x
      rw [← hℓ] at h1
      exact Metric.mem_closedBall.2 (by linarith [Metric.mem_ball.1 hz])
    have hsum : μ (Metric.ball y r) + μ B₀ ≤ μ B₁ := by
      rw [← measure_union hdisj measurableSet_closedBall]
      exact measure_mono (union_subset hball hsub)
    have hball' : μ (Metric.ball y r) ≠ ⊤ := ne_top_of_le_ne_top hB₁ (measure_mono hball)
    set t := (ℓ - r) / (ℓ + r) with ht
    have ht0 : 0 < t := div_pos (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have hscale := hBG x t ⟨ht0, ht1⟩ (ℓ + r)
    rw [div_mul_cancel₀ _ (by linarith : ℓ + r ≠ 0)] at hscale
    have h2 : t ^ n * (μ B₁).toReal ≤ (μ B₀).toReal := by
      have := ENNReal.toReal_mono hB₀ hscale
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal ht0.le] at this
    have h3 : (μ (Metric.ball y r)).toReal + (μ B₀).toReal ≤ (μ B₁).toReal := by
      rw [← ENNReal.toReal_add hball' hB₀]
      exact ENNReal.toReal_mono hB₁ hsum
    have h4 : (μ B₁).toReal ≤ a * (2 * ℓ + r) + W :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hfin
    have h5 : 1 - t ≤ 2 * r / ℓ := by
      rw [ht, one_sub_div (by linarith : ℓ + r ≠ 0), div_le_div_iff₀ (by linarith) hℓ0]
      nlinarith
    refine (ENNReal.le_ofReal_iff_toReal_le hball' (by positivity)).2 ?_
    calc (μ (Metric.ball y r)).toReal ≤ (1 - t ^ n) * (μ B₁).toReal := by linarith
      _ ≤ n * (2 * r / ℓ) * (μ B₁).toReal := by
          refine mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg
          exact (one_sub_pow_le ht0.le n).trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n))
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  -- let the point go to infinity
  choose x hx using fun k : ℕ => hunb (r + 1 + k)
  have hℓ : Tendsto (fun k => dist y (x k)) atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (by linarith) (hx k)) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k => n * (2 * r / dist y (x k)) * (a * (2 * dist y (x k) + r) + W))
      atTop (𝓝 (4 * n * a * r)) := by
    have h1 : Tendsto (fun k => (4 * n * a * r) + 2 * n * r * (a * r + W) * (dist y (x k))⁻¹)
        atTop (𝓝 (4 * n * a * r)) := by
      simpa using ((tendsto_inv_atTop_zero.comp hℓ).const_mul (2 * n * r * (a * r + W))).const_add
        (4 * (n : ℝ) * a * r)
    refine h1.congr fun k => ?_
    have hd : (0 : ℝ) < dist y (x k) := by linarith [hx k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    field_simp
    ring
  exact ge_of_tendsto (ENNReal.tendsto_ofReal hlim) (Eventually.of_forall fun k =>
    key (x k) (by linarith [hx k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))

end Riemannian

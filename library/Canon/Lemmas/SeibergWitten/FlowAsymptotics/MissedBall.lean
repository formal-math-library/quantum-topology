/-
Lipschitz images of a ball of dimension three do not fill balls of dimension four.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Quaternion
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Missed balls

A map from a three-dimensional ball to the quaternions with a given Lipschitz constant misses a ball
of a certain size near zero, and the size depends on the constant only: the points of a fine grid
have few images, and small balls about them do not cover.

## Main results

* `SeibergWitten.FlowAsymptotics.exists_norm_sub_smul_le`: the points of a grid.
* `SeibergWitten.FlowAsymptotics.exists_forall_le_norm_sub`: the missed ball.
-/

open Set MeasureTheory Module
open scoped Quaternion

noncomputable section

namespace SeibergWitten.FlowAsymptotics

/-- Each point has a point of the grid of spacing `ε` at distance at most `ε`. -/
theorem exists_norm_sub_smul_le {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ z : Fin 3 → ℤ, ‖x - ε • WithLp.toLp 2 (fun i => (z i : ℝ))‖ ≤ ε ∧
      ∀ i, |x i - ε * z i| ≤ ε / 2 := by
  have h (i : Fin 3) : |x i - ε * round (x i / ε)| ≤ ε / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (abs_sub_round (x i / ε)) hε.le
    rwa [← abs_of_pos hε, ← abs_mul, abs_of_pos hε, mul_sub, mul_div_cancel₀ _ hε.ne',
      mul_one_div] at h1
  refine ⟨fun i => round (x i / ε), ?_, h⟩
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left hε.le]
  have h2 (i : Fin 3) : ‖(x - ε • WithLp.toLp 2 (fun i => (round (x i / ε) : ℝ))) i‖ ^ 2 ≤
      (ε / 2) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simpa using h i
  refine (Finset.sum_le_sum fun i _ => h2 i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith

/-- **A Lipschitz image of a ball of dimension three misses a ball of dimension four**, whose size
depends on the Lipschitz constant only. -/
theorem exists_forall_le_norm_sub {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) :
    ∃ η > 0, ∀ f : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ],
      (∀ x ∈ Metric.ball 0 2, ∀ x' ∈ Metric.ball 0 2, ‖f x - f x'‖ ≤ L * ‖x - x'‖) →
        ∃ v, ‖v‖ ≤ δ ∧ ∀ x ∈ Metric.closedBall 0 1, η ≤ ‖f x - v‖ := by
  borelize ℍ[ℝ]
  obtain ⟨N, hN⟩ := exists_nat_gt (432 * (L + 1) ^ 4 / δ ^ 4 + 2)
  have hN2 : (2 : ℝ) < N := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : 432 * (L + 1) ^ 4 < δ ^ 4 * N := by
    rw [← div_lt_iff₀' (by positivity)]
    linarith
  set ε : ℝ := 1 / N
  have hε : 0 < ε := by positivity
  have hε2 : ε < 1 / 2 := one_div_lt_one_div_of_lt two_pos hN2
  have hεN : ε * N = 1 := one_div_mul_cancel hN0.ne'
  refine ⟨ε, hε, fun f hf => ?_⟩
  set G : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N : ℤ) N
  set w : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun z =>
    ε • WithLp.toLp 2 fun i => (z i : ℝ)
  set R : ℝ := 2 * (L + 1) * ε
  have hR : 0 ≤ R := by positivity
  have hG : (G.card : ℝ) ≤ 27 * N ^ 3 := by
    have h : G.card = (2 * N + 1) ^ 3 := by
      simp only [G, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      congr 1
      omega
    rw [h]
    push_cast
    have : (2 * N + 1 : ℝ) ≤ 3 * N := by linarith
    exact (pow_le_pow_left₀ (by positivity) this 3).trans_eq (by ring)
  have hμ : (volume : Measure ℍ[ℝ]) (⋃ z ∈ G, Metric.ball (f (w z)) R) <
      volume (Metric.ball (0 : ℍ[ℝ]) δ) := by
    have h0 : (0 : ENNReal) < volume (Metric.ball (0 : ℍ[ℝ]) 1) :=
      Metric.measure_ball_pos _ _ one_pos
    refine (measure_biUnion_finset_le _ _).trans_lt ?_
    simp only [Measure.addHaar_ball _ _ hR, Measure.addHaar_ball _ _ hδ.le, Finset.sum_const,
      Quaternion.finrank_eq_four, nsmul_eq_mul, ← mul_assoc]
    refine (ENNReal.mul_lt_mul_iff_left h0.ne' measure_ball_lt_top.ne).2 ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    calc (G.card : ℝ) * R ^ 4 ≤ 27 * N ^ 3 * R ^ 4 := by gcongr
      _ = 432 * (L + 1) ^ 4 * ε * (ε * N) ^ 3 := by ring
      _ < δ ^ 4 * N * ε * (ε * N) ^ 3 := by rw [hεN]; gcongr
      _ = δ ^ 4 := by rw [mul_assoc (δ ^ 4), mul_comm (N : ℝ), hεN]; ring
  obtain ⟨v, hv, hv'⟩ := not_subset.1 fun h => (measure_mono h).not_gt hμ
  refine ⟨v, (mem_ball_zero_iff.1 hv).le, fun x hx => ?_⟩
  obtain ⟨z, hz, hz'⟩ := exists_norm_sub_smul_le hε x
  have hx1 := mem_closedBall_zero_iff.1 hx
  have hzG : z ∈ G := by
    refine Fintype.mem_piFinset.2 fun i => ?_
    have h1 : |x i| ≤ 1 := (Real.norm_eq_abs _).symm.trans_le ((PiLp.norm_apply_le x i).trans hx1)
    have h2 : |(z i : ℝ)| < N + 1 := by
      have h3 : |ε * z i| ≤ 1 + ε / 2 := by
        have := abs_sub_abs_le_abs_sub (ε * z i) (x i)
        rw [abs_sub_comm] at this
        linarith [hz' i]
      rw [abs_mul, abs_of_pos hε] at h3
      nlinarith
    have h3 : |z i| < N + 1 := by exact_mod_cast h2
    rw [Finset.mem_Icc]
    constructor <;> linarith [abs_lt.1 h3]
  have hw : w z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2 := by
    rw [mem_ball_zero_iff]
    have := norm_sub_norm_le (w z) x
    rw [norm_sub_rev] at this
    linarith
  have h1 := hf x (Metric.closedBall_subset_ball one_lt_two hx) _ hw
  have h2 : R ≤ ‖f (w z) - v‖ := by
    by_contra h
    exact hv' (mem_iUnion₂.2 ⟨z, hzG, by rwa [mem_ball_iff_norm', ← not_le]⟩)
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f (w z)) (f x) v
  rw [norm_sub_rev (f (w z)) (f x)] at h3
  have h4 : L * ‖x - w z‖ ≤ L * ε := mul_le_mul_of_nonneg_left hz hL
  have h5 : R = 2 * L * ε + 2 * ε := by ring
  nlinarith [mul_nonneg hL hε.le]

end SeibergWitten.FlowAsymptotics

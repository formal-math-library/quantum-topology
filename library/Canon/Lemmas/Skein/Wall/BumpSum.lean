/-
Sums of bumps with prescribed small values near finitely many points of space.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Sums of bumps

Around finitely many distinct points of `ℝ³` put smooth bumps with pairwise disjoint supports,
each equal to `1` near its point.  A combination of the bumps with small coefficients is a
smooth function with compact support that takes the value of the coefficient near each point
and has a small Lipschitz constant.  Such functions shift the heights of finitely many points
of a tangle a little, one independently of the other.

## Main results

* `Skein.KRel.exists_pos_forall_exists_bump_sum`: every family of small enough values is taken,
  near finitely many distinct points of `ℝ³`, by a smooth function with compact support and
  Lipschitz constant `1 / 4` that is constant near each of the points.
-/

open Set Topology
open scoped ContDiff

namespace Skein.KRel

/-- **Sums of bumps.**  Finitely many distinct points of `ℝ³`: every family of small enough
values is taken, near the points, by a smooth function with compact support and Lipschitz
constant `1 / 4` which is constant near each of the points. -/
theorem exists_pos_forall_exists_bump_sum {ι : Type*} [Finite ι]
    {z : ι → EuclideanSpace ℝ (Fin 3)} (hz : Function.Injective z) :
    ∃ ε > 0, ∀ c : ι → ℝ, (∀ i, |c i| < ε) →
      ∃ D : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ D ∧ HasCompactSupport D ∧
        LipschitzWith (1 / 4) D ∧ ∀ i, ∀ᶠ q in 𝓝 (z i), D q = c i := by
  classical
  cases nonempty_fintype ι
  -- the points are uniformly separated, by some `δ > 0`
  obtain ⟨C, hC, hC'⟩ := (Set.finite_range z).relatively_discrete
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ > 0, ∀ i j, i ≠ j → δ ≤ dist (z i) (z j) :=
    ⟨(min C 1).toReal, ENNReal.toReal_pos (lt_min hC one_pos).ne' (by simp), fun i j hij =>
      ENNReal.toReal_le_of_le_ofReal dist_nonneg (by
        rw [← edist_dist]
        exact (min_le_left _ _).trans (hC' _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ (hz.ne hij)))⟩
  -- the bumps: equal to `1` on the ball of radius `δ / 5`, zero off the ball of radius `2 δ / 5`
  let f : ∀ i, ContDiffBump (z i) := fun i =>
    ⟨δ / 5, 2 * δ / 5, by positivity, by linarith⟩
  have hK : ∀ i, ∃ K : NNReal, LipschitzWith K (f i) := fun i =>
    ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1) (f i).hasCompactSupport
      (f i).contDiff one_ne_zero
  choose K hK using hK
  have hS : (0 : ℝ) ≤ ∑ i, (K i : ℝ) := Finset.sum_nonneg fun i _ => (K i).coe_nonneg
  refine ⟨1 / (4 * (1 + ∑ i, (K i : ℝ))), by positivity, fun c hc => ?_⟩
  refine ⟨fun q => ∑ i, c i * f i q, ?_, ?_, ?_, fun i => ?_⟩
  · exact ContDiff.sum fun i _ => contDiff_const.mul (f i).contDiff
  · have h : ∀ s : Finset ι, HasCompactSupport fun q => ∑ i ∈ s, c i * f i q := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact HasCompactSupport.zero
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((f a).hasCompactSupport.mul_left).add ih
    exact h Finset.univ
  · refine LipschitzWith.of_dist_le_mul fun q q' => ?_
    rw [Real.dist_eq, ← Finset.sum_sub_distrib]
    have h1 : ∀ i, |c i * f i q - c i * f i q'| ≤
        1 / (4 * (1 + ∑ i, (K i : ℝ))) * ((K i : ℝ) * dist q q') := by
      intro i
      rw [← mul_sub, abs_mul]
      have h2 : |f i q - f i q'| ≤ (K i : ℝ) * dist q q' := by
        have := (hK i).dist_le_mul q q'
        rwa [Real.dist_eq] at this
      exact mul_le_mul (hc i).le h2 (abs_nonneg _) (by positivity)
    calc |∑ i, (c i * f i q - c i * f i q')|
        ≤ ∑ i, |c i * f i q - c i * f i q'| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, 1 / (4 * (1 + ∑ i, (K i : ℝ))) * ((K i : ℝ) * dist q q') :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = (∑ i, (K i : ℝ)) / (4 * (1 + ∑ i, (K i : ℝ))) * dist q q' := by
          rw [← Finset.mul_sum, ← Finset.sum_mul]
          ring
      _ ≤ ((1 / 4 : NNReal) : ℝ) * dist q q' := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          rw [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, div_le_iff₀ (by positivity)]
          linarith
  · have hball : Metric.ball (z i) (δ / 5) ∈ 𝓝 (z i) := Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hball] with q hq
    have hq' : dist q (z i) < δ / 5 := hq
    rw [Finset.sum_eq_single i]
    · rw [(f i).one_of_mem_closedBall (Metric.mem_closedBall.2 hq'.le), mul_one]
    · intro j _ hji
      have h3 : (f j).rOut ≤ dist q (z j) := by
        show 2 * δ / 5 ≤ dist q (z j)
        have h4 := hsep i j (Ne.symm hji)
        have h5 := dist_triangle (z i) q (z j)
        rw [dist_comm (z i) q] at h5
        linarith
      rw [(f j).zero_of_le_dist h3, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h

end Skein.KRel

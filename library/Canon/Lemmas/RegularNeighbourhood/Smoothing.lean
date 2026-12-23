/-
Smoothing a continuous function while keeping its increments.
-/
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Smoothing a continuous function while keeping its increments

The mean of a continuous function over small balls, with smooth weights, is smooth.  Bounds for the
values of the function near a point pass to the mean at the point, and so do bounds for its
increments by a vector.  A continuous function that is Lipschitz at each point with one constant is
Lipschitz.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.exists_smoothing`
* `ComparisonTheorems.RegularNeighbourhood.lipschitzWith_of_eventually`
-/

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution NNReal

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : E → ℝ}

/-- A continuous function has smooth approximations whose values and increments satisfy the same
bounds as those of the function near each point. -/
theorem exists_smoothing [FiniteDimensional ℝ E] (hw : Continuous w) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧
      (∀ x a b, (∀ z ∈ ball x ε, |w z - a| ≤ b) → |g x - a| ≤ b) ∧
      ∀ x v a b, (∀ z ∈ ball x ε, |w (z + v) - w z - a| ≤ b) → |g (x + v) - g x - a| ≤ b := by
  borelize E
  set μ : Measure E := Measure.addHaar
  set φ : ContDiffBump (0 : E) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have key : ∀ {f : E → ℝ}, Continuous f → ∀ x a b, (∀ z ∈ ball x ε, |f z - a| ≤ b) →
      |(φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] f) x - a| ≤ b := fun {f} hf x a b h => by
    simp_rw [← Real.dist_eq] at h ⊢
    exact dist_convolution_le (dist_nonneg.trans (h x (mem_ball_self hε)))
      φ.support_normed_eq.subset φ.nonneg_normed φ.integral_normed hf.aestronglyMeasurable h
  refine ⟨φ.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] w,
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed
      (hw.locallyIntegrable), key hw, fun x v a b h => ?_⟩
  have hsub := key (f := fun z => w (z + v) - w z) (by fun_prop) x a b h
  have hint : ∀ y, Integrable (fun t => φ.normed μ t • w (y - t)) μ := fun y =>
    (φ.continuous_normed.smul (by fun_prop)).integrable_of_hasCompactSupport
      φ.hasCompactSupport_normed.smul_right
  rwa [convolution_lsmul, show (fun t => φ.normed μ t • (w (x - t + v) - w (x - t))) =
    fun t => φ.normed μ t • w (x + v - t) - φ.normed μ t • w (x - t) from
      funext fun t => by rw [smul_sub, sub_add_eq_add_sub],
    integral_sub (hint _) (hint _), ← convolution_lsmul, ← convolution_lsmul] at hsub

/-- A continuous function that is Lipschitz at each point with one constant is Lipschitz. -/
theorem lipschitzWith_of_eventually (hw : Continuous w) {M : ℝ≥0}
    (h : ∀ x, ∀ᶠ z in 𝓝 x, |w z - w x| ≤ M * ‖z - x‖) : LipschitzWith M w := by
  refine LipschitzWith.of_dist_le_mul fun y x => ?_
  rw [Real.dist_eq, dist_eq_norm]
  set S := {t : ℝ | |w (x + t • (y - x)) - w x| ≤ M * (t * ‖y - x‖)}
  have hS : Icc (0 : ℝ) 1 ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [S]) fun t ht r hr => ?_
    · exact (isClosed_le (by fun_prop) (by fun_prop)).inter isClosed_Icc
    · have hc : Continuous fun s : ℝ => x + s • (y - x) := by fun_prop
      have h1 := (hc.tendsto t).eventually (h (x + t • (y - x)))
      obtain ⟨s, hs, hts, hsr⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
        (Ioc_mem_nhdsGT hr)).exists
      refine ⟨s, ?_, hts, hsr⟩
      have h2 : x + s • (y - x) - (x + t • (y - x)) = (s - t) • (y - x) := by module
      rw [h2, norm_smul, Real.norm_of_nonneg (sub_pos.2 hts).le] at hs
      have h3 := abs_sub_le (w (x + s • (y - x))) (w (x + t • (y - x))) (w x)
      have h4 : |w (x + t • (y - x)) - w x| ≤ M * (t * ‖y - x‖) := ht.1
      calc |w (x + s • (y - x)) - w x| ≤ M * ((s - t) * ‖y - x‖) + M * (t * ‖y - x‖) := by
            linarith
        _ = M * (s * ‖y - x‖) := by ring
  have h1 : |w (x + (1 : ℝ) • (y - x)) - w x| ≤ M * (1 * ‖y - x‖) :=
    hS (right_mem_Icc.2 zero_le_one)
  simpa using h1

end ComparisonTheorems.RegularNeighbourhood

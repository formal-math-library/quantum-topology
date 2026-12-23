/-
Small cubes about the origin of Euclidean three-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small cubes

## Main results

* `Skein.exists_pos_cube_subset`: a neighbourhood of the origin contains a cube.
-/

open scoped Topology

namespace Skein

/-- A neighbourhood of the origin of Euclidean three-space contains a cube. -/
theorem exists_pos_cube_subset {N : Set (EuclideanSpace ℝ (Fin 3))}
    (hN : N ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin 3))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : EuclideanSpace ℝ (Fin 3), (∀ j, |q j| ≤ ρ) → q ∈ N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨ε / 2, by positivity, fun q hq => hεN ?_⟩
  rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_lt' hε]
  have h1 : ∑ k : Fin 3, ‖q k‖ ^ 2 ≤ 3 * (ε / 2) ^ 2 := by
    have h2 : ∀ k ∈ (Finset.univ : Finset (Fin 3)), ‖q k‖ ^ 2 ≤ (ε / 2) ^ 2 := fun k _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hq k) 2
    simpa using Finset.sum_le_sum h2
  nlinarith

end Skein

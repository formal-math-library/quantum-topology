/-
Series of smooth functions with bounded derivatives.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Series of smooth functions with bounded derivatives

Smooth functions, each with bounded derivatives of every order, can be multiplied by positive
factors so that their series converges to a smooth function whose derivative is the sum of the
derivatives.

## Main result

* `ComparisonTheorems.RegularNeighbourhood.exists_smooth_series`
-/

open scoped ContDiff

namespace ComparisonTheorems.RegularNeighbourhood

/-- **Smooth series.**  Smooth functions with bounded derivatives have a smooth series with positive
coefficients. -/
theorem exists_smooth_series {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : ℕ → E → ℝ}
    (hθ : ∀ j, ContDiff ℝ ∞ (θ j)) (hb : ∀ j k, ∃ B, ∀ x, ‖iteratedFDeriv ℝ k (θ j) x‖ ≤ B) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j) ∧ ContDiff ℝ ∞ (fun x => ∑' j, c j * θ j x) ∧
      (∀ x, Summable fun j => c j * θ j x) ∧
      ∀ x v, HasSum (fun j => c j * fderiv ℝ (θ j) x v)
        (fderiv ℝ (fun x => ∑' j, c j * θ j x) x v) := by
  choose B hB using hb
  -- one bound for all orders up to `j + 1`
  set M : ℕ → ℝ := fun j => 1 + ∑ k ∈ Finset.range (j + 2), |B j k| with hM
  have hM0 : ∀ j, 0 < M j := fun j =>
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun k _ => abs_nonneg _)
  have hBM : ∀ j k, k ≤ j + 1 → ∀ x, ‖iteratedFDeriv ℝ k (θ j) x‖ ≤ M j := fun j k hk x => by
    have h1 := Finset.single_le_sum (f := fun k => |B j k|) (fun k _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have h2 := (hB j k x).trans (le_abs_self _)
    simp only [hM]
    linarith
  have hgeom : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j := summable_geometric_two
  set c : ℕ → ℝ := fun j => (1 / 2) ^ j / M j with hc
  have hc0 : ∀ j, 0 < c j := fun j => div_pos (by positivity) (hM0 j)
  have hs : ∀ j, ContDiff ℝ ∞ fun x => c j * θ j x := fun j => contDiff_const.mul (hθ j)
  have hle : ∀ j k, k ≤ j + 1 → ∀ x,
      ‖iteratedFDeriv ℝ k (fun x => c j * θ j x) x‖ ≤ (1 / 2) ^ j := fun j k hk x => by
    have h1 : iteratedFDeriv ℝ k (fun x => c j * θ j x) x = c j • iteratedFDeriv ℝ k (θ j) x :=
      iteratedFDeriv_const_smul_apply' (a := c j) (i := k) (x := x)
        ((hθ j).contDiffAt.of_le (mod_cast le_top))
    rw [h1, norm_smul, Real.norm_of_nonneg (hc0 j).le, hc, div_mul_eq_mul_div, div_le_iff₀ (hM0 j)]
    exact mul_le_mul_of_nonneg_left (hBM j k hk x) (by positivity)
  have hsum : ∀ x, Summable fun j => c j * θ j x := fun x =>
    .of_norm_bounded hgeom fun j => by simpa using hle j 0 (Nat.zero_le _) x
  refine ⟨c, hc0, contDiff_tsum_of_eventually (v := fun _ j => (1 / 2 : ℝ) ^ j) hs
    (fun _ _ => hgeom) fun k _ => ?_, hsum, fun x v => ?_⟩
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop k] with j hj x
    exact hle j k (by omega) x
  · have h1 : ∀ j x, ‖fderiv ℝ (fun x => c j * θ j x) x‖ ≤ (1 / 2) ^ j := fun j x => by
      rw [← norm_iteratedFDeriv_one]
      exact hle j 1 (by omega) x
    have h2 : ∀ j, fderiv ℝ (fun x => c j * θ j x) x = c j • fderiv ℝ (θ j) x := fun j =>
      fderiv_const_mul ((hθ j).differentiable (by simp) x) _
    rw [fderiv_tsum_apply hgeom (fun j => (hs j).differentiable (by simp)) h1 (hsum x)]
    have h3 : Summable fun j => fderiv ℝ (fun x => c j * θ j x) x :=
      .of_norm_bounded hgeom fun j => h1 j x
    have h4 := h3.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ v)
    simpa [h2] using h4

end ComparisonTheorems.RegularNeighbourhood

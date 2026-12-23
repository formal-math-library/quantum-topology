/-
The elements of a normalised discrete group that move the base point a bounded amount.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Packing.Cusp
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bounded displacements in a discrete group normalised at a cusp

The elements that move the base point by at most a given amount form a finite set, and its size is
below a tower of height two in that amount and the gap of the cusp lattice.

## Main results

* `LowDimensionalTopology.CuspPacking.exists_finset_dist_le`: the finite set.
* `LowDimensionalTopology.CuspPacking.countBound_le_iteratedExp`: the bound as a tower.

This file contains auxiliary lemmas only.
-/

open Complex Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace LowDimensionalTopology.CuspPacking

variable {H : Subgroup (SL(2, ℂ))} {τ : ℂ}

/-- The elements that move the base point by at most `r` form a finite set of bounded size. -/
theorem exists_finset_dist_le [DiscreteTopology H] (h : IsNormalised H τ) (r : ℝ) :
    ∃ S : Finset (SL(2, ℂ)), S.card ≤ countBound τ (2 * Real.exp (max r 0)) ∧
      ∀ g, g ∈ S ↔ g ∈ H ∧ dist basePoint (g • basePoint) ≤ r := by
  classical
  set A := {g : SL(2, ℂ) | g ∈ H ∧ dist basePoint (g • basePoint) ≤ r}
  have hle : ∀ S : Finset (SL(2, ℂ)), (∀ g ∈ S, g ∈ A) →
      S.card ≤ countBound τ (2 * Real.exp (max r 0)) := fun S hS =>
    card_le_of_dist_le h (le_max_right _ _) (fun g hg => (hS g hg).1)
      fun g hg => (hS g hg).2.trans (le_max_left _ _)
  have hfin : A.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ :=
      Set.Infinite.exists_subset_card_eq hinf (countBound τ (2 * Real.exp (max r 0)) + 1)
    have := hle S fun g hg => hS hg
    omega
  exact ⟨hfin.toFinset, hle _ fun g hg => hfin.mem_toFinset.1 hg, fun g => hfin.mem_toFinset⟩

/-- **The count is below a tower.** -/
theorem countBound_le_iteratedExp {M : ℕ} {r : ℝ} (hr : r ≤ M) (hgap : 1 ≤ M * gap τ) :
    countBound τ (2 * Real.exp r) ≤ Diagram.iteratedExp 2 (M + 10) := by
  have hM : 1 ≤ M := by
    by_contra h
    simp only [not_le, Nat.lt_one_iff] at h
    simp [h] at hgap
    linarith
  have hg : 0 < gap τ := by
    by_contra hg
    nlinarith [(by exact_mod_cast hM : (1 : ℝ) ≤ M)]
  have he : Real.exp r ≤ 4 ^ M := by
    refine (Real.exp_le_exp.2 hr).trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) M
  have hpow : ∀ j : ℕ, j ≤ 2 ^ j := fun j => Nat.lt_two_pow_self.le
  have hceil : ⌈8 * (2 * Real.exp r) ^ 2 / gap τ⌉₊ ≤ 2 ^ (5 * M + 5) := by
    refine Nat.ceil_le.2 ?_
    rw [div_le_iff₀ hg]
    have h1 : 8 * (2 * Real.exp r) ^ 2 ≤ 2 ^ (4 * M + 5) := by
      calc 8 * (2 * Real.exp r) ^ 2 ≤ 8 * (2 * 4 ^ M) ^ 2 := by gcongr
        _ = 2 ^ (4 * M + 5) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          ring
    calc 8 * (2 * Real.exp r) ^ 2 ≤ 2 ^ (4 * M + 5) * (M * gap τ) :=
          h1.trans (le_mul_of_one_le_right (by positivity) hgap)
      _ ≤ 2 ^ (4 * M + 5) * (2 ^ M * gap τ) := by
          gcongr
          exact_mod_cast hpow M
      _ = ((2 ^ (5 * M + 5) : ℕ) : ℝ) * gap τ := by push_cast; ring
  calc countBound τ (2 * Real.exp r) ≤ (2 * 2 ^ (5 * M + 5) + 2) ^ 8 := by
        exact Nat.pow_le_pow_left (by omega) 8
    _ ≤ (2 ^ (5 * M + 7)) ^ 8 := by
        refine Nat.pow_le_pow_left ?_ 8
        have : 1 ≤ 2 ^ (5 * M + 5) := Nat.one_le_two_pow
        rw [pow_add 2 (5 * M) 7, pow_add 2 (5 * M) 5] at *
        omega
    _ ≤ 2 ^ (2 ^ (M + 10)) := by
        rw [← pow_mul]
        refine Nat.pow_le_pow_right two_pos ?_
        rw [pow_add]
        nlinarith [hpow M]
    _ = Diagram.iteratedExp 2 (M + 10) := by
        rw [iteratedExp_succ, iteratedExp_succ, iteratedExp_zero]

end LowDimensionalTopology.CuspPacking

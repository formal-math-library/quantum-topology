import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Expansions in powers of `1/N`

A sequence that has, for every `K`, an expansion of order `K` in the powers of `1/N` has one
sequence of coefficients that serves every order.

## Main results

* `VolumeConjecture.FigureEightExpansion.exists_coefficients`: the common coefficients.
-/

noncomputable section

namespace VolumeConjecture.FigureEightExpansion

open Finset Filter Topology

/-- The coefficients of a polynomial in `1/N` that is `O(N ^ (-K))`, of degree below `K`, vanish. -/
theorem eq_zero_of_bound : ∀ (K : ℕ) (d : ℕ → ℝ) (C : ℝ),
    (∀ᶠ N : ℕ in atTop, |∑ i ∈ range K, d i * ((N : ℝ)⁻¹) ^ i| ≤ C * ((N : ℝ)⁻¹) ^ K) →
      ∀ i < K, d i = 0 := by
  intro K
  induction K with
  | zero => intro d C _ i hi; omega
  | succ K ih =>
    intro d C h i hi
    have hx : Tendsto (fun N : ℕ => ((N : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have h0 : d 0 = 0 := by
      have hl : Tendsto (fun N : ℕ => ∑ i ∈ range (K + 1), d i * ((N : ℝ)⁻¹) ^ i) atTop
          (𝓝 (d 0)) := by
        have := tendsto_finsetSum (range (K + 1)) fun i _ => (hx.pow i).const_mul (d i)
        convert this using 2
        rw [sum_eq_single 0 (fun j _ hj => by simp [hj]) (fun hj => by simp at hj)]
        simp
      have hu : Tendsto (fun N : ℕ => C * ((N : ℝ)⁻¹) ^ (K + 1)) atTop (𝓝 0) := by
        simpa using (hx.pow (K + 1)).const_mul C
      exact abs_eq_zero.1 (le_antisymm (le_of_tendsto_of_tendsto hl.abs hu h) (abs_nonneg _))
    rcases i with _ | i
    · exact h0
    · refine ih (fun j => d (j + 1)) C ?_ i (by omega)
      filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
      have hpos : 0 < ((N : ℝ)⁻¹) := inv_pos.2 (by exact_mod_cast hN1)
      rw [sum_range_succ', h0, zero_mul, add_zero] at hN
      simp only [pow_succ, ← mul_assoc, ← sum_mul] at hN
      rw [abs_mul, abs_of_pos hpos] at hN
      exact le_of_mul_le_mul_right hN hpos

/-- One sequence of coefficients serves every order. -/
theorem exists_coefficients {s : ℕ → ℝ}
    (h : ∀ K, ∃ (c : ℕ → ℝ) (C : ℝ), ∀ᶠ N : ℕ in atTop,
      |s N - ∑ i ∈ range K, c i * ((N : ℝ)⁻¹) ^ i| ≤ C * ((N : ℝ)⁻¹) ^ K) :
    ∃ c : ℕ → ℝ, ∀ K, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      |s N - ∑ i ∈ range K, c i * ((N : ℝ)⁻¹) ^ i| ≤ C * ((N : ℝ)⁻¹) ^ K := by
  choose c C hC using h
  have hlow : ∀ K L, L ≤ K → ∃ D : ℝ, ∀ᶠ N : ℕ in atTop,
      |s N - ∑ i ∈ range L, c K i * ((N : ℝ)⁻¹) ^ i| ≤ D * ((N : ℝ)⁻¹) ^ L := by
    intro K L hLK
    refine ⟨|C K| + ∑ i ∈ Ico L K, |c K i|, ?_⟩
    filter_upwards [hC K, eventually_ge_atTop 1] with N hN hN1
    set x := ((N : ℝ)⁻¹)
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN1)
    rw [← sum_range_add_sum_Ico _ hLK, ← sub_sub] at hN
    have h1 : |∑ i ∈ Ico L K, c K i * x ^ i| ≤ (∑ i ∈ Ico L K, |c K i|) * x ^ L := by
      rw [sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx0 i)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 (mem_Ico.1 hi).1) (abs_nonneg _)
    have h2 : C K * x ^ K ≤ |C K| * x ^ L :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1 hLK) (abs_nonneg _))
    rw [abs_le] at hN h1 ⊢
    rw [add_mul]
    constructor <;> linarith
  refine ⟨fun i => c (i + 1) i, fun K => ⟨C K, (hC K).mono fun N hN => ?_⟩⟩
  refine le_of_eq_of_le (congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))) hN
  have hiK : i < K := mem_range.1 hi
  obtain ⟨D, hD⟩ := hlow K (i + 1) hiK
  have := eq_zero_of_bound (i + 1) (fun j => c (i + 1) j - c K j) (C (i + 1) + D) ?_ i (by omega)
  · dsimp only
    rw [sub_eq_zero.1 this]
  · filter_upwards [hC (i + 1), hD] with N h1 h2
    simp only [sub_mul, sum_sub_distrib]
    rw [abs_le] at h1 h2 ⊢
    rw [add_mul]
    constructor <;> linarith

end VolumeConjecture.FigureEightExpansion

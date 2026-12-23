/-
An invariant mean of bounded functions on the integers.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# An invariant mean on the integers

The limits of the averages over `0, …, N` along an ultrafilter finer than `atTop` give a mean of
the bounded functions on `ℤ` that is invariant under translation.

## Main results

* `Int.exists_invariantMean`: the mean, with the properties used downstream.
-/

open Filter Finset Topology

namespace Int

/-- **An invariant mean on `ℤ`**: on bounded functions it is additive, homogeneous, at most the
bound, the identity on constants and invariant under translations. -/
theorem exists_invariantMean :
    ∃ L : (ℤ → ℝ) → ℝ, (∀ (x : ℤ → ℝ) (C : ℝ), (∀ m, |x m| ≤ C) → |L x| ≤ C) ∧
      (∀ c : ℝ, L (fun _ => c) = c) ∧
      (∀ x y : ℤ → ℝ, (∃ C, ∀ m, |x m| ≤ C) → (∃ C, ∀ m, |y m| ≤ C) →
        L (fun m => x m + y m) = L x + L y) ∧
      (∀ (c : ℝ) (x : ℤ → ℝ), (∃ C, ∀ m, |x m| ≤ C) → L (fun m => c * x m) = c * L x) ∧
      ∀ (k : ℤ) (x : ℤ → ℝ), (∃ C, ∀ m, |x m| ≤ C) → L (fun m => x (m + k)) = L x := by
  let avg : (ℤ → ℝ) → ℕ → ℝ := fun x N => (∑ j ∈ range (N + 1), x j) / (N + 1)
  obtain ⟨U, hU⟩ : ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop :=
    ⟨Ultrafilter.of atTop, Ultrafilter.of_le atTop⟩
  let L : (ℤ → ℝ) → ℝ := fun x => limUnder (U : Filter ℕ) (avg x)
  have havg : ∀ (x : ℤ → ℝ) (C : ℝ), (∀ m, |x m| ≤ C) → ∀ N, |avg x N| ≤ C := by
    intro x C hC N
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1),
      div_le_iff₀ (by positivity)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ range (N + 1), |x j| ≤ ∑ _j ∈ range (N + 1), C := sum_le_sum fun j _ => hC j
      _ = C * ((N : ℝ) + 1) := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hlim : ∀ x : ℤ → ℝ, (∃ C, ∀ m, |x m| ≤ C) →
      Tendsto (avg x) (U : Filter ℕ) (𝓝 (L x)) := by
    rintro x ⟨C, hC⟩
    have hmem : ∀ N, avg x N ∈ Set.Icc (-C) C := fun N => abs_le.1 (havg x C hC N)
    have ht : Tendsto (avg x) (U : Filter ℕ) (𝓟 (Set.Icc (-C) C)) :=
      tendsto_principal.2 (Eventually.of_forall hmem)
    obtain ⟨l, -, hl⟩ := IsCompact.ultrafilter_le_nhds (isCompact_Icc (a := -C) (b := C))
      (Ultrafilter.map (avg x) U) ht
    exact tendsto_nhds_limUnder ⟨l, hl⟩
  have hshift : ∀ x : ℤ → ℝ, (∃ C, ∀ m, |x m| ≤ C) → L (fun m => x (m + 1)) = L x := by
    rintro x ⟨C, hC⟩
    refine tendsto_nhds_unique (hlim (fun m => x (m + 1)) ⟨C, fun m => hC (m + 1)⟩) ?_
    have hzero : Tendsto (fun N : ℕ => avg (fun m => x (m + 1)) N - avg x N) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun N : ℕ => 2 * C / ((N : ℝ) + 1)) (fun N => ?_)
        (tendsto_const_div_atTop_nhds_zero_nat (2 * C) |>.comp (tendsto_add_atTop_nat 1) |>.congr
          fun N => by simp)
      have key : (∑ j ∈ range (N + 1), x (j + 1)) - ∑ j ∈ range (N + 1), x j =
          x ((N + 1 : ℕ) : ℤ) - x ((0 : ℕ) : ℤ) := by
        rw [← sum_sub_distrib, ← sum_range_sub (fun j : ℕ => x j) (N + 1)]
        exact sum_congr rfl fun j _ => by push_cast; rfl
      simp only [avg]
      rw [Real.norm_eq_abs, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1), key]
      refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
      linarith [hC ((N + 1 : ℕ) : ℤ), hC ((0 : ℕ) : ℤ)]
    have h := (hzero.mono_left hU).add (hlim x ⟨C, hC⟩)
    simpa using h
  refine ⟨L, fun x C hC => le_of_tendsto (hlim x ⟨C, hC⟩).abs
    (Eventually.of_forall (havg x C hC)), fun c => ?_, fun x y hx hy => ?_, fun c x hx => ?_,
    fun k => ?_⟩
  · refine tendsto_nhds_unique (hlim (fun _ => c) ⟨|c|, fun _ => le_rfl⟩)
      (tendsto_const_nhds.congr fun N => ?_)
    change c = (∑ _j ∈ range (N + 1), c) / ((N : ℝ) + 1)
    rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_succ]
    field_simp
  · obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine tendsto_nhds_unique
      (hlim (fun m => x m + y m)
        ⟨C + D, fun m => (abs_add_le _ _).trans (add_le_add (hC m) (hD m))⟩)
      (((hlim x ⟨C, hC⟩).add (hlim y ⟨D, hD⟩)).congr fun N => ?_)
    simp only [avg, sum_add_distrib, add_div]
  · obtain ⟨C, hC⟩ := hx
    refine tendsto_nhds_unique (hlim (fun m => c * x m) ⟨|c| * C, fun m => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC m) (abs_nonneg c)⟩)
      (((hlim x ⟨C, hC⟩).const_mul c).congr fun N => ?_)
    simp only [avg, ← mul_sum, mul_div_assoc]
  · induction k using Int.induction_on with
    | zero => intro x _; simp
    | succ i ih =>
      intro x hx
      obtain ⟨C, hC⟩ := hx
      have h := hshift (fun j => x (j + i)) ⟨C, fun m => hC (m + i)⟩
      have e : (fun m => x (m + (i + 1))) = fun m => x (m + 1 + i) :=
        funext fun m => congrArg x (by ring)
      rw [e]
      exact h.trans (ih x ⟨C, hC⟩)
    | pred i ih =>
      intro x hx
      obtain ⟨C, hC⟩ := hx
      have h := hshift (fun j => x (j + (-(i : ℤ) - 1))) ⟨C, fun m => hC _⟩
      have e : (fun m : ℤ => x (m + 1 + (-(i : ℤ) - 1))) = fun m => x (m + -(i : ℤ)) :=
        funext fun m => congrArg x (by ring)
      rw [← h, e]
      exact ih x ⟨C, hC⟩

end Int

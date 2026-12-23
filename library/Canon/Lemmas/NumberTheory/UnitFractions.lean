import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Landau's bound for sums of unit fractions

For every `M` there are only finitely many ways of writing `1` as a sum of at most `M` unit
fractions (Landau 1903, in his proof that there are finitely many finite groups with a given
number of conjugacy classes).  This file proves the bound form: the denominators are bounded by
a number that depends on `M` only (`Nat.exists_bound_of_sum_div_eq_one`).
-/

namespace Nat

open Finset

universe u

/-- Landau's bound for an arbitrary positive rational number `q` in place of `1`: the
denominators of the fractions `m i / n i` with nonzero numerator, in a sum equal to `q` with
numerators of total at most `M`, are bounded by a number that depends on `M` and `q` only. -/
private theorem exists_bound_of_sum_div_eq (M : ℕ) : ∀ q : ℚ, 0 < q →
    ∃ L : ℕ, ∀ {ι : Type u} (s : Finset ι) (m n : ι → ℕ), ∑ i ∈ s, m i ≤ M →
      (∀ i ∈ s, 0 < n i) → ∑ i ∈ s, (m i : ℚ) / (n i : ℚ) = q →
      ∀ i ∈ s, m i ≠ 0 → n i ≤ L := by
  induction M with
  | zero =>
    intro q _
    refine ⟨0, fun s m n hm _ _ i hi hmi => ?_⟩
    exact absurd (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hm) i hi) hmi
  | succ M ih =>
    intro q hq
    classical
    -- `K` bounds the least denominator, `B j` the others when the least one is `j`
    set K : ℕ := ⌈((M : ℚ) + 1) / q⌉₊ with hK
    let B : ℕ → ℕ := fun j =>
      if h : 0 < q - 1 / (j : ℚ) then (ih (q - 1 / (j : ℚ)) h).choose else 0
    refine ⟨max K ((Finset.Icc 1 K).sup B), fun {ι} s m n hm hn hsum i hi hmi => ?_⟩
    -- an index `i₀` with nonzero numerator and least denominator
    have hne : (s.filter fun i => m i ≠ 0).Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hmi⟩⟩
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image _ n hne
    rw [Finset.mem_filter] at hi₀
    have hn₀ : 0 < n i₀ := hn i₀ hi₀.1
    have hn₀' : (0 : ℚ) < n i₀ := Nat.cast_pos.2 hn₀
    have hle : q ≤ ((M : ℚ) + 1) / n i₀ := by
      calc q = ∑ i ∈ s, (m i : ℚ) / (n i : ℚ) := hsum.symm
        _ ≤ ∑ i ∈ s, (m i : ℚ) / (n i₀ : ℚ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hmj : m j = 0
          · simp [hmj]
          · have h1 : n i₀ ≤ n j := hmin j (Finset.mem_filter.2 ⟨hj, hmj⟩)
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn₀' (Nat.cast_le.2 h1)
        _ = (∑ i ∈ s, (m i : ℚ)) / (n i₀ : ℚ) := (Finset.sum_div _ _ _).symm
        _ ≤ ((M : ℚ) + 1) / n i₀ := by
          refine div_le_div_of_nonneg_right ?_ hn₀'.le
          exact_mod_cast hm
    have hn₀K : n i₀ ≤ K := by
      have h1 : (n i₀ : ℚ) ≤ ((M : ℚ) + 1) / q := by
        rw [le_div_iff₀ hq]
        have := (le_div_iff₀ hn₀').1 hle
        linarith
      have h2 : (n i₀ : ℚ) ≤ (K : ℚ) := by
        rw [hK]
        exact h1.trans (Nat.le_ceil _)
      exact Nat.cast_le.1 h2
    -- lower the numerator at `i₀` by one
    have hm₀ : 1 ≤ m i₀ := Nat.one_le_iff_ne_zero.2 hi₀.2
    set m' : ι → ℕ := Function.update m i₀ (m i₀ - 1)
    have hm'₀ : m' i₀ = m i₀ - 1 := Function.update_self _ _ _
    have hm'ne : ∀ j, j ≠ i₀ → m' j = m j := fun j hj => Function.update_of_ne hj _ _
    have hsumm' : ∑ i ∈ s, m' i ≤ M := by
      have h1 := Finset.add_sum_erase s m hi₀.1
      have h2 := Finset.add_sum_erase s m' hi₀.1
      have h3 : ∑ j ∈ s.erase i₀, m' j = ∑ j ∈ s.erase i₀, m j :=
        Finset.sum_congr rfl fun j hj => hm'ne j (Finset.ne_of_mem_erase hj)
      omega
    have hsum' : ∑ i ∈ s, (m' i : ℚ) / (n i : ℚ) = q - 1 / (n i₀ : ℚ) := by
      have h1 := Finset.add_sum_erase s (fun j => (m j : ℚ) / (n j : ℚ)) hi₀.1
      have h2 := Finset.add_sum_erase s (fun j => (m' j : ℚ) / (n j : ℚ)) hi₀.1
      have h3 : ∑ j ∈ s.erase i₀, (m' j : ℚ) / (n j : ℚ) =
          ∑ j ∈ s.erase i₀, (m j : ℚ) / (n j : ℚ) :=
        Finset.sum_congr rfl fun j hj => by rw [hm'ne j (Finset.ne_of_mem_erase hj)]
      have h4 : (m' i₀ : ℚ) = (m i₀ : ℚ) - 1 := by
        rw [hm'₀, Nat.cast_sub hm₀, Nat.cast_one]
      rw [← h2, h3, h4, ← hsum, ← h1, sub_div]
      ring
    have hKL : K ≤ max K ((Finset.Icc 1 K).sup B) := le_max_left _ _
    by_cases hi₀i : i = i₀
    · rw [hi₀i]
      exact hn₀K.trans hKL
    · have hm'i : m' i ≠ 0 := by rwa [hm'ne i hi₀i]
      have hpos : 0 < q - 1 / (n i₀ : ℚ) := by
        rw [← hsum']
        have h1 : (0 : ℚ) < (m' i : ℚ) / (n i : ℚ) :=
          _root_.div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hm'i)) (Nat.cast_pos.2 (hn i hi))
        exact lt_of_lt_of_le h1 (Finset.single_le_sum
          (f := fun j => (m' j : ℚ) / (n j : ℚ))
          (fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hi)
      have hB : B (n i₀) = (ih (q - 1 / (n i₀ : ℚ)) hpos).choose := dif_pos hpos
      have h1 : n i ≤ B (n i₀) := by
        rw [hB]
        exact (ih (q - 1 / (n i₀ : ℚ)) hpos).choose_spec s m' n hsumm' hn hsum' i hi hm'i
      have h2 : B (n i₀) ≤ (Finset.Icc 1 K).sup B :=
        Finset.le_sup (f := B) (Finset.mem_Icc.2 ⟨hn₀, hn₀K⟩)
      exact h1.trans (h2.trans (le_max_right _ _))

/-- **Landau's bound.** For every `M` there is a bound `L` such that, whenever `1` is a sum of
fractions `m i / n i` with natural numerators of total at most `M` and positive natural
denominators, every denominator with a nonzero numerator is at most `L`. -/
theorem exists_bound_of_sum_div_eq_one (M : ℕ) :
    ∃ L : ℕ, ∀ {ι : Type u} (s : Finset ι) (m n : ι → ℕ), ∑ i ∈ s, m i ≤ M →
      (∀ i ∈ s, 0 < n i) → ∑ i ∈ s, (m i : ℚ) / (n i : ℚ) = 1 →
      ∀ i ∈ s, m i ≠ 0 → n i ≤ L :=
  exists_bound_of_sum_div_eq M 1 one_pos

end Nat

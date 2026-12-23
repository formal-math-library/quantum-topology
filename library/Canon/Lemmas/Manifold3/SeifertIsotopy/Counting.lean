/-
The Euler count for a surface cut by a cabling annulus in spanning arcs.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Algebra.Ring.Int.Units

/-!
# Surfaces meeting a fibre in spanning arcs

Let a closed oriented surface meet an exceptional fibre of index `α` in `n` points and its cabling
annulus in spanning arcs only. The arcs form a graph with `n` vertices and `α n` edges; its faces
lie in two solid tori. On a side with meridional slope every boundary circle of a face has the same
number `k` of corners, on the other side no face is a disc, and not both sides are meridional.
Thus the Euler characteristic is at most `n - α n + D` with `k D ≤ α n`. For a surface of genus at
most two and `α ≥ 3` three configurations are left, all with equality.

## Main results

* `Manifold3.SeifertIsotopy.sum_le_card_discs`
* `Manifold3.SeifertIsotopy.spanning_cases_of_neg_two_le`
* `Manifold3.SeifertIsotopy.spanning_lt_zero`
* `Manifold3.SeifertIsotopy.spanning_lt_neg_two`
* `Manifold3.SeifertIsotopy.eq_empty_of_sum_sign_eq_zero`
-/

namespace Manifold3.SeifertIsotopy

/-- Faces have Euler characteristic at most one, those with one are discs with `k` corners each,
so the characteristics add up to at most a number `D` with `k * D` at most the corners. -/
theorem sum_le_card_discs {ι : Type*} [Fintype ι] (χ : ι → ℤ) (corners : ι → ℕ) (k : ℕ)
    (hone : ∀ f, χ f ≤ 1) (hdisc : ∀ f, χ f = 1 → corners f = k) :
    ∃ D : ℕ, ∑ f, χ f ≤ D ∧ k * D ≤ ∑ f, corners f := by
  classical
  refine ⟨(Finset.univ.filter fun f => χ f = 1).card, ?_, ?_⟩
  · rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have := hone f
    split_ifs with h <;> push_cast <;> omega
  · calc k * (Finset.univ.filter fun f => χ f = 1).card
        = ∑ f ∈ Finset.univ.filter fun f => χ f = 1, corners f := by
          rw [Finset.sum_congr rfl fun f hf => hdisc f (Finset.mem_filter.1 hf).2, Finset.sum_const,
            Nat.nsmul_eq_mul, mul_comm]
      _ ≤ ∑ f, corners f := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- A component whose points all have one sign and whose signs cancel has no point. -/
theorem eq_empty_of_sum_sign_eq_zero {V : Type*} (s : Finset V) (sign : V → ℤˣ) (ε : ℤˣ)
    (hsign : ∀ v ∈ s, sign v = ε) (hsum : ∑ v ∈ s, (sign v : ℤ) = 0) : s = ∅ := by
  rw [Finset.sum_congr rfl fun v hv => by rw [hsign v hv], Finset.sum_const, nsmul_eq_mul] at hsum
  rcases mul_eq_zero.1 hsum with h | h
  · exact Finset.card_eq_zero.1 (by exact_mod_cast h)
  · exact absurd h ε.ne_zero

/-- With `2 m` points, disc faces only on a side with `k ≥ 2` corners to a circle, hence
`k ∣ α m`, and index `α ≥ 3`, genus at most two leaves three configurations, with equality. -/
theorem spanning_cases_of_neg_two_le {α k m D : ℕ} (hα : 3 ≤ α) (hk : 2 ≤ k) (hm : 0 < m)
    (hdvd : k ∣ α * m) (hD : k * D ≤ α * (2 * m))
    (hχ : (-2 : ℤ) ≤ 2 * m - α * (2 * m) + D) :
    ((α = 4 ∧ k = 2 ∧ m = 1) ∨ (α = 3 ∧ k = 2 ∧ m = 2) ∨ (α = 3 ∧ k = 3 ∧ m = 1)) ∧
      (2 * m - α * (2 * m) + D : ℤ) = -2 := by
  obtain ⟨j, hj⟩ := hdvd
  have hDj : D ≤ 2 * j := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < k by omega)
    calc k * D ≤ α * (2 * m) := hD
      _ = k * (2 * j) := by rw [Nat.mul_left_comm, hj, Nat.mul_left_comm]
  have h2j : 2 * j ≤ α * m := hj ▸ Nat.mul_le_mul_right j hk
  have hαm : α * m ≤ 2 * m + 2 := by
    have : (α * m : ℤ) ≤ 2 * m + 2 := by
      have : (D : ℤ) ≤ α * m := by exact_mod_cast hDj.trans h2j
      linarith
    exact_mod_cast this
  have hm2 : m ≤ 2 := by
    have := Nat.mul_le_mul_right m hα
    omega
  have hα4 : α ≤ 4 := by
    have := Nat.mul_le_mul_left α hm
    interval_cases m <;> omega
  have hk8 : k ≤ 8 := by
    have hpos : 0 < k * j := hj ▸ Nat.mul_pos (by omega) hm
    calc k ≤ k * j := Nat.le_mul_of_pos_right k (Nat.pos_of_mul_pos_left hpos)
      _ ≤ 8 := by rw [← hj]; exact le_trans (Nat.mul_le_mul hα4 hm2) (by norm_num)
  interval_cases α <;> interval_cases m <;> interval_cases k <;> omega

/-- No torus or pair of tori meets a fibre of index at least three in spanning arcs only. -/
theorem spanning_lt_zero {α k m D : ℕ} (hα : 3 ≤ α) (hk : 2 ≤ k) (hm : 0 < m)
    (hD : k * D ≤ α * (2 * m)) : (2 * m - α * (2 * m) + D : ℤ) < 0 := by
  have h : 2 * D ≤ α * (2 * m) := (Nat.mul_le_mul_right D hk).trans hD
  have hαm := Nat.mul_le_mul_right m hα
  zify at h hαm hm
  linarith

/-- Without a meridional side genus at most two is impossible for index at least three. -/
theorem spanning_lt_neg_two {α m : ℕ} (hα : 3 ≤ α) (hm : 0 < m) :
    (2 * m - α * (2 * m) : ℤ) < -2 := by
  have hαm := Nat.mul_le_mul_right m hα
  zify at hαm hm
  linarith

end Manifold3.SeifertIsotopy

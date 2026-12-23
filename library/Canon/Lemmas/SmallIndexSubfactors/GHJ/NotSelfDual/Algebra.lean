import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The branch block of a self-dual 3311 lattice is contradictory

Let `u`, `v`, `z`, `p`, `q`, `s` be the entries of a symmetric block indexed by the three vertices
of depth four of 3311, of weights `a = x + 1` and `x`, `x`. If the rows sum to `-a / x`, `-1`,
`-1`, the first row has the inner product `-a ^ 2 / x` with the two others and
`‖u‖ = ‖v‖ = a`, `‖q‖ = x > 1`, then `u + v = 0` or `z = u v / (a x)`, and both are impossible.

## Main results

* `SmallIndexSubfactors.GHJ.false_of_symmetric_branch_block`: there is no such block.
-/

open Complex

namespace SmallIndexSubfactors.GHJ

/-- Multiples of the two entries of the first row: `q̄ (v - u)` in terms of `u` and `z`. -/
private theorem conj_mul_sub_eq {a x : ℝ} (hx : x ≠ 0) {u v z p q : ℂ}
    (nu : normSq u = a ^ 2) (h : u + p + q = -1)
    (o : (starRingEnd ℂ) z * u / a + (starRingEnd ℂ) u * p / x + (starRingEnd ℂ) v * q / x =
      -((a : ℂ) ^ 2 / x)) (ha0 : a ≠ 0) :
    (a : ℂ) * ((starRingEnd ℂ) q * (v - u)) = a * u - x * z * (starRingEnd ℂ) u := by
  have hu : (starRingEnd ℂ) u * u = (a : ℂ) ^ 2 := by
    rw [← normSq_eq_conj_mul_self, nu]
    push_cast
    rfl
  have hp : p = -1 - u - q := by linear_combination h
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0
  field_simp at o
  have e : (a : ℂ) * ((starRingEnd ℂ) v * q - (starRingEnd ℂ) u * q) =
      a * (starRingEnd ℂ) u - x * (starRingEnd ℂ) z * u := by
    rw [hp] at o
    linear_combination o + (a : ℂ) * hu
  have := congrArg (starRingEnd ℂ) e
  simp only [map_mul, map_sub, conj_conj, conj_ofReal] at this
  linear_combination this

/-- **No symmetric branch block.** The equations of the branch block of a self-dual lattice with
both graphs 3311 have no solution. -/
theorem false_of_symmetric_branch_block {a x : ℝ} (hx : 1 < x) (ha : a = x + 1)
    {u v z p q s : ℂ} (nu : normSq u = a ^ 2) (nv : normSq v = a ^ 2) (nq : normSq q = x ^ 2)
    (hz : z + u + v = -((a : ℂ) / x)) (hu : u + p + q = -1) (hv : v + q + s = -1)
    (ou : (starRingEnd ℂ) z * u / a + (starRingEnd ℂ) u * p / x + (starRingEnd ℂ) v * q / x =
      -((a : ℂ) ^ 2 / x))
    (ov : (starRingEnd ℂ) z * v / a + (starRingEnd ℂ) u * q / x + (starRingEnd ℂ) v * s / x =
      -((a : ℂ) ^ 2 / x)) : False := by
  have ha0 : 0 < a := by linarith
  have hx0 : x ≠ 0 := by linarith
  have hac : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha0.ne'
  have hxc : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0
  have e₁ := conj_mul_sub_eq hx0 nu hu ou ha0.ne'
  have e₂ := conj_mul_sub_eq hx0 nv (v := u) (z := z) (p := s) (q := q) (by linear_combination hv)
    (by linear_combination ov) ha0.ne'
  have cu : (starRingEnd ℂ) u * u = (a : ℂ) ^ 2 := by
    rw [← normSq_eq_conj_mul_self, nu]
    push_cast
    rfl
  have cv : (starRingEnd ℂ) v * v = (a : ℂ) ^ 2 := by
    rw [← normSq_eq_conj_mul_self, nv]
    push_cast
    rfl
  have hu0 : u ≠ 0 := fun h => by
    rw [h, normSq_zero] at nu
    nlinarith
  have hv0 : v ≠ 0 := fun h => by
    rw [h, normSq_zero] at nv
    nlinarith
  have key : (u + v) * (u * v - z * (a * x)) = 0 := by
    have h1 : (a : ℂ) * ((u + v) * (u * v - z * (a * x))) = 0 := by
      linear_combination u * v * (-e₁) + u * v * (-e₂) + x * z * v * cu + x * z * u * cv
    exact (mul_eq_zero.1 h1).resolve_left hac
  rcases mul_eq_zero.1 key with h | h
  · -- the two entries are opposite
    obtain rfl : v = -u := by linear_combination h
    have hz' : z = -((a : ℂ) / x) := by linear_combination hz
    have e : -(2 * (starRingEnd ℂ) q * u) = u + (starRingEnd ℂ) u := by
      refine mul_left_cancel₀ hac ?_
      have hxz : (x : ℂ) * z = -a := by rw [hz', mul_neg, mul_div_cancel₀ _ hxc]
      linear_combination e₁ - (starRingEnd ℂ) u * hxz
    have hn := congrArg normSq e
    rw [normSq_neg, normSq_mul, normSq_mul, normSq_conj, nq, nu, add_conj, normSq_ofReal] at hn
    have h2 : normSq (2 : ℂ) = 4 := by norm_num [normSq_apply]
    rw [h2] at hn
    have hre : u.re * u.re ≤ a ^ 2 := by
      rw [← nu, normSq_apply]
      nlinarith
    nlinarith [mul_pos (mul_pos ha0 ha0) (show 0 < x ^ 2 - 1 by nlinarith)]
  · -- the diagonal entry is `u v / (a x)`
    have hz' : z * (a * x) = u * v := by linear_combination -h
    have e : ((starRingEnd ℂ) q + 1) * (v - u) = 0 := by
      refine mul_left_cancel₀ hac ?_
      refine mul_left_cancel₀ hac ?_
      linear_combination (a : ℂ) * e₁ - (starRingEnd ℂ) u * hz' - v * cu
    rcases mul_eq_zero.1 e with hq | huv
    · have hn := congrArg normSq (eq_neg_of_add_eq_zero_left hq)
      rw [normSq_conj, nq, normSq_neg, normSq_one] at hn
      nlinarith
    · have hvu : v = u := by linear_combination huv
      rw [hvu] at hz hz'
      have hre : u + (starRingEnd ℂ) u + ((2 * a * x : ℝ) : ℂ) = 0 := by
        refine mul_left_cancel₀ hu0 ?_
        have hzv : z = -((a : ℂ) / x) - 2 * u := by linear_combination hz
        rw [hzv] at hz'
        field_simp at hz'
        push_cast
        linear_combination (-1 : ℂ) * hz' + cu
      rw [add_conj, ← ofReal_add, ofReal_eq_zero] at hre
      have hle : u.re * u.re ≤ a ^ 2 := by
        rw [← nu, normSq_apply]
        nlinarith
      have hre' : u.re = -(a * x) := by linarith
      rw [hre'] at hle
      nlinarith [mul_pos (mul_pos ha0 ha0) (show 0 < x ^ 2 - 1 by nlinarith)]

end SmallIndexSubfactors.GHJ

/-
Two sums over nodes from the interpolation formula of Lagrange.
-/
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Two sums over nodes

For nodes `x i` and a scalar `t` the sums `∑ᵢ ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)` and its
weighting by `xᵢ` are `1 + t + ⋯ + t^(N-1)` and `t^(N-1) ∑ xᵢ`, the identities behind the first
difference operator of Macdonald at constants and at `e₁`.

## Main results

* `LowDimensionalTopology.sub_one_mul_sum_prod_div`: the plain sum;
* `LowDimensionalTopology.sub_one_mul_sum_mul_prod_div`: the weighted sum.
-/

open Finset Polynomial

namespace LowDimensionalTopology

variable {ι F : Type*} [DecidableEq ι] [Field F] {s : Finset ι} {x : ι → F} {t : F}

omit [DecidableEq ι] in
/-- The difference `∏ (t X - x_k) - t ^ N ∏ (X - x_k)`, with `t` pulled out of the first
product. -/
theorem C_pow_mul_prod_sub (ht : t ≠ 0) :
    C (t ^ s.card) * (∏ i ∈ s, (X - C (x i / t)) - ∏ i ∈ s, (X - C (x i))) =
      ∏ i ∈ s, (C t * X - C (x i)) - C (t ^ s.card) * ∏ i ∈ s, (X - C (x i)) := by
  rw [mul_sub, map_pow, ← prod_const, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [mul_sub, ← map_mul, mul_div_cancel₀ _ ht]

/-- The value of the difference at a node. -/
theorem eval_prod_sub_node {i : ι} (hi : i ∈ s) :
    (∏ k ∈ s, (C t * X - C (x k)) - C (t ^ s.card) * ∏ k ∈ s, (X - C (x k))).eval (x i) =
      (t - 1) * x i * ∏ k ∈ s.erase i, (t * x i - x k) := by
  simp only [eval_sub, eval_mul, eval_prod, eval_C, eval_X]
  rw [prod_eq_zero (f := fun k => x i - x k) hi (sub_self _), mul_zero, sub_zero,
    ← mul_prod_erase s _ hi]
  ring

omit [DecidableEq ι] in
/-- The degree of the difference is less than the number of nodes. -/
theorem degree_prod_sub_lt (ht : t ≠ 0) :
    (∏ i ∈ s, (C t * X - C (x i)) - C (t ^ s.card) * ∏ i ∈ s, (X - C (x i))).degree <
      s.card := by
  rw [← C_pow_mul_prod_sub ht, degree_C_mul (pow_ne_zero _ ht)]
  have h : ∀ y : ι → F, (∏ i ∈ s, (X - C (y i))).degree = (s.card : WithBot ℕ) := fun y => by
    simp [degree_prod]
  refine (degree_sub_lt_left ?_ ?_ ?_).trans_le (h _).le
  · rw [h, h]
  · exact (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  · rw [(monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).leadingCoeff,
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).leadingCoeff]

/-- **The weighted sum**: `(t - 1) ∑ xᵢ ∏ (t xᵢ - x_k) / (xᵢ - x_k)` is
`(t - 1) t ^ (N - 1) ∑ xᵢ`. -/
theorem sub_one_mul_sum_mul_prod_div (hx : Set.InjOn x s) (ht : t ≠ 0) :
    (t - 1) * ∑ i ∈ s, x i * ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) =
      (t ^ s.card - t ^ s.card / t) * ∑ i ∈ s, x i := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := Lagrange.coeff_eq_sum hx (degree_prod_sub_lt (t := t) (x := x) ht)
  rw [← C_pow_mul_prod_sub ht, coeff_C_mul, coeff_sub,
    prod_X_sub_C_coeff_card_pred _ _ hs.card_pos,
    prod_X_sub_C_coeff_card_pred _ _ hs.card_pos, ← Finset.sum_div] at h
  rw [mul_sum]
  refine Eq.trans ?_ (Eq.trans h.symm ?_)
  · refine sum_congr rfl fun i hi => ?_
    rw [C_pow_mul_prod_sub ht, eval_prod_sub_node hi, prod_div_distrib]
    ring
  · ring

/-- **The plain sum**: `(t - 1) ∑ ∏ (t xᵢ - x_k) / (xᵢ - x_k)` is `t ^ N - 1`. -/
theorem sub_one_mul_sum_prod_div (hx : Set.InjOn x s) (h0 : ∀ i ∈ s, x i ≠ 0) (ht : t ≠ 0) :
    (t - 1) * ∑ i ∈ s, ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) = t ^ s.card - 1 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- the nodes with zero adjoined
  set y : Option ι → F := fun o => o.elim 0 x with hy
  have hinj : Set.InjOn y (insertNone s : Finset (Option ι)) := by
    rintro (_ | i) ha (_ | j) hb e <;> simp only [mem_coe, some_mem_insertNone] at ha hb
    · rfl
    · exact absurd e.symm (h0 j hb)
    · exact absurd e (h0 i ha)
    · exact congrArg some (hx ha hb e)
  have hd := degree_prod_sub_lt (t := t) (x := x) (s := s) ht
  have hI : insertNone s = cons none (s.map Function.Embedding.some) (by simp) := by
    ext o; cases o <;> simp
  have h := Lagrange.coeff_eq_sum hinj (hd.trans_le (Nat.cast_le.2
    ((Nat.le_succ _).trans_eq (card_insertNone s).symm)))
  rw [card_insertNone, Nat.add_sub_cancel, coeff_eq_zero_of_degree_lt hd,
    hI, sum_cons] at h
  have hn : (eval (y none)
      (∏ i ∈ s, (C t * X - C (x i)) - C (t ^ s.card) * ∏ i ∈ s, (X - C (x i)))) /
      (∏ j ∈ (insertNone s).erase none, (y none - y j)) = 1 - t ^ s.card := by
    have he : (insertNone s).erase none = s.map Function.Embedding.some := by
      ext o; cases o <;> simp
    rw [he, prod_map]
    simp only [hy, Option.elim_none, Option.elim_some, Function.Embedding.some_apply, eval_sub,
      eval_mul, eval_prod, eval_C, eval_X, mul_zero]
    rw [sub_div, mul_div_assoc, div_self (prod_ne_zero_iff.2 fun i hi => by simpa using h0 i hi),
      mul_one]
  rw [← hI, hn, sum_map] at h
  rw [mul_sum]
  refine (sum_congr rfl fun i hi => ?_).trans (by linear_combination -h)
  have he : (insertNone s).erase (some i) =
      insert none ((s.erase i).map Function.Embedding.some) := by
    ext o; cases o <;> simp
  simp only [Function.Embedding.some_apply, he]
  rw [prod_insert (by simp), prod_map]
  simp only [hy, Option.elim_none, Option.elim_some, Function.Embedding.some_apply, sub_zero]
  rw [eval_prod_sub_node hi, prod_div_distrib]
  have := h0 i hi
  field_simp

end LowDimensionalTopology

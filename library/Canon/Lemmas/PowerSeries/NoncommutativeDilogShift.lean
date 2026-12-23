import Canon.Lemmas.PowerSeries.NoncommutativeDilog
import Mathlib.Algebra.BigOperators.Field

/-!
# Coefficients and shifts of the quantum dilogarithm of a noncommutative series

The coefficients `c m` of the quantum dilogarithm in closed form, its expansion at a monomial,
the difference equation `Ψ(q² v) = (1 + q v) Ψ(v)` with its iterates, and the conjugation rule
`Ψ(v) x = x Ψ(c v)` for `v x = c x v`, which turns conjugation by a quantum dilogarithm into
multiplication by a finite product on a `q`-commuting element.
-/

open Finset PowerSeries

namespace NoncommutativeDilog

variable {k : Type*} [Field k] {q : k} {A : Type*} [Ring A] [Algebra k A]

/-- The quantum dilogarithm at a monomial `x X ^ d`: the coefficient at `X ^ (j d)` is
`c j • x ^ j`, and the others vanish. -/
theorem coeff_dilog_monomial (q : k) {d : ℕ} (hd : 0 < d) (x : A) (n : ℕ) :
    coeff n (dilog q (monomial d x)) =
      if d ∣ n then dilogCoeff q (n / d) • x ^ (n / d) else 0 := by
  have hpow : ∀ m : ℕ, (monomial d x : A⟦X⟧) ^ m = monomial (m * d) (x ^ m) := by
    intro m
    induction m with
    | zero =>
      rw [pow_zero, pow_zero, Nat.zero_mul, monomial_zero_eq_C_apply, map_one]
    | succ m ih => rw [pow_succ, ih, monomial_mul_monomial, ← pow_succ, Nat.succ_mul]
  rw [dilog, coeff_mk, map_sum]
  simp only [LinearMap.map_smul_of_tower, hpow, coeff_monomial]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [Nat.mul_div_cancel_left j hd,
      sum_eq_single_of_mem j (mem_range.2 (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left j hd)))]
    · rw [if_pos (mul_comm d j)]
    · intro m _ hm
      rw [if_neg, smul_zero]
      rw [mul_comm d j]
      exact fun e => hm (Nat.eq_of_mul_eq_mul_right hd e).symm
  · refine sum_eq_zero fun m _ => ?_
    rw [if_neg, smul_zero]
    exact fun e => h ⟨m, by rw [e, mul_comm]⟩

/-- The difference equation `Ψ(q² v) = (1 + q v) Ψ(v)`. -/
theorem dilog_sq_smul (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {v : A⟦X⟧}
    (hv : constantCoeff v = 0) :
    dilog q (q ^ 2 • v) = (1 + q • v) * dilog q v := by
  have hv' : constantCoeff (q ^ 2 • v) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
      coeff_zero_eq_constantCoeff_apply, hv, smul_zero]
  ext n
  rw [coeff_dilog hv' n.lt_succ_self, coeff_mul_congr (f' := 1 + q • v) (fun _ _ => rfl)
    (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi)), sum_range_succ', add_mul, one_mul,
    map_add]
  conv_rhs => rw [mul_sum, sum_range_succ', sum_range_succ (fun m => q • v * _)]
  simp only [smul_pow, smul_smul, pow_zero, dilogCoeff_zero, map_add, map_sum, mul_smul_comm,
    smul_mul_assoc, LinearMap.map_smul_of_tower, ← pow_succ', ← pow_mul]
  have hz : coeff n (v ^ (n + 1)) = 0 := coeff_pow_eq_zero hv n.lt_succ_self
  rw [hz, smul_zero, add_zero]
  rw [one_smul, add_right_comm, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  rw [← add_smul]
  congr 1
  linear_combination dilogCoeff_succ hq m

/-- The iterated difference equation: `Ψ(q ^ (2 s) v)` is `Ψ(v)` times
`(1 + q ^ (2 s - 1) v) ⋯ (1 + q v)`. -/
theorem dilog_pow_smul (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) {v : A⟦X⟧}
    (hv : constantCoeff v = 0) (s : ℕ) :
    dilog q (q ^ (2 * s) • v) =
      ((List.range s).map fun r => 1 + q ^ (2 * r + 1) • v).reverse.prod * dilog q v := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hv' : constantCoeff (q ^ (2 * s) • v) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
        coeff_zero_eq_constantCoeff_apply, hv, smul_zero]
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.prod_append, List.prod_singleton, mul_assoc, ← ih,
      show q ^ (2 * (s + 1)) • v = q ^ 2 • q ^ (2 * s) • v by rw [smul_smul]; congr 1; ring,
      dilog_sq_smul hq hv', smul_smul, ← pow_succ']

/-- If `v x = c x v`, moving `x` to the left past `Ψ(v)` rescales its argument by `c`. -/
theorem dilog_mul_of_comm {x v : A⟦X⟧} {c : k} (hv : constantCoeff v = 0)
    (h : v * x = c • (x * v)) : dilog q v * x = x * dilog q (c • v) := by
  have hv' : constantCoeff (c • v) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, LinearMap.map_smul_of_tower,
      coeff_zero_eq_constantCoeff_apply, hv, smul_zero]
  have hpow : ∀ m : ℕ, v ^ m * x = x * (c • v) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, pow_succ, mul_assoc,
        mul_smul_comm, mul_smul_comm]
  ext n
  rw [coeff_mul_congr (g' := x) (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi))
    (fun _ _ => rfl), coeff_mul_congr (f' := x) (fun _ _ => rfl)
    (fun i hi => coeff_dilog hv' (Nat.lt_succ_of_le hi))]
  simp only [mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hpow]

end NoncommutativeDilog

/-
Evenly spaced points of the circle are far apart.
-/
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Evenly spaced points of the circle

* `Circle.one_le_mul_norm_one_sub`: a `b`-th root of unity other than `1` is at distance at least
  `1/b` from `1`.
* `Circle.one_div_le_norm_exp_sub`: the points `exp (2πi j / b)`, for distinct `j` below `b`, are
  at distance at least `1/b` from each other.
-/

namespace Circle

/-- Two distinct `b`-th roots of unity are at distance at least `1/b`: a complex number `w ≠ 1`
of norm `1` with `w ^ b = 1` satisfies `1 ≤ b |1 - w|`. -/
theorem one_le_mul_norm_one_sub {w : ℂ} {b : ℕ} (hb : 0 < b) (hw : ‖w‖ = 1) (hwb : w ^ b = 1)
    (h1 : w ≠ 1) : 1 ≤ (b : ℝ) * ‖1 - w‖ := by
  have hsum : ∑ i ∈ Finset.range b, w ^ i = 0 := by
    have h := mul_geom_sum w b
    rw [hwb, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h1)
  have hpow : ∀ i : ℕ, ‖1 - w ^ i‖ ≤ i * ‖1 - w‖ := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have h : 1 - w ^ (i + 1) = (1 - w ^ i) + w ^ i * (1 - w) := by ring
      rw [h]
      calc ‖(1 - w ^ i) + w ^ i * (1 - w)‖ ≤ ‖1 - w ^ i‖ + ‖w ^ i * (1 - w)‖ := norm_add_le _ _
        _ ≤ i * ‖1 - w‖ + ‖1 - w‖ := by
            rw [norm_mul, norm_pow, hw, one_pow, one_mul]
            linarith
        _ = ((i + 1 : ℕ) : ℝ) * ‖1 - w‖ := by
            push_cast
            ring
  have hb0 : (b : ℂ) = ∑ i ∈ Finset.range b, (1 - w ^ i) := by
    rw [Finset.sum_sub_distrib, hsum, sub_zero]
    simp
  have h2 : (b : ℝ) ≤ ∑ i ∈ Finset.range b, (b : ℝ) * ‖1 - w‖ := by
    calc (b : ℝ) = ‖(b : ℂ)‖ := (Complex.norm_natCast b).symm
      _ = ‖∑ i ∈ Finset.range b, (1 - w ^ i)‖ := by rw [← hb0]
      _ ≤ ∑ i ∈ Finset.range b, ‖1 - w ^ i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ Finset.range b, (b : ℝ) * ‖1 - w‖ := Finset.sum_le_sum fun i hi =>
          (hpow i).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Finset.mem_range.1 hi).le) (norm_nonneg _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  by_contra hlt
  rw [not_le] at hlt
  nlinarith

/-- The points `exp (2πi j / b)` and `exp (2πi k / b)`, for distinct `j` and `k` below `b`, are at
distance at least `1/b`. -/
theorem one_div_le_norm_exp_sub {b : ℕ} {j k : Fin b} (hjk : j ≠ k) :
    1 / (b : ℝ) ≤
      ‖(Circle.exp (2 * Real.pi * j / b) : ℂ) - (Circle.exp (2 * Real.pi * k / b) : ℂ)‖ := by
  have hb : 0 < b := Fin.pos j
  have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
  -- the quotient of the two points is a root of unity different from `1`
  have hw : Circle.exp (2 * Real.pi * j / b) / Circle.exp (2 * Real.pi * k / b) ≠ 1 := by
    intro h
    rw [div_eq_one, Circle.exp_eq_exp] at h
    obtain ⟨m, hm⟩ := h
    have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : ((j : ℕ) : ℝ) = (k : ℕ) + m * b := by
      field_simp at hm
      nlinarith
    have h2 : ((j : ℕ) : ℤ) = (k : ℕ) + m * b := by exact_mod_cast h1
    have hj := j.2
    have hk := k.2
    have hm0 : m = 0 := by
      by_contra hm0
      rcases lt_or_gt_of_ne hm0 with hneg | hpos
      · have : m * (b : ℤ) ≤ -1 * b := by nlinarith
        omega
      · have : 1 * (b : ℤ) ≤ m * b := by nlinarith
        omega
    rw [hm0] at h2
    exact hjk (Fin.ext (by omega))
  have hwb : (Circle.exp (2 * Real.pi * j / b) / Circle.exp (2 * Real.pi * k / b)) ^ b = 1 := by
    rw [div_pow, ← Circle.exp_natCast_mul, ← Circle.exp_natCast_mul,
      show (b : ℝ) * (2 * Real.pi * j / b) = 2 * Real.pi * ((j : ℕ) : ℤ) by
        push_cast
        field_simp,
      show (b : ℝ) * (2 * Real.pi * k / b) = 2 * Real.pi * ((k : ℕ) : ℤ) by
        push_cast
        field_simp,
      Circle.exp_two_pi_mul_int, Circle.exp_two_pi_mul_int, div_one]
  have key := one_le_mul_norm_one_sub hb
    (Circle.norm_coe (Circle.exp (2 * Real.pi * j / b) / Circle.exp (2 * Real.pi * k / b)))
    (by exact_mod_cast congrArg Subtype.val hwb)
    (fun h => hw (Circle.ext h))
  have hk0 : ((Circle.exp (2 * Real.pi * k / b) : Circle) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h : ((Circle.exp (2 * Real.pi * j / b) : Circle) : ℂ) -
        ((Circle.exp (2 * Real.pi * k / b) : Circle) : ℂ) =
      -((Circle.exp (2 * Real.pi * k / b) : Circle) : ℂ) *
        (1 - ((Circle.exp (2 * Real.pi * j / b) /
          Circle.exp (2 * Real.pi * k / b) : Circle) : ℂ)) := by
    rw [Circle.coe_div]
    field_simp
    ring
  rw [h, norm_mul, norm_neg, Circle.norm_coe, one_mul, div_le_iff₀ hbpos]
  linarith

end Circle

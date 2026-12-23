import Canon.Lemmas.TorusLinkHomology.Expansion

/-!
# The sum of Mellit for the torus knots on two strands

For the torus knots `T(2, 2r + 1)`, closures of braids on two strands, the formula of Mellit is
a sum over the `r + 1` Dyck paths in a box of height two.  This file defines that sum in the
variables of Hogancamp and Mellit and expands it, divided by `1 - q`, in the grading variables
`Q`, `A`, `T`.

* `HogancampMellit.dyckTwoSum`: the sum, and `HogancampMellit.dyckTwoSum_eq`: its closed form.
* `HogancampMellit.expansionCoeff_dyckTwoSum`: its coefficients.
-/

noncomputable section

namespace HogancampMellit

/-- The sum over the `(2r + 1, 2)`-Dyck paths in the formula of Mellit, in the variables of
Hogancamp and Mellit: the path with `c` horizontal steps between its two vertical steps
contributes `q ^ (r - c) * t ^ (c - r)`, times `1 + a / t` unless `c = 0`. -/
def dyckTwoSum (r : ℕ) : FractionRing (MvPolynomial (Fin 3) ℚ) :=
  ∑ c ∈ Finset.range (r + 1),
    q ^ (r - c) * t ^ ((c : ℤ) - r) * (if c = 0 then 1 else 1 + a * t ^ (-1 : ℤ))

/-- The sum for `r + 1` is the sum for `r` plus the two monomials `q ^ (r + 1) * t ^ (-(r + 1))`
and `q ^ r * t ^ (-(r + 1)) * a`. -/
theorem dyckTwoSum_succ (r : ℕ) :
    dyckTwoSum (r + 1) = dyckTwoSum r + q ^ (r + 1) * t ^ (-((r : ℤ) + 1)) * a ^ 0 +
      q ^ r * t ^ (-((r : ℤ) + 1)) * a ^ 1 := by
  have ht := t_ne_zero
  have key : ∀ c : ℕ, q ^ (r + 1 - (c + 1)) * t ^ (((c + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) *
      (if c + 1 = 0 then 1 else 1 + a * t ^ (-1 : ℤ)) =
      q ^ (r - c) * t ^ ((c : ℤ) - r) * (if c = 0 then 1 else 1 + a * t ^ (-1 : ℤ)) +
        (if c = 0 then q ^ r * t ^ (-((r : ℤ) + 1)) * a ^ 1 else 0) := by
    intro c
    have e : (((c + 1 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ)) = (c : ℤ) - r := by push_cast; ring
    rw [if_neg (Nat.succ_ne_zero c), Nat.add_sub_add_right, e]
    by_cases hc : c = 0
    · subst hc
      rw [if_pos rfl, if_pos rfl, Nat.sub_zero, Nat.cast_zero, zero_sub, mul_one, pow_one,
        neg_add, zpow_add₀ ht]
      ring
    · rw [if_neg hc, if_neg hc, add_zero]
  rw [dyckTwoSum, Finset.sum_range_succ', Finset.sum_congr rfl (fun c _ => key c),
    Finset.sum_add_distrib, Finset.sum_ite_eq' _ 0, if_pos (Finset.mem_range.mpr (Nat.succ_pos r)),
    dyckTwoSum, if_pos rfl, Nat.sub_zero, Nat.cast_zero, zero_sub, mul_one, pow_zero, mul_one]
  push_cast
  ring

/-- The sum over the `(2r + 1, 2)`-Dyck paths is `1 + (q + a) (t⁻¹ + q t⁻² + ⋯ + qʳ⁻¹ t⁻ʳ)`,
written as the sum of the powers `(q / t) ^ u` for `u ≤ r` and of `a / t` times these powers for
`u < r`. -/
theorem dyckTwoSum_eq (r : ℕ) :
    dyckTwoSum r = ∑ u ∈ Finset.range (r + 1), q ^ u * t ^ (-(u : ℤ)) +
      a * ∑ u ∈ Finset.range r, q ^ u * t ^ (-((u : ℤ) + 1)) := by
  induction r with
  | zero => simp [dyckTwoSum]
  | succ r ih =>
    have h1 : ∑ u ∈ Finset.range (r + 1 + 1), q ^ u * t ^ (-(u : ℤ)) =
        ∑ u ∈ Finset.range (r + 1), q ^ u * t ^ (-(u : ℤ)) +
          q ^ (r + 1) * t ^ (-((r + 1 : ℕ) : ℤ)) := Finset.sum_range_succ _ _
    have h2 : ∑ u ∈ Finset.range (r + 1), q ^ u * t ^ (-((u : ℤ) + 1)) =
        ∑ u ∈ Finset.range r, q ^ u * t ^ (-((u : ℤ) + 1)) + q ^ r * t ^ (-((r : ℤ) + 1)) :=
      Finset.sum_range_succ _ _
    rw [dyckTwoSum_succ, ih, h1, h2]
    push_cast
    ring

/-- The expansion of the Dyck path sum for the torus knot `T(2, 2r + 1)`, divided by `1 - q`:
the coefficient of `Q ^ i * A ^ j * T ^ k` is one when `i` and `k` are even, `-2r ≤ k ≤ 0` and
either `j = 0`, `0 ≤ i + 2k`, or `j = 1`, `k < 0`, `0 ≤ i + 2k + 4`, and zero otherwise. -/
theorem expansionCoeff_dyckTwoSum (r : ℕ) (i j k : ℤ) :
    expansionCoeff ((1 - q)⁻¹ * dyckTwoSum r) i j k =
      if Even i ∧ Even k ∧ -(2 * (r : ℤ)) ≤ k ∧ k ≤ 0 ∧
          ((j = 0 ∧ 0 ≤ i + 2 * k) ∨ (j = 1 ∧ k < 0 ∧ 0 ≤ i + 2 * k + 4)) then 1
      else 0 := by
  induction r with
  | zero =>
    have h : (1 - q)⁻¹ * dyckTwoSum 0 = (1 - q)⁻¹ := by
      rw [dyckTwoSum, Finset.sum_range_one, if_pos rfl]
      simp
    rw [h, expansionCoeff_inv_one_sub_q]
    simp only [Int.even_iff]
    push_cast
    split_ifs <;> first | rfl | omega
  | succ r ih =>
    have h : (1 - q)⁻¹ * dyckTwoSum (r + 1) = (1 - q)⁻¹ * dyckTwoSum r +
        q ^ (r + 1) * t ^ (-((r : ℤ) + 1)) * a ^ 0 * (1 - q)⁻¹ ^ (0 + 1) +
        q ^ r * t ^ (-((r : ℤ) + 1)) * a ^ 1 * (1 - q)⁻¹ ^ (0 + 1) := by
      rw [dyckTwoSum_succ]
      ring
    rw [h, expansionCoeff_add, expansionCoeff_add, ih,
      expansionCoeff_monomial_mul_inv_one_sub_q_pow,
      expansionCoeff_monomial_mul_inv_one_sub_q_pow]
    simp only [Nat.choose_zero_right, Nat.cast_one, Int.even_iff]
    push_cast
    split_ifs <;> first | rfl | omega | norm_num

end HogancampMellit

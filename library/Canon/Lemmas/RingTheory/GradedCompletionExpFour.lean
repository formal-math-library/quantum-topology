import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The term of degree four of an exponential

For an element `x` of a graded completion without terms of degree `0` and `1`, the term of degree
`4` of `exp x` is the term of degree `4` of `x` plus half the square of its term of degree `2`:
the cubes and fourth powers of `x` begin in degrees `6` and `8`.
-/

namespace GradedCompletion

open PowerSeries

variable {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The term of degree `4` of `exp x`, for `x` without terms of degree `0` and `1`, is the term
of degree `4` of `x` plus half the square of the term of degree `2` of `x`. -/
theorem component_four_exp_of_eq_zero {x : GradedCompletion 𝒜} (h0 : component 𝒜 0 x = 0)
    (h1 : component 𝒜 1 x = 0) :
    component 𝒜 4 (exp x) =
      component 𝒜 4 x + algebraMap ℚ R 2⁻¹ • (component 𝒜 2 x * component 𝒜 2 x) := by
  have hx : x ∈ degreeGE 𝒜 2 := mem_degreeGE.mpr fun d hd => by
    interval_cases d
    · exact h0
    · exact h1
  have h2 : x ^ 2 ∈ degreeGE 𝒜 (2 + 2) := by
    rw [pow_two]
    exact mul_mem_degreeGE hx hx
  have h3 : x ^ 3 ∈ degreeGE 𝒜 (2 + 2 + 2) := by
    rw [pow_succ]
    exact mul_mem_degreeGE h2 hx
  have h4 : x ^ 4 ∈ degreeGE 𝒜 (2 + 2 + 2 + 2) := by
    rw [pow_succ]
    exact mul_mem_degreeGE h3 hx
  have hsq : component 𝒜 4 (x ^ 2) = component 𝒜 2 x * component 𝒜 2 x := by
    rw [pow_two, component_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => component 𝒜 i x * component 𝒜 j x) 4, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      h0, h1, zero_mul, zero_mul, zero_add, zero_add]
    rw [mul_zero, mul_zero, add_zero, add_zero]
  rw [component_exp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, mem_degreeGE.mp h3 4 (by norm_num),
    mem_degreeGE.mp h4 4 (by norm_num), hsq, pow_zero, pow_one, component_one,
    if_neg (by norm_num), smul_zero, smul_zero, smul_zero, zero_add, add_zero, add_zero]
  norm_num

end GradedCompletion

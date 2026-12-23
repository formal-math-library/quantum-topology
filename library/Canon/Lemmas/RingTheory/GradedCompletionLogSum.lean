/-
The logarithm of a graded completion is the sum of its series.
-/
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The logarithm of a graded completion is the sum of its series

For an element `g` of a graded completion whose term of degree `0` is `1`, the partial sums of the
series `∑ (-1) ^ k (g - 1) ^ (k + 1) / (k + 1)` agree with `GradedCompletion.log g` in more and more
degrees: `GradedCompletion.log_sub_sum_mem_degreeGE`.
-/

namespace GradedCompletion

open PowerSeries

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- **The series of the logarithm.** When the term of degree `0` of `g` is `1`, the difference of
`log g` and the sum of the first `d` terms `(-1) ^ k (g - 1) ^ (k + 1) / (k + 1)` has no term of
degree `≤ d`. -/
theorem log_sub_sum_mem_degreeGE {g : GradedCompletion 𝒜} (hg : component 𝒜 0 g = 1) (d : ℕ) :
    log g - ∑ k ∈ Finset.range d, algebraMap ℚ R ((-1) ^ k / (k + 1)) • (g - 1) ^ (k + 1) ∈
      degreeGE 𝒜 (d + 1) := by
  have hg' : component 𝒜 0 (g - 1) = 0 := by
    rw [map_sub, hg, sub_eq_zero]
    exact (coeff_zero_one (R := A)).symm
  refine mem_degreeGE.2 fun e he => ?_
  rw [map_sub, component_log, map_sum, sub_eq_zero]
  simp only [map_smul]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk => ?_
  rw [Finset.mem_range, not_lt] at hk
  have h : component 𝒜 e ((g - 1) ^ (k + 1)) = 0 := by
    refine Eq.trans ?_ (coeff_pow_eq_zero_of_lt (constantCoeff_coe_of_component_zero hg')
      (Nat.lt_succ_of_le hk))
    rw [← SubmonoidClass.coe_pow]
    rfl
  rw [h, smul_zero]

end GradedCompletion

import Canon.Other.Proofs.FiniteType.GradedCompletion

/-!
# The lowest components of products and exponentials in a degree completion
-/

namespace Canon.GradedCompletion

section Mul

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {x y : gradedCompletion 𝒜}

theorem component_zero_mul_eq_one (hx : component 0 x = 1) (hy : component 0 y = 1) :
    component 0 (x * y) = 1 := by
  simp [component_mul, hx, hy]

theorem component_one_mul_eq_add (hx : component 0 x = 1) (hy : component 0 y = 1) :
    component 1 (x * y) = component 1 x + component 1 y := by
  simp [component_mul, Finset.Nat.sum_antidiagonal_succ, hx, hy, add_comm]

theorem component_two_mul_eq_add (hx : component 0 x = 1) (hy : component 0 y = 1) :
    component 2 (x * y) = component 2 x + component 1 x * component 1 y + component 2 y := by
  simp [component_mul, Finset.Nat.sum_antidiagonal_succ, hx, hy]
  abel

end Mul

section Exp

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {x : gradedCompletion 𝒜} (hx : component 0 x = 0)

variable (x) in
theorem component_zero_exp : component 0 (exp x hx) = 1 := by
  simp [exp, component_evalSeries, component_one]

theorem component_one_exp : component 1 (exp x hx) = component 1 x := by
  simp [exp, component_evalSeries, Finset.sum_range_succ, component_one]

theorem component_two_exp : component 2 (exp x hx) =
    component 2 x + algebraMap ℚ R (1 / 2) • (component 1 x * component 1 x) := by
  simp [exp, component_evalSeries, Finset.sum_range_succ, component_one, pow_two, component_mul,
    Finset.Nat.sum_antidiagonal_succ, hx]

end Exp

end Canon.GradedCompletion

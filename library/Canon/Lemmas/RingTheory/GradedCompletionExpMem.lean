import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The exponential stays in a multiplicative family of subspaces

If every term of an element `x` of a graded completion lies in the piece of the same degree of
a second family of submodules that is closed under products and contains the unit in degree
zero, then so does every term of `exp x`: the terms of the exponential are finite sums of
rational multiples of terms of powers of `x`.
-/

namespace GradedCompletion

open PowerSeries

variable {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]
  {𝒜 𝒮 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜] [SetLike.GradedMonoid 𝒮]

/-- If all terms of `x` lie in the pieces of a second multiplicative family, so do all terms of
`exp x`. -/
theorem component_exp_mem (x : GradedCompletion 𝒜) (hx : ∀ d, component 𝒜 d x ∈ 𝒮 d) (d : ℕ) :
    component 𝒜 d (exp x) ∈ 𝒮 d :=
  (exp (⟨(x : PowerSeries A), hx⟩ : GradedCompletion 𝒮)).2 d

end GradedCompletion

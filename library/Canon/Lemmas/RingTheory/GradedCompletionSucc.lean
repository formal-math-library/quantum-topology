/-
The next step of the degree filtration of a graded completion.
-/
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# The next step of the degree filtration of a graded completion
-/

namespace GradedCompletion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- A series without terms of degree less than `n` and with zero term of degree `n` has no terms
of degree at most `n`. -/
theorem mem_degreeGE_succ {n : ℕ} {x : GradedCompletion 𝒜} (hx : x ∈ degreeGE 𝒜 n)
    (h : component 𝒜 n x = 0) : x ∈ degreeGE 𝒜 (n + 1) :=
  mem_degreeGE.mpr fun d hd => (Nat.lt_succ_iff_lt_or_eq.mp hd).elim
    (mem_degreeGE.mp hx d) (fun e => e ▸ h)

end GradedCompletion

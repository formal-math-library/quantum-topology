/-
Rational vectors: common denominators, vectors orthogonal to the orthogonal of a subspace.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-!
# Rational vectors

Two rational vectors have a common denominator, and a subspace contains every vector orthogonal to
all vectors orthogonal to it.
-/

open Matrix

namespace MixedLemmas.HalfSolvable

variable {r : ℕ}

/-- Two rational vectors have a common denominator. -/
theorem exists_int_multiples (x x' : Fin r → ℚ) :
    ∃ (N : ℤ) (z z' : Fin r → ℤ), N ≠ 0 ∧ (fun i => (z i : ℚ)) = (N : ℚ) • x ∧
      (fun i => (z' i : ℚ)) = (N : ℚ) • x' := by
  obtain ⟨⟨N, hN⟩, h⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ)
    Finset.univ (Sum.elim x x')
  choose z hz using fun i => h i (Finset.mem_univ i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at hz
  exact ⟨N, fun i => z (Sum.inl i), fun i => z (Sum.inr i), nonZeroDivisors.ne_zero hN,
    funext fun i => hz (Sum.inl i), funext fun i => hz (Sum.inr i)⟩

/-- A vector orthogonal to all vectors orthogonal to a subspace lies in the subspace. -/
theorem mem_of_forall_dotProduct_eq_zero {R : Submodule ℚ (Fin r → ℚ)} {v : Fin r → ℚ}
    (h : ∀ x, (∀ w ∈ R, x ⬝ᵥ w = 0) → v ⬝ᵥ x = 0) : v ∈ R := by
  by_contra hv
  obtain ⟨l, hl, hlR⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  obtain ⟨x, rfl⟩ := (dotProductEquiv ℚ (Fin r)).surjective l
  refine hl ?_
  rw [dotProductEquiv_apply_apply, dotProduct_comm]
  exact h x fun w hw => (Submodule.mem_bot ℚ).1 (hlR ▸ Submodule.mem_map_of_mem hw)

end MixedLemmas.HalfSolvable

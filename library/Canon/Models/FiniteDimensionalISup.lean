import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace FiniteSpan

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For a finite index type, the span `⨆ a, s a` of a family of subspaces is finite-dimensional
if and only if every `s a` is.
No printed source; plumbing over Mathlib's `Submodule.finiteDimensional_iSup`.
Catalogue: none; auxiliary to ht-def-configuration-space-a-u-of-orthogonal-subspaces-labelled-by. -/
theorem finiteDimensional_iSup_iff {A : Type*} [Finite A] (s : A → Submodule K V) :
    FiniteDimensional K ↥(⨆ a, s a) ↔ ∀ a, FiniteDimensional K (s a) := by
  refine ⟨fun h a => Submodule.finiteDimensional_of_le (le_iSup s a), fun h => ?_⟩
  exact Submodule.finiteDimensional_iSup s

end FiniteSpan

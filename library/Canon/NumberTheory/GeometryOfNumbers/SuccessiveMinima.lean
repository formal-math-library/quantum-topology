import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

open scoped ENNReal

namespace ZLattice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `i`-th successive minimum `λ_i(L)` of a lattice `L` in a real normed space `E`. It is the
infimum, in `ℝ≥0∞`, of the radii `r > 0` such that `L` contains `i` real-linearly independent
vectors of norm at most `r`. `λ_1(L)` is the length of a shortest nonzero vector. The value is
`⊤` when `L` has no `i` linearly independent vectors, and `λ_0 = 0`. The distance function is the
norm of `E` (the Euclidean norm for `E = EuclideanSpace ℝ (Fin n)`). This specialises the
source's general distance functions to norms, i.e. to symmetric convex bodies. `L` need not be
discrete or of full rank.
See more: J. W. S.
Catalogue: nt-def-successive-minimum. -/
noncomputable def successiveMinimum (L : Submodule ℤ E) (i : ℕ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | 0 < r ∧ ∃ v : Fin i → L,
    LinearIndependent ℝ (fun k ↦ (v k : E)) ∧ ∀ k, ‖(v k : E)‖ₑ ≤ r}

end ZLattice

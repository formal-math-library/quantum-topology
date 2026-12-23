import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Super vector spaces

A decomposition of a vector space into an even and an odd part.
-/

namespace Canon.FiniteType

/-- A super vector space structure on `V`: a decomposition into an even part `part 0` and an odd
part `part 1`.

-/
structure SuperGrading (K : Type*) (V : Type*) [Field K] [AddCommGroup V] [Module K V] where
  /-- The homogeneous elements of a given parity, with zero. -/
  part : ZMod 2 → Submodule K V
  isCompl : IsCompl (part 0) (part 1)

end Canon.FiniteType

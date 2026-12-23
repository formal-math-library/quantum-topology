import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.ZMod.Defs

/-!
# Super vector spaces, as vector spaces with an even and an odd part

A vector space with a decomposition into two subspaces indexed by `ℤ/2`.
`Decomposition/Sanity.lean` treats homogeneous vectors, degrees and the superdimension, and
compares the notion with Mathlib's internal direct sums.
-/

/-- A super vector space structure on the vector space `V` over the field `k`: two subspaces
`part 0` (the even part) and `part 1` (the odd part), indexed by `ℤ/2`, with `V` their direct
sum: they meet in `0` and together span `V`.

See more: cdm-vassiliev-book p.470 -/
structure SuperVectorSpace (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V] where
  /-- The even part `part 0` and the odd part `part 1`. -/
  part : ZMod 2 → Submodule k V
  /-- The space is the direct sum of its even and its odd part. -/
  isCompl : IsCompl (part 0) (part 1)

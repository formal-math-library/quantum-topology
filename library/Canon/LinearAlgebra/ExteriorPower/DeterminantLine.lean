import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The determinant line of a finite-dimensional vector space

For a vector space `V` of finite dimension `n` over a field `K`, the determinant line `det V` is
the top exterior power `⋀^n V`. It is a one-dimensional space on which every endomorphism `f` of
`V` acts as multiplication by `det f`; for the zero space the degree is `0` and the line is `K`.
-/

namespace Module

/-- The determinant line `det V` of a finite-dimensional vector space `V` over a field `K`: the
exterior power of `V` in degree `finrank K V`, the dimension of `V`, as a subspace of the
exterior algebra of `V`.

See more: bohn-intro-sw-3-manifolds p.130
See more: bohn-intro-sw-3-manifolds p.134
Convention: the weight that the source attaches to `det V`, the natural number `dim V`, is the degree `Module.finrank K V` of this exterior power; it is determined by `V` and is no further datum. -/
noncomputable def determinantLine (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] : Submodule K (ExteriorAlgebra K V) :=
  ⋀[K]^(finrank K V) V

end Module

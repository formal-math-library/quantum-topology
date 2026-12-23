import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# The determinant line of a module

`Module.detLine R M` is the top exterior power `⋀^{rk M} M`, as a type with its own additive
group and module structure, so that tensor products and duals of determinant lines can be formed
from it. For a finite-dimensional vector space it is the line `Module.determinantLine`, which is
given there as a submodule of the exterior algebra.
-/

namespace Module

variable {R : Type*} [CommRing R]

/-- The determinant line `det M` of a finite free module `M` over a commutative ring `R`: its
exterior power in the degree `finrank R M`, the rank of `M`. For a vector space of dimension `n`
it is the top exterior power, and for the zero space it is the ground field.

See more: bohn-intro-sw-3-manifolds p.130
See more: bohn-intro-sw-3-manifolds p.130
See more: bohn-intro-sw-3-manifolds p.134
Convention: the domain is a finite free module over a nontrivial commutative ring, in particular a finite-dimensional space over a field as in the source; elsewhere the value is the exterior power in degree `finrank R M`, which is a default (degree `0`, so `R`, where the rank is infinite). -/
noncomputable def detLine (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Type _ :=
  ⋀[R]^(finrank R M) M

noncomputable instance (M : Type*) [AddCommGroup M] [Module R M] : AddCommGroup (detLine R M) :=
  inferInstanceAs (AddCommGroup ↥(⋀[R]^_ M))

noncomputable instance (M : Type*) [AddCommGroup M] [Module R M] : Module R (detLine R M) :=
  inferInstanceAs (Module R ↥(⋀[R]^_ M))

end Module

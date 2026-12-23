import Mathlib.Algebra.Algebra.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Nondegenerate symmetric bilinear pairings of a ring over a central subring

Let `R` be a ring and `C` a commutative ring of central scalars of `R`. A `C`-bilinear pairing on
`R` is a `C`-linear map `T : R ⊗ R → C`, the tensor product being taken over `C`.

## Main definitions

* `TensorProduct.IsNondegenerateSymmetricPairing T`: the pairing `T` is symmetric and
  nondegenerate.
-/

open scoped TensorProduct

namespace TensorProduct

/-- A `C`-bilinear pairing `T : R ⊗ R → C` on a ring `R`, the tensor product being taken over the
commutative ring `C` of central scalars, is a nondegenerate symmetric bilinear pairing when it is

* symmetric: `T (r ⊗ s) = T (s ⊗ r)` for all `r`, `s` in `R`;
* nondegenerate: for every `r ≠ 0` in `R` there is some `s` in `R` with `T (r ⊗ s) ≠ 0`.

The central extension `C ⊂ R` of the source is given as an algebra structure of `R` over `C`:
the scalars act through a ring homomorphism from `C` to the centre of `R`, which for a subring
is the inclusion; the homomorphism is not required to be injective.

See more: frohman-kb-structure p.9 -/
def IsNondegenerateSymmetricPairing {C R : Type*} [CommRing C] [Ring R] [Algebra C R]
    (T : R ⊗[C] R →ₗ[C] C) : Prop :=
  (∀ r s : R, T (r ⊗ₜ[C] s) = T (s ⊗ₜ[C] r)) ∧ ∀ r : R, r ≠ 0 → ∃ s : R, T (r ⊗ₜ[C] s) ≠ 0

end TensorProduct

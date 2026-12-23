/-
The symmetric algebra of a module, as a quotient of its tensor algebra.
-/
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The symmetric algebra `S(g)`

The symmetric algebra `S(g)` of a module `g` over a commutative ring `k` is the quotient of the
tensor algebra `T(g)` by the smallest two-sided ideal containing the commutators
`x ⊗ y - y ⊗ x` of elements of `g`. This is Mathlib's `SymmetricAlgebra k g`, with
`SymmetricAlgebra.algHom k g` for the projection `T(g) → S(g)` and `SymmetricAlgebra.ι k g` for
the map `g → S(g)`.

## Main definitions

* `TensorAlgebra.SymmetricAlgebra k g`: the algebra `S(g)`.
-/

namespace TensorAlgebra

/-- The **symmetric algebra** `S(g)` of a module `g` over a commutative ring `k`: the quotient
`T(g)/I` of the tensor algebra `T(g)` of `g`, whose product is the tensor product, by the
smallest two-sided ideal `I` that contains the commutators `x ⊗ y - y ⊗ x` of all elements
`x`, `y` of `g`, where `g` lies in `T(g)` as its summand of degree one. It is a commutative
algebra over `k`. This is Mathlib's `SymmetricAlgebra k g`.

See more: cdm-vassiliev-book p.467
See more: cdm-vassiliev-book p.467 -/
abbrev SymmetricAlgebra (k : Type*) [CommRing k] (g : Type*) [AddCommGroup g] [Module k g] :
    Type _ :=
  _root_.SymmetricAlgebra k g

end TensorAlgebra

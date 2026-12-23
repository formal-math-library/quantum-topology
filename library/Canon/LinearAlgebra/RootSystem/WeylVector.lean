/-
The Weyl vector of a root pairing with a base.
-/
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The Weyl vector

For a root pairing `P` with finitely many roots over a field of characteristic zero, and a base
`b` of `P`, the Weyl vector is half the sum of the roots that are positive for `b`.  For the root
system of a semisimple Lie algebra with respect to a Cartan subalgebra `𝔥` it is an element of
`𝔥^*`, and it is the sum of the fundamental weights.

## Main definitions

* `RootPairing.weylVector`: the Weyl vector `ρ = ½ ∑_{α ∈ Φ₊} α`.
-/

noncomputable section

namespace RootPairing

variable {ι R M N : Type*} [Fintype ι] [Field R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

open Classical in
/-- The Weyl vector `ρ` of a root pairing `P` with respect to a base `b`: half the sum of the
positive roots, `ρ = ½ ∑_{α ∈ Φ₊} α`, an element of the weight space `M`.  A root is positive
for `b` when its height is positive, that is, when its coefficients in the simple roots of `b`
are non-negative.  When `P` is the root system of a semisimple Lie algebra `𝔤` with respect to a
Cartan subalgebra `𝔥`, so that `M = 𝔥^*` and `b` is a choice of simple roots, this is the Weyl
vector of `𝔤`.

See more: habiro-le-unified-simple-lie p.36
See more: le-murakami-universal-vk p.22 -/
def weylVector (P : RootPairing ι R M N) (b : P.Base) : M :=
  (2 : R)⁻¹ • ∑ i with b.IsPos i, P.root i

end RootPairing

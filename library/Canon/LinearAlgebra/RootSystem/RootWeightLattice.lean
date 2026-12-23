import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# The root lattice and the weight lattice

For a root system with a base of simple roots, the lattice of integer combinations of the simple
roots and the lattice of integer combinations of the fundamental weights.
-/

namespace RootPairing.Base

open Module Submodule Set

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {P : RootPairing ι R M N}

/-- The root lattice `Y` and the weight lattice `X` of a root system with a base of simple roots
`α₁, …, α_ℓ`, as the pair `(Y, X)` of subgroups of the space of roots: `Y = ℤ α₁ + ⋯ + ℤ α_ℓ` is
the set of integer combinations of the simple roots, and `X = ℤ λ₁ + ⋯ + ℤ λ_ℓ` that of the
fundamental weights, where `λᵢ` pairs to `1` with the `i`-th simple coroot and to `0` with the
others: it corresponds, under the perfect pairing, to the `i`-th coordinate function in the basis
of simple coroots.

See more: garoufalidis-le-q-holonomic p.24
See more: lyubashenko-invariants-mcg p.3
Convention: stated for a base of a root system over any commutative ring; the source's case is the root system of a simple complex Lie algebra in the dual of a Cartan subalgebra, where both lattices lie in the real span of the roots. -/
noncomputable def rootWeightLattice (b : P.Base) [P.IsRootSystem] :
    Submodule ℤ M × Submodule ℤ M :=
  (span ℤ (P.root '' b.support),
    span ℤ (range fun i : b.support => P.toLinearMap.toPerfPair.symm (b.toCoweightBasis.coord i)))

end RootPairing.Base

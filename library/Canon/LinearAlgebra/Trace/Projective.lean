/-
The trace of an endomorphism of a finitely generated projective module.
-/
import Mathlib.LinearAlgebra.Trace

/-!
# The trace on a finitely generated projective module

For a finitely generated projective module `P` over a commutative ring `K`, the map
`Hom_K(P, K) ⊗_K P → End_K(P)` that sends `φ ⊗ p` to the endomorphism `x ↦ φ x • p` is an
isomorphism, and the trace of an endomorphism is read off on the left-hand side by evaluating
`φ` on `p`.

## Main definitions

* `Module.Projective.trace K P`: the trace, a `K`-linear map from the endomorphisms of `P` to `K`.

The tests compare it with Mathlib's `LinearMap.trace`, which is the same map when `P` is free and
is zero when `P` has no finite basis, and with the trace of matrices.
-/

/-- The *trace* on the endomorphisms of a finitely generated projective module `P` over a
commutative ring `K`, a `K`-linear map from `End_K(P)` to `K`.  The canonical map
`Hom_K(P, K) ⊗_K P → End_K(P)`, which sends `φ ⊗ p` to the endomorphism `x ↦ φ x • p`, is an
isomorphism because `P` is finitely generated and projective; the trace is the inverse of this
isomorphism followed by the evaluation `Hom_K(P, K) ⊗_K P → K`, `φ ⊗ p ↦ φ p`.

See more: standard textbooks -/
noncomputable def Module.Projective.trace (K P : Type*) [CommRing K] [AddCommGroup P] [Module K P]
    [Module.Finite K P] [Module.Projective K P] : (P →ₗ[K] P) →ₗ[K] K :=
  contractLeft K P ∘ₗ (dualTensorHomEquiv K P P).symm.toLinearMap

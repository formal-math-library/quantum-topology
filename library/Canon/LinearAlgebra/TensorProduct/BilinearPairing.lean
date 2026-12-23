import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Bilinear pairings

A bilinear pairing of two modules `V` and `W` over `k` is a linear map `V ⊗ W → k`.

## Main definitions

* `TensorProduct.BilinearPairing k V W`: the type of bilinear pairings of `V` and `W`.
-/

open scoped TensorProduct

namespace TensorProduct

/-- A bilinear pairing (a pairing) of the `k`-modules `V` and `W`: a `k`-linear map
`β : V ⊗ W → k`, the tensor product being taken over `k`. By the universal property of the tensor
product it is the same thing as a `k`-bilinear map `V × W → k`, whose value at `(v, w)` is
`β (v ⊗ w)`, also written `⟨v | w⟩`.

The source takes vector spaces over a field; modules over any commutative semiring are allowed
here, and the definition is the same.

See more: kock-frobenius-algebras-2d-tqft-notes p.20 -/
abbrev BilinearPairing (k : Type*) [CommSemiring k] (V W : Type*) [AddCommMonoid V]
    [AddCommMonoid W] [Module k V] [Module k W] : Type _ :=
  V ⊗[k] W →ₗ[k] k

end TensorProduct

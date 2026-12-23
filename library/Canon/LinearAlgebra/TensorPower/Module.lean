/-
The `n`-fold tensor power of a module, as a module.
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic

/-!
# Tensor powers of a module

For a module `A` over a commutative ring `k` and a natural number `n`, the `n`-fold tensor power
`A ⊗ ⋯ ⊗ A` over `k`, written `A^n` in the theory of two-dimensional field theories, is Mathlib's
`⨂[k]^n A`: the tensor product over `k` of the family of `n` copies of `A` indexed by `Fin n`.

## Main definitions

* `ModuleCat.tensorPow k A n`: the tensor power `A^n`, as an object of `ModuleCat k`.

A vector space over a field is the case where `k` is a field. The zeroth power is `k` itself and
the first power is `A`, up to the canonical isomorphisms.
-/

universe u v

open scoped TensorProduct

/-- The `n`-fold tensor power `A^n = A ⊗ ⋯ ⊗ A` over `k`, with exactly `n` factors `A`, of a
module `A` over a commutative ring `k`, as a `k`-module: Mathlib's unbiased tensor power
`⨂[k]^n A` of the `n` copies of `A` indexed by `Fin n`.

See more: kock-frobenius-algebras-2d-tqft-notes p.34
See more: kock-frobenius-algebras-2d-tqft-notes p.20 -/
def ModuleCat.tensorPow (k : Type u) [CommRing k] (A : Type v) [AddCommGroup A] [Module k A]
    (n : ℕ) : ModuleCat.{max v u} k :=
  ModuleCat.of k (⨂[k]^n A)

/-
Stellar structures on algebras.
-/
import Canon.Morita.ConjugateMap

/-!
# Stellar algebras

`Morita.Stellar A`: a stellar structure on an algebra `A` over a commutative ring `k`, a Morita
context between `A` and its opposite algebra with an isomorphism to its conjugate that squares
to the identity.
-/

universe u

open CategoryTheory

namespace Morita

variable {k : Type u} [CommRing k]

/-- A *stellar structure* on a `k`-algebra `A`: a Morita context `s` between `A` and its
opposite algebra `Aᵒᵖ`, with an isomorphism `σ : s ≅ s̄` of Morita contexts from `s` to its
conjugate, such that the composite of `σ` and its conjugate `σ̄ : s̄ ⟶ s̄̄` is the canonical
isomorphism `s ≅ s̄̄`. A stellar algebra is an algebra with a stellar structure.

Convention: the conjugate `s̄` has the conjugate bimodules (both actions reversed), counit `n ⊗ m ↦ η⁻¹ (m ⊗ n)` and unit inverse to `m ⊗ n ↦ ε (n ⊗ m)`, with `Aᵒᵖ` read as `A`.

See more: schommer-pries-thesis-2d-extended-tqft p.272
See more: schommer-pries-thesis-2d-extended-tqft p.271
See more: schommer-pries-thesis-2d-extended-tqft p.272 -/
structure Stellar (A : Alg2.{u} k) where
  /-- The Morita context between `A` and `Aᵒᵖ`. -/
  s : Context A A.op
  /-- The isomorphism of Morita contexts from `s` to its conjugate. -/
  σ : s ≅ s.conj
  /-- `σ̄ ∘ σ` is the canonical isomorphism `s ≅ s̄̄`. -/
  conj_comp : σ.hom ≫ Context.conjMap σ.hom = (Context.conjConj s).hom

end Morita

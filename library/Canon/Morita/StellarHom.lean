/-
1-morphisms and 2-morphisms of stellar algebras.
-/
import Canon.Morita.Transfer

/-!
# 1-morphisms and 2-morphisms of stellar algebras

Let `A`, `B` be algebras over a commutative ring `k` with stellar structures `S = (s_A, σ_A)` and
`T = (s_B, σ_B)`.

## Main definitions

* `Morita.Stellar.Hom S T`: the 1-morphisms of stellar algebras from `(A, S)` to `(B, T)`, a
  Morita context `f` between `A` and `B` with an isomorphism `φ` from the transferred context
  `f_*s_A` to `s_B` which respects the structure isomorphisms.
* `Morita.Stellar.Hom₂ F G`: the 2-morphisms between two such 1-morphisms `F = (f, φ)` and
  `G = (f', φ')`, the isomorphisms `α : f ≅ f'` of Morita contexts with `φ' ∘ α_* = φ`.
-/

universe u

open CategoryTheory

namespace Morita

namespace Stellar

variable {k : Type u} [CommRing k] {A B : Alg2.{u} k}

/-- A *1-morphism of stellar algebras* from `(A, s_A, σ_A)` to `(B, s_B, σ_B)`: a Morita context
`f` between `A` and `B` with an isomorphism `φ : f_*s_A ≅ s_B` of Morita contexts between `B`
and `Bᵒᵖ`, from the transfer of `s_A` along `f` to `s_B`, which respects the structure
isomorphisms: `σ_B ∘ φ = φ̄ ∘ f_*σ_A` as morphisms from `f_*s_A` to the conjugate of `s_B`, where
`φ̄` is the conjugate of `φ` and `f_*σ_A` is the transferred structure isomorphism.

See more: schommer-pries-thesis-2d-extended-tqft p.272
See more: schommer-pries-thesis-2d-extended-tqft p.272 -/
structure Hom (S : Stellar A) (T : Stellar B) where
  /-- The Morita context between `A` and `B`. -/
  f : Context A B
  /-- The isomorphism of Morita contexts from the transfer of `s_A` along `f` to `s_B`. -/
  φ : (S.transfer f).s ≅ T.s
  /-- `σ_B ∘ φ = φ̄ ∘ f_*σ_A`. -/
  φ_comp_σ : φ.hom ≫ T.σ.hom = (S.transfer f).σ.hom ≫ Context.conjMap φ.hom

/-- A *2-morphism of stellar algebras* between two 1-morphisms `(f, φ)` and `(f', φ')` from
`(A, s_A, σ_A)` to `(B, s_B, σ_B)`: an isomorphism `α : f ≅ f'` of Morita contexts between `A`
and `B` with `φ' ∘ α_* = φ` as morphisms from `f_*s_A` to `s_B`, where
`α_* : f_*s_A ⟶ f'_*s_A` is the morphism of transferred contexts that `α` induces.

See more: schommer-pries-thesis-2d-extended-tqft p.272
See more: schommer-pries-thesis-2d-extended-tqft p.272 -/
structure Hom₂ {S : Stellar A} {T : Stellar B} (F G : Hom S T) where
  /-- The isomorphism of Morita contexts between `A` and `B`. -/
  α : F.f ≅ G.f
  /-- `φ' ∘ α_* = φ`. -/
  map_comp_φ : Context.transferMapLeft α.hom S.s ≫ G.φ.hom = F.φ.hom

namespace Hom₂

variable {S : Stellar A} {T : Stellar B}

/-- Two 2-morphisms of stellar algebras with the same isomorphism of Morita contexts are
equal. -/
theorem ext {F G : Hom S T} {a b : Hom₂ F G} (h : a.α = b.α) : a = b := by
  cases a
  cases b
  cases h
  rfl

end Hom₂

end Stellar

end Morita

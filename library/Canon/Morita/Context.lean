/-
Morita contexts between algebras, and their morphisms.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
import Canon.Lemmas.Morita.Alg2

/-!
# Morita contexts

Let `k` be a commutative ring and `A`, `B` two `k`-algebras.

## Main definitions

* `Morita.Context A B`: a Morita context between `A` and `B`, a quadruple `(M, N, ε, η)` of a
  `(B, A)`-bimodule `M`, an `(A, B)`-bimodule `N` and isomorphisms of bimodules
  `ε : N ⊗_B M ≅ A` and `η : B ≅ M ⊗_A N`, subject to the two triangle conditions.
* `Morita.Context.Hom c c'`: a morphism of Morita contexts, a pair of maps of bimodules
  `f : M ⟶ M'` and `g : N ⟶ N'` compatible with `η`, `η'` and with `ε`, `ε'`.
* `Morita.Context.refl A`: the identity Morita context of `A`.
-/

universe u

open CategoryTheory Bicategory

namespace Morita

variable {k : Type u} [CommRing k]

/-- A *Morita context* between two algebras `A` and `B` over a commutative ring: a quadruple
`(M, N, ε, η)` of a `(B, A)`-bimodule `M`, an `(A, B)`-bimodule `N`, an isomorphism
`ε : N ⊗_B M ≅ A` of `(A, A)`-bimodules and an isomorphism `η : B ≅ M ⊗_A N` of
`(B, B)`-bimodules such that

1. `B ⊗_B M → (M ⊗_A N) ⊗_B M ≅ M ⊗_A (N ⊗_B M) → M ⊗_A A ≅ M`, first `η ⊗ M` and then
   `M ⊗ ε`, is the unit isomorphism `B ⊗_B M ≅ M`;
2. `N ⊗_B B → N ⊗_B (M ⊗_A N) ≅ (N ⊗_B M) ⊗_A N → A ⊗_A N ≅ N`, first `N ⊗ η` and then
   `ε ⊗ N`, is the unit isomorphism `N ⊗_B B ≅ N`.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.2
See more: schommer-pries-thesis-2d-extended-tqft p.264
See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.2
See more: schommer-pries-thesis-2d-extended-tqft p.264 -/
structure Context (A B : Alg2.{u} k) where
  /-- The `(B, A)`-bimodule `M`. -/
  M : B ⟶ A
  /-- The `(A, B)`-bimodule `N`. -/
  N : A ⟶ B
  /-- The isomorphism `ε : N ⊗_B M ≅ A` of `(A, A)`-bimodules. -/
  counit : N ≫ M ≅ 𝟙 A
  /-- The isomorphism `η : B ≅ M ⊗_A N` of `(B, B)`-bimodules. -/
  unit : 𝟙 B ≅ M ≫ N
  /-- The first triangle condition. -/
  left_triangle :
    unit.hom ▷ M ≫ (α_ M N M).hom ≫ M ◁ counit.hom ≫ (ρ_ M).hom = (λ_ M).hom
  /-- The second triangle condition. -/
  right_triangle :
    N ◁ unit.hom ≫ (α_ N M N).inv ≫ counit.hom ▷ N ≫ (λ_ N).hom = (ρ_ N).hom

namespace Context

variable {A B : Alg2.{u} k}

/-- The identity Morita context of an algebra `A`: both bimodules are `A` itself, and `ε` and
`η` are the unit isomorphism `A ⊗_A A ≅ A` and its inverse. -/
def refl (A : Alg2.{u} k) : Context A A where
  M := 𝟙 A
  N := 𝟙 A
  counit := λ_ (𝟙 A)
  unit := (λ_ (𝟙 A)).symm
  left_triangle := by
    ext a b
    simp
  right_triangle := by
    ext a b
    simp

/-- A *morphism of Morita contexts* from `(M, N, ε, η)` to `(M', N', ε', η')`, both between `A`
and `B`: a map `f : M ⟶ M'` of `(B, A)`-bimodules and a map `g : N ⟶ N'` of
`(A, B)`-bimodules such that `(f ⊗_A g) ∘ η = η'` and `ε' ∘ (g ⊗_B f) = ε`.

See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.3
See more: hesse-schweigert-valentino-frobenius-homotopy-fixed-points p.3 -/
structure Hom (c c' : Context A B) where
  /-- The map `f : M ⟶ M'` of `(B, A)`-bimodules. -/
  f : c.M ⟶ c'.M
  /-- The map `g : N ⟶ N'` of `(A, B)`-bimodules. -/
  g : c.N ⟶ c'.N
  /-- Compatibility with the units: `(f ⊗_A g) ∘ η = η'`. -/
  unit_comp : c.unit.hom ≫ f ▷ c.N ≫ c'.M ◁ g = c'.unit.hom
  /-- Compatibility with the counits: `ε' ∘ (g ⊗_B f) = ε`. -/
  comp_counit : g ▷ c.M ≫ c'.N ◁ f ≫ c'.counit.hom = c.counit.hom

/-- Two morphisms of Morita contexts with the same two maps of bimodules are equal. -/
@[ext]
theorem Hom.ext {c c' : Context A B} {p q : Hom c c'} (hf : p.f = q.f) (hg : p.g = q.g) :
    p = q := by
  cases p
  cases q
  cases hf
  cases hg
  rfl

end Context

end Morita

import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Weak inverses in a bicategory

A weak inverse of a 1-morphism consists of a 1-morphism in the other direction and invertible
2-cells between the two composites and the identities. Unlike in `Bicategory.Equivalence`, the
zigzag identities are not asked for.
-/

namespace Canon

open CategoryTheory Bicategory

universe w v u

/-- A 1-morphism `inv` with invertible 2-cells `𝟙 a ≅ hom ≫ inv` and `inv ≫ hom ≅ 𝟙 b`, showing
that `hom` is an equivalence with `inv` as inverse. No compatibility between the two 2-cells is
asked for. This is chosen data for `Canon.IsInternalEquivalence`, used to transport 2-cells to
inverse 1-morphisms. -/
structure WeakInverse {B : Type u} [Bicategory.{w, v} B] {a b : B} (hom : a ⟶ b)
    (inv : b ⟶ a) where
  /-- The first composite is an identity. -/
  unit : 𝟙 a ≅ hom ≫ inv
  /-- The second composite is an identity. -/
  counit : inv ≫ hom ≅ 𝟙 b

end Canon

import Canon.Other.Proofs.HigherCategory.TensorMorita.Bundled
import Canon.Other.Proofs.HigherCategory.TensorMorita.Zigzag

/-!
# Adjoint bimodule categories and adjoint bimodule functors

Adjunctions in the two kinds of bicategories that finite tensor categories, their bimodule
categories and bimodule functors form.

* Between two bimodule functors: an adjunction of the underlying functors whose unit and counit
  are bimodule transformations.
* Between a `C`-`D`-bimodule category `M` and a `D`-`C`-bimodule category `N`: a unit
  `C ⟶ M ⊠_D N` and a counit `N ⊠_C M ⟶ D` whose two triangle composites are isomorphic to
  identities. As composites of bimodule categories are only defined up to equivalence, each
  triangle is written out on objects of the form `m' ⊠ n`: a balanced functor out of
  `(M ⊠_D N, M)` that extends `(m' ⊠ n, m) ↦ m' ◁ ε (n ⊠ m)` must send `(η c, m)` to `c ▷ m`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v u

variable {k : Type w} [Field k]

section Functor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u} [Category.{v} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]

/-- An adjunction between bimodule functors `F : M ⟶ N` and `G : N ⟶ M`, with `F` the left
adjoint: an adjunction of the underlying functors whose unit and counit are bimodule
transformations.

-/
structure BimoduleFunctorAdjunction (F : BimoduleFunctor k C D M N)
    (G : BimoduleFunctor k C D N M) where
  /-- The adjunction of the underlying functors. -/
  adj : F.toFunctor ⊣ G.toFunctor
  /-- The unit, as a bimodule transformation. -/
  unit : BimoduleFunctor.id k C D M ⟶ F.comp G
  /-- The counit, as a bimodule transformation. -/
  counit : G.comp F ⟶ BimoduleFunctor.id k C D N
  /-- The unit is that of the adjunction of functors. -/
  unit_toNatTrans : unit.toNatTrans = adj.unit
  /-- The counit is that of the adjunction of functors. -/
  counit_toNatTrans : counit.toNatTrans = adj.counit

/-- The bimodule functor `F` is part of a sequence of adjunctions
`⋯ ⊣ R i ⊣ L i ⊣ R (i + 1) ⊣ ⋯` that is infinite in both directions, with `R 0 = F`: it has a left
and a right adjoint, these have further adjoints, and so on.

-/
def BimoduleFunctor.HasAdjointChain (F : BimoduleFunctor k C D M N) : Prop :=
  ∃ (R : ℤ → BimoduleFunctor k C D M N) (L : ℤ → BimoduleFunctor k C D N M),
    R 0 = F ∧ ∀ i, Nonempty (BimoduleFunctorAdjunction (R i) (L i)) ∧
      Nonempty (BimoduleFunctorAdjunction (L i) (R (i + 1)))

end Functor

section Bimodule

attribute [local instance] BimoduleCategory.regular

variable {C D : FiniteTensorCat.{w, v, u} k}
  (M : FiniteBimoduleCat.{w, v, u} k C.carrier D.carrier)
  (N : FiniteBimoduleCat.{w, v, u} k D.carrier C.carrier)

/-- An adjunction between a `C`-`D`-bimodule category `M` and a `D`-`C`-bimodule category `N`
which makes `M`, read as a morphism from `C` to `D`, the one whose composite with `N` receives
the unit: composites `P` of `M` and `N` and `Q` of `N` and `M`, a unit `C ⟶ P`, a counit `Q ⟶ D`
and the two triangle isomorphisms.


-/
structure BimoduleAdjunction where
  /-- The composite of `M` and `N`. -/
  unitTarget : FiniteBimoduleCat.{w, v, u} k C.carrier C.carrier
  /-- The composite of `N` and `M`. -/
  counitSource : FiniteBimoduleCat.{w, v, u} k D.carrier D.carrier
  /-- The functor exhibiting the composite of `M` and `N`. -/
  unitBalanced : BimoduleBalancedFunctor k C.carrier D.carrier C.carrier M.carrier N.carrier
    unitTarget.carrier
  /-- It is a relative tensor product. -/
  unitBalanced_isRelativeTensor : unitBalanced.toBalancedFunctor.IsRelativeTensor
  /-- The functor exhibiting the composite of `N` and `M`. -/
  counitBalanced : BimoduleBalancedFunctor k D.carrier C.carrier D.carrier N.carrier M.carrier
    counitSource.carrier
  /-- It is a relative tensor product. -/
  counitBalanced_isRelativeTensor : counitBalanced.toBalancedFunctor.IsRelativeTensor
  /-- The unit. -/
  unit : BimoduleFunctor k C.carrier C.carrier C.carrier
    unitTarget.carrier
  /-- The counit. -/
  counit : BimoduleFunctor k D.carrier D.carrier counitSource.carrier
    D.carrier
  /-- The first triangle composite is isomorphic to the identity of `M`. -/
  left_triangle : Nonempty (BimoduleZigzagLeft (M := M.carrier) (N := N.carrier)
    (P := unitTarget.carrier) (Q := counitSource.carrier) unitBalanced counitBalanced unit counit
    unitBalanced_isRelativeTensor counitBalanced_isRelativeTensor)
  /-- The second triangle composite is isomorphic to the identity of `N`. -/
  right_triangle : Nonempty (BimoduleZigzagRight (M := M.carrier) (N := N.carrier)
    (P := unitTarget.carrier) (Q := counitSource.carrier) unitBalanced counitBalanced unit counit
    unitBalanced_isRelativeTensor counitBalanced_isRelativeTensor)

end Bimodule

end Canon

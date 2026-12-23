import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion

/-!
# The underlying n-fold Segal space of an n-uple Segal space

The inclusion of `n`-fold into `n`-uple Segal spaces has a right adjoint. We describe its values
by the universal property: maps from `n`-fold Segal spaces to the underlying one are maps to the
given space.
-/

open CategoryTheory

universe u

namespace Canon

variable {n : ℕ}

namespace MultiSimplicialSpace

/-- `ι : U ⟶ X` exhibits `U` as the underlying `n`-fold Segal space of `X`: it is an `n`-fold
Segal space and composition with `ι` is a weak equivalence on mapping spaces out of every
`n`-fold Segal space.


-/
structure IsUnderlyingNFold {U X : MultiSimplicialSpace.{u} n} (ι : U ⟶ X) : Prop where
  /-- The source is an `n`-fold Segal space. -/
  isNFold : U.IsNFoldSegalSpace
  /-- The source is injectively fibrant. -/
  fibrant_source : IsInjectivelyFibrant U
  /-- The target is injectively fibrant. -/
  fibrant_target : IsInjectivelyFibrant X
  /-- Composition with the map is a weak equivalence on maps out of `n`-fold Segal spaces. -/
  universal : ∀ W : MultiSimplicialSpace.{u} n, W.IsNFoldSegalSpace →
    IsWeakEquivalence (mapSpace.postcomp W ι)

end MultiSimplicialSpace

/-- `ι : U ⟶ X` exhibits `U` as the underlying diagram of `n`-fold Segal spaces of a diagram `X`
of `n`-uple Segal spaces over finite pointed sets, in particular of a symmetric monoidal one: at
each level it exhibits the underlying `n`-fold Segal space.


-/
structure GammaSpace.IsUnderlyingNFold {U X : GammaSpace.{u} n} (ι : U ⟶ X) : Prop where
  /-- Every level of the target is an `n`-uple category object in spaces. -/
  isNUple : ∀ m, (X.level m).IsNUpleSegalSpace
  /-- At every level the map exhibits the underlying `n`-fold Segal space. -/
  level : ∀ m, MultiSimplicialSpace.IsUnderlyingNFold
    (Functor.whiskerLeft (Prod.sectR (SegalGamma.mk m) (MultiSimplex n)ᵒᵖ) ι)

end Canon

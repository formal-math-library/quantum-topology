import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidal
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.MappingSpace

/-!
# Completion of n-fold Segal spaces

A completion is described by its universal property: a map to a complete `n`-fold Segal space
along which the derived mapping spaces into complete `n`-fold Segal spaces do not change. These
mapping spaces are computed with injectively fibrant targets.
-/

open CategoryTheory

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- A completion of an `n`-fold Segal space: a map to a complete one which is universal, up to
homotopy, among maps to complete `n`-fold Segal spaces.



-/
structure IsCompletion {X Y : MultiSimplicialSpace n} (f : X ⟶ Y) : Prop where
  /-- The source is an `n`-fold Segal space. -/
  isNFold : X.IsNFoldSegalSpace
  /-- The target is complete. -/
  isComplete : Y.IsCompleteNFoldSegalSpace
  /-- Restriction along the map is a weak equivalence of mapping spaces. -/
  universal : ∀ Z : MultiSimplicialSpace n, Z.IsCompleteNFoldSegalSpace → IsInjectivelyFibrant Z →
    IsWeakEquivalence (mapSpace.precomp f Z)

end MultiSimplicialSpace

namespace GammaSpace

variable {n : ℕ}

/-- A completion of a diagram of `n`-fold Segal spaces over Segal's category, in particular of a
symmetric monoidal one: a map which is a completion at each level. That the completion of a
symmetric monoidal one is again symmetric monoidal is Lemma 3.7 of the source and is not part of the
definition.



-/
structure IsCompletion {A B : GammaSpace n} (f : A ⟶ B) : Prop where
  /-- The map is a completion at each level. -/
  level : ∀ m, MultiSimplicialSpace.IsCompletion
    (Functor.whiskerLeft (Prod.sectR (SegalGamma.mk m) (MultiSimplex n)ᵒᵖ) f)

end GammaSpace

end Canon

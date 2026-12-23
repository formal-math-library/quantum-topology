import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic

/-!
# n-fold Segal spaces

An `n`-uple Segal space satisfies the Segal condition in each direction; an `n`-fold one is in
addition essentially constant above a vanishing index, and a complete one satisfies completeness
in each direction.
-/

open CategoryTheory Simplicial Opposite

namespace Canon

namespace MultiSimplicialSpace

variable {n : ℕ}

/-- The simplicial space obtained by letting the `i`-th index vary and fixing the others as in
`k`; the value `k i` is ignored. -/
def direction (X : MultiSimplicialSpace n) (i : Fin n) (k : MultiSimplex n) : SimplicialSpace :=
  (Functor.pi' fun j ↦ if j = i then 𝟭 SimplexCategory
    else (Functor.const SimplexCategory).obj (k j)).op ⋙ X

/-- The multi-index agreeing with `k` up to `i` and vanishing above `i`. -/
def zeroAbove (i : Fin n) (k : MultiSimplex n) : MultiSimplex n :=
  fun j ↦ if i < j then ⦋0⦌ else k j

/-- The projection whose image under an `n`-uple simplicial space is the degeneracy into level
`k`. -/
def toZeroAbove (i : Fin n) (k : MultiSimplex n) : k ⟶ zeroAbove i k :=
  fun j ↦ if h : i < j then SimplexCategory.const _ _ 0 ≫ eqToHom (if_pos h).symm
    else eqToHom (if_neg h).symm

/-- An `n`-uple Segal space: a Segal space in each direction.



-/
structure IsNUpleSegalSpace (X : MultiSimplicialSpace n) : Prop where
  /-- Spaces are Kan complexes. -/
  isKan : ∀ k, SSet.KanComplex (X.obj k)
  /-- The Segal condition in each direction. -/
  isSegal : ∀ (i : Fin n) (k : MultiSimplex n), (X.direction i k).IsSegalSpace

/-- An `n`-fold Segal space: an `n`-uple Segal space that is essentially constant in the indices
above any vanishing one.

-/
structure IsNFoldSegalSpace (X : MultiSimplicialSpace n) : Prop extends IsNUpleSegalSpace X where
  /-- When the `i`-th index is `0`, setting the later ones to `0` gives a weakly equivalent
  space through degeneracies. -/
  essentiallyConstant : ∀ (i : Fin n) (k : MultiSimplex n), k i = ⦋0⦌ →
    IsWeakEquivalence (X.map (toZeroAbove i k).op)

/-- A complete `n`-fold Segal space, that is an `(∞, n)`-category: in each direction, with later
indices `0`, it is a complete Segal space.

-/
structure IsCompleteNFoldSegalSpace (X : MultiSimplicialSpace n) : Prop
    extends IsNFoldSegalSpace X where
  /-- Completeness in each direction. -/
  isComplete : ∀ (i : Fin n) (k : MultiSimplex n), (∀ j, i < j → k j = ⦋0⦌) →
    (X.direction i k).IsCompleteSegalSpace

end MultiSimplicialSpace

end Canon

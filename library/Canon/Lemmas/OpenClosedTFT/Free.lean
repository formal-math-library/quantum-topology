/-
`2Cob^ext` is free on the knowledgeable Frobenius object of the generators.
-/
import Canon.Lemmas.Frobenius.OpenClosed.FreeEquivalence
import Canon.Lemmas.OpenClosedTFT.FunctorGenerators
import Canon.Lemmas.OpenClosedTFT.Transformation.FromGenerators

/-!
# Freeness of the category of words

Planar generators make the interval and the circle a knowledgeable Frobenius object on which
`2Cob^ext` is free.

## Main results

* `OpenClosedWord.PlanarGenerators.isFree`.
* `OpenClosedWord.PlanarGenerators.nonempty_equivalence`: evaluation is an equivalence.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace OpenClosedWord.PlanarGenerators

variable (G : PlanarGenerators)

/-- `2Cob^ext` is free on the knowledgeable Frobenius object of planar generators. -/
theorem isFree : IsFreeSymmetricMonoidalOnKnowledgeableFrobenius.{1, 0, v, u} G.knowledgeable where
  exists_functor _ _ _ _ Q := exists_functor Q G
  existsUnique_natTrans V _ _ _ F F' _ _ := G.existsUnique_natTrans V F F'

include G in
/-- Braided functors out of `2Cob^ext` form a category equivalent to that of knowledgeable
Frobenius objects. -/
theorem nonempty_equivalence (V : Type u) [Category.{v} V] [MonoidalCategory V]
    [SymmetricCategory V] :
    Nonempty (BraidedFunctor OpenClosedWord V ≌ KnowledgeableFrobenius V) :=
  have := (isFree.{v, u} G).isEquivalence_evalFunctor V
  ⟨(G.knowledgeable.evalFunctor V).asEquivalence⟩

end OpenClosedWord.PlanarGenerators

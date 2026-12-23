import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.Stable.CofiberSquares
import Canon.Lemmas.InfinityCat.Stable.SquareEquivalence
import Canon.Lemmas.InfinityCat.Stable.SquareRecorner

/-!
# The cofibre functor on arrows, three times

In a pointed quasicategory with cofibres the cofibre functor sends an arrow `f` to the arrow from
the target of `f` to its cofibre.  Applied three times it is the suspension of arrows, up to
natural equivalence (Lurie, *Higher algebra*, proof of Proposition 1.4.2.11): pasting the cofibre
square of `f` with the transposed one of its cofibre gives the suspension square of the source.
If the suspension is an equivalence, so is the cofibre functor, and taking the right edge is then
a trivial fibration from the cofibre squares to the arrows.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- The identity of a quasicategory is an equivalence. -/
theorem isEquivalence_identity (X : SSet.{u}) [Quasicategory X] : IsEquivalence (𝟙 X) :=
  ⟨inferInstance, inferInstance, 𝟙 X, by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _,
    by rw [Category.id_comp]; exact areNaturallyEquivalent_refl _⟩

end SatakeTheory.RankOne.InfinityCat

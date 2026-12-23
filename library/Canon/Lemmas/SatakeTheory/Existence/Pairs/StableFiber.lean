import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.HomotopyIndexFibre
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.SatakeTheory.Existence.FiberSums
import Mathlib.CategoryTheory.Preadditive.Transfer

/-!
# The objects over one object of a family with stable fibres

The homotopy category of a fibre is the fibre of the homotopy category.  So small families of
objects over one object have coproducts when the fibre is cocomplete, and arrows over the identity
can be added when it is stable.

## Main results

* `SatakeTheory.exists_isFiberSum`: coproducts.
* `SatakeTheory.nonempty_preadditive_fiber`: sums of arrows.
-/

universe v u w w'

open CategoryTheory Functor Simplicial Limits SSet InfinityCat

namespace SatakeTheory

variable {S : Type u} [Category.{v} S] {A : SSet.{max u v}} {p : A ⟶ nerve S} [Quasicategory A]
  [InnerFibration p] {s : (nerve S) _⦋0⦌}

/-- **Coproducts of the objects over one object** exist when the fibre is cocomplete. -/
theorem exists_isFiberSum [UnivLE.{w, max u v}]
    (h : SSet.IsCocomplete.{w} (fibre p s : SSet.{max u v})) {Λ : Type w'} [Small.{w} Λ]
    (F : Λ → (indexFunctor p).Fiber (nerveEquiv s)) :
    ∃ (K : (indexFunctor p).Fiber (nerveEquiv s)) (κ : ∀ l, F l ⟶ K),
      IsFiberSum (indexFunctor p) (nerveEquiv s) fun l => (κ l).1 := by
  have := isEquivalence_fibreToFiber p s
  have := quasicategory_fibre p s
  have := DiscreteDiagram.hasCoproducts.{w} h
  have : HasCoproducts.{w} ((indexFunctor p).Fiber (nerveEquiv s)) := fun J =>
    Adjunction.hasColimitsOfShape_of_equivalence (fibreToFiber p s).inv
  have : HasColimitsOfShape (Discrete Λ) ((indexFunctor p).Fiber (nerveEquiv s)) :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} Λ)).symm
  exact ⟨∐ F, Sigma.ι F, (isFiberSum_iff _).2 ⟨coproductIsCoproduct F⟩⟩

/-- **Arrows over the identity can be added** when the fibre is stable. -/
theorem nonempty_preadditive_fiber (h : IsStableCategory (fibre p s : SSet.{max u v})) :
    Nonempty (Preadditive ((indexFunctor p).Fiber (nerveEquiv s))) :=
  have := isEquivalence_fibreToFiber p s
  letI : Preadditive ((truncation 2).obj (fibre p s : SSet.{max u v})).HomotopyCategory :=
    hoPreadditive h
  ⟨Preadditive.ofFullyFaithful (.ofFullyFaithful (fibreToFiber p s).inv)⟩

end SatakeTheory

import Canon.Lemmas.Supplements.CobordismAction.ComponentEquivalence
import Canon.Lemmas.Supplements.HigherCat.DiscreteComponent
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Functors that are equivalences onto components of nerves

A functor to a class of objects closed under arrows in both directions, with an inverse on this
class up to zigzags of natural transformations, is an equivalence of nerves onto a union of path
components.

## Main results

* `Supplements.isComponentEquivalence_nerveMap_of_zigzag`
-/

universe u v

open CategoryTheory
open FurtherProofs.MultifusionClassification (isWeakEquivalence_nerveMap_of_zigzag)

namespace Supplements

/-- A functor with an inverse up to zigzags on a class of objects closed under arrows in both
directions is an equivalence of nerves onto a union of path components. -/
theorem isComponentEquivalence_nerveMap_of_zigzag {C D : Type u} [Category.{v} C] [Category.{v} D]
    {F : C ⥤ D} {Q : ObjectProperty D} (hQ : ∀ {X Y : D}, (X ⟶ Y) → (Q X ↔ Q Y))
    (hF : ∀ c, Q (F.obj c)) (L : Q.FullSubcategory ⥤ C) (h : Zigzag (Q.lift F hF ⋙ L) (𝟭 C))
    (h' : Zigzag (L ⋙ Q.lift F hF) (𝟭 Q.FullSubcategory)) : IsComponentEquivalence (nerveMap F) :=
  ⟨_, nerveMap (Q.lift F hF), nerveMap Q.ι, rfl, isWeakEquivalence_nerveMap_of_zigzag _ L h h',
    isPathComponentInclusion_nerveMap_ι hQ⟩

end Supplements

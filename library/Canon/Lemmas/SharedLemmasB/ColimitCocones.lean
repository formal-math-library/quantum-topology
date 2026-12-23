/-
Colimits of diagrams of categories in two models of higher categories.
-/
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.FurtherNotions.ColimitOfCategories

/-!
# Colimit cocones in quasicategories and in simplicial spaces

`InfinityCat.IsColimitCocone` is the universal property of a cocone in a quasicategory, and
`HigherFusion.IsColimitCocone` that of a cocone in an n-uple simplicial space. A category is both,
by its nerve and with discrete levels; there the two properties agree, for diagrams of every shape.

## Main results

* `isColimitCocone_iff_infinityCat`: a cocone on a functor is a colimit cocone in both senses or
  in neither.
-/

namespace SharedLemmasB.ColimitCocones

open CategoryTheory Limits MonoidalCategory Simplicial HigherCat HigherCat.NUpleSimplicialSpace
  FurtherNotions.FunctorCategorySpace

/-- For a cocone on a functor between categories the universal property in simplicial spaces is
that in quasicategories. -/
theorem isColimitCocone_iff_infinityCat {J C : Type} [SmallCategory J] [SmallCategory C]
    {F : J ⥤ C} (t : Cocone F) :
    HigherFusion.IsColimitCocone (functorMap (WithTerminal.incl : J ⥤ WithTerminal J))
        (coherentNat.ofNatTrans (functorMap (coconeFunctor t))) ↔
      InfinityCat.IsColimitCocone (InfinityCat.nerveCocone t) (nerveEquiv.symm t.pt) :=
  (isColimitCocone_iff_isColimit t).trans (InfinityCat.isColimitCocone_nerveCocone_iff t).symm

end SharedLemmasB.ColimitCocones

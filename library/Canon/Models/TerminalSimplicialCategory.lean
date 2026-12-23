import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

open CategoryTheory MonoidalCategory

namespace TerminalSimplicialCategory

/-- The one object of the terminal simplicial category.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
-/
structure Pt : Type

/-- The terminal simplicial category: one object, mapping space the point `𝟙_ SSet`, identity and
composition the unique maps.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
-/
instance instEnrichedCategory : EnrichedCategory SSet.{0} Pt where
  Hom _ _ := 𝟙_ SSet
  id _ := 𝟙 _
  comp _ _ _ := (λ_ _).hom
  id_comp _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  comp_id _ _ := CartesianMonoidalCategory.toUnit_unique _ _
  assoc _ _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

/-- The simplicial functor from a simplicial category `C` to the terminal one: every mapping space
goes to the point.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered, pdf p. 17.
-/
def toPt (C : Type*) [EnrichedCategory SSet.{0} C] : EnrichedFunctor SSet.{0} C Pt where
  obj _ := Pt.mk
  map _ _ := CartesianMonoidalCategory.toUnit _
  map_id _ := CartesianMonoidalCategory.toUnit_unique _ _
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique _ _

end TerminalSimplicialCategory

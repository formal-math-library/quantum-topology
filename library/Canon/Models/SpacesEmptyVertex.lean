import Canon.Lemmas.SSet.SpacesNerve.Vertices
import Canon.AlgebraicTopology.Quasicategory.GeometricRealization.Sanity

/-!
# The empty space as a vertex of the Kan part of the coherent nerve of simplicial sets

It is initial, so it is the colimit of the empty diagram, and it is not final.

## Main results

* `SpacesExamples.exists_isColimitCocone_empty`, `SpacesExamples.not_isHomTerminal_empty`.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet

noncomputable section

namespace SpacesExamples

/-- The vertex of the empty Kan complex. -/
def empty : (SpacesNerve.KanPart.{u} : SSet.{u + 1}) _⦋0⦌ :=
  SpacesNerve.iso.hom.app _ GeometricRealizationSanity.emptyVertex

/-- The empty Kan complex is not final. -/
theorem not_isHomTerminal_empty :
    ¬ IsHomTerminal (SpacesNerve.KanPart.{u} : SSet.{u + 1}) empty := fun h =>
  GeometricRealizationSanity.not_isHomTerminal_emptyVertex
    ((isHomTerminal_iff_of_iso SpacesNerve.iso _).1 h)

/-- The empty Kan complex is initial. -/
theorem isHomInitial_empty : IsHomInitial (SpacesNerve.KanPart.{u} : SSet.{u + 1}) empty :=
  (isHomInitial_iff_of_iso SpacesNerve.iso _).2 GeometricRealizationSanity.isHomInitial_emptyVertex

/-- There is a cocone under the diagram of empty shape with apex the empty Kan complex, and it
is a colimit cocone. -/
theorem exists_isColimitCocone_empty :
    ∃ c : (coconeSpace (initial.to (SpacesNerve.KanPart.{u} : SSet.{u + 1}))) _⦋0⦌,
      coconeApex c = empty ∧ IsColimitCocone c := by
  obtain ⟨c, hc⟩ := (coconeApex_bijective_of_isInitial (initialIsInitial (C := SSet.{u + 1}))
    (initial.to (SpacesNerve.KanPart.{u} : SSet.{u + 1}))).2 empty
  exact ⟨c, hc, (isColimitCocone_iff_isHomInitial_of_isInitial
    (initialIsInitial (C := SSet.{u + 1})) _ c).2
    (hc.symm ▸ isHomInitial_empty)⟩

end SpacesExamples

end

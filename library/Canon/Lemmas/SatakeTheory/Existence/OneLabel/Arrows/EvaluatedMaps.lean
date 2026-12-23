import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.SectionArrows

/-!
# Operators of evaluated arrows

An evaluation takes arrows over an operator to arrows over its map of pointed sets.

## Main results

* `SatakeTheory.PlacedPoints.Evaluation.isHomLift_map`
-/

noncomputable section

universe w

open CategoryTheory MonoidalCategory InfinityCat LanglandsSpectral

namespace SatakeTheory.PlacedPoints.Evaluation

variable {J O : Type w} [Category.{0} J] [Category.{0} O] {D : J ⥤ O} {π : O ⥤ FinPtd.{w}}
  {B E W K : SSet.{w}} [SSet.Quasicategory B] {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} [SSet.Quasicategory (correspondenceFamily ω β p)] {a : K ⟶ B}
  {H : PlacedPoints D ω β a} {hq : IsCoCartesianFamily p} (V : H.Evaluation hq)

/-- **Evaluated arrows** lie over the maps of their operators. -/
theorem isHomLift_map {x y : PlacedSections D ω β p} (φ : x ⟶ y) :
    (sectionsIndex p a).IsHomLift (π.map (D.map φ.place)) (V.functor.map φ) :=
  hom_induction (P := fun φ =>
    (sectionsIndex p a).IsHomLift (π.map (D.map φ.place)) (V.functor.map φ))
    (fun _ _ hs => (V.isLevelMap hs).isHomLift) φ

end SatakeTheory.PlacedPoints.Evaluation

end

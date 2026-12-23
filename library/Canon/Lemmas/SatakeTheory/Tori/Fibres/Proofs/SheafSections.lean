import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.SpreadValues
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationClass

/-!
# The sections of colours given by sheaves

A sheaf on the prestack spread over the curve gives a colour.  Its section takes a point over the
colour to the value of the sheaf at this point.

## Main results

* `SatakeTheory.fromSpreadSheaves_section`: the section of the colour of a sheaf.
* `SatakeTheory.spreadValues_powerEval`: the value at the only label.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory

/-- The section of a vertex, as a map of points. -/
theorem sectionsToSimplex_vertex {O : Type u} [Category.{0} O] {π : O ⥤ FinPtd.{u}} {X : O}
    {r : Fin (π.obj X).card} (hr : ∀ s, s = r) {B E W K : SSet.{u}} (ω : W ⟶ nerve (Operation π))
    (p : E ⟶ B ⊗ NFin.{u}) (a : K ⟶ B)
    (j : pullback (SSet.const (nerveEquiv.symm (Operation.identity X r)) :
      Δ[0] ⟶ nerve (Operation π)) ω ⟶ K)
    (x : (underlying (coCartesianSectionsProj p (a ▷ NFin.{u})) : SSet.{u}) _⦋0⦌) :
    sectionsToSimplex hr ω p a j x =
      (partPoints.toIdentity hr ω 0 ≫ j) ≫ lift (𝟙 K) (SSet.const x) ≫ sectionsEvaluation p a := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sectionsEvaluation p a) ?_)
  refine (lift_whiskerLeft _ _ _).trans ?_
  rw [comp_lift, Category.comp_id, comp_const]
  exact congrArg (lift _) ((congrArg (_ ≫ ·) (yonedaEquiv_symm_zero x)).trans (comp_const _ _))

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

/-- The value at the only label. -/
theorem spreadValues_powerEval : spreadValues X W 0 ≫
    ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0) = Tori.entryValue X W ⟨0⟩ :=
  ObjectProperty.hom_ext _ (LanglandsTheory.powerLift_powerEval _ 0)

/-- The section of a sheaf on the spread prestack at the points over the colour. -/
theorem fromSpreadSheaves_section [CharZero k] {n : ℕ}
    (M : (QCoh (spreadPrestack X W (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌) :
    ((fromSpreadSheaves X W n).app _ M).1.2.1 =
      wholeIdentity X W n ≫ colourPoints.toDgPoints X W n ≫ sectionMap _ M :=
  (sectionsToSimplex_vertex _ _ _ _ _ M).trans ((Category.assoc _ _ _).trans
    (congrArg (fun t => wholeIdentity X W n ≫ colourPoints.toDgPoints X W n ≫ t)
      (sectionMap_eq_qcohFamily M).symm))

end SatakeTheory

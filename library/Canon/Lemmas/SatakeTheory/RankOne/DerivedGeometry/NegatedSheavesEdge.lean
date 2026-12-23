import Canon.DerivedGeometry.NegatedSheaves
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.QCohPointValues

/-!
# Negation is natural

Negation of modules commutes with maps of modules.  So a sheaf equivalent to one that a loop
negates is negated by that loop.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat SSet
open DerivedGeometry.Koszul

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable [Algebra ℚ k] {Y : Prestack k}

/-- The family of modules of a sheaf is the family of all sheaves at it. -/
theorem sectionMap_eq_qcohFamily (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌) :
    sectionMap Y F = lift (𝟙 _) (SSet.const F) ≫ qcohFamily Y :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((QCoh Y).ι ≫ (QCohTensor Y).ι ≫ fst _ _) F

end Prestack

end SatakeTheory.RankOne.DerivedGeometry

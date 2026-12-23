import Canon.Lemmas.MainEquivalence.Crystals.LinearHomology
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SheafMultiples

/-!
# The modules over the operators of a crystal are linear in the crystal

## Main results

* `SatakeTheory.CoarseFunctor.Joint.linear_chartModule_of_coordinates`: at points with coordinates.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]

/-- In coordinates the modules of a crystal are linear in the crystal. -/
theorem linear_chartModule_of_coordinates {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) :
    (chartModule w).Linear k := by
  let C := StableHomotopy (isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec w)))
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k (X.p.obj w))) ⥤ C :=
    moduleCrystal k (X.p.obj w)
  have : E.IsEquivalence := isEquivalence_moduleCrystal k (X.p.obj w)
  have h : (E.inv ⋙ DerivedCategory.homologyFunctor _ 0).Linear k := by
    refine DerivedCategory.linear_inv_comp_homologyFunctor fun f a =>
      (moduleCrystal_map_smul k _ c f a).trans ?_
    refine (congrArg (E.map f ≫ ·) (sectionScalar_eq_smul_id (E.obj _) a)).trans ?_
    rw [Linear.comp_smul, Category.comp_id]
  have hP {Y Z : Prestack k} (f : Y ⟶ Z) : (hoPull f).Linear k := inferInstance
  have : (chartRestriction w).Linear k := hP _
  exact inferInstanceAs
    ((chartRestriction w ⋙ (E.inv ⋙ DerivedCategory.homologyFunctor _ 0)).Linear k)

end SatakeTheory.CoarseFunctor.Joint

end

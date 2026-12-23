import Canon.Lemmas.DerivedGeometry.IndProper.DiscreteTargets
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CrystalComplexes
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Maps of charts of a de Rham prestack

A map of classical points of the de Rham prestack of a scheme comes from a map, in the other
direction, of prestacks with these points as initial points.

## Main results

* `SatakeTheory.CoarseFunctor.exists_chartMap`
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry InfinityCat
open DerivedGeometry.Prestack LanglandsStatement MonoidalCategory CartesianMonoidalCategory
open LanglandsTheory.CrystalPoint (finiteTypePoints finiteTypePoints_algebra)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **Maps of classical points are maps of charts**, in the other direction. -/
theorem exists_chartMap {Y Y' : Prestack k} {c : Y ⟶ schemeDeRham X} {c' : Y' ⟶ schemeDeRham X}
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    (hy' : IsStronglyInitial y') {q q' : ReductionPoint X}
    (hq : (dgPointsMap c).app _ y = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q))
    (hq' : (dgPointsMap c').app _ y' = (finiteTypePoints X).app (op ⦋0⦌) (nerveEquiv.symm q'))
    (m : q ⟶ q') :
    ∃ (g : Y' ⟶ Y) (_ : g ≫ c = c') (E : Edge y ((dgPointsMap g).app _ y')),
      (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
        (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge := by
  have hc : leftFibrations (Hom.points c) :=
    (isDiscreteLeftFibration_functorDeRham _).leftFibrations_of_comp (Hom.points_proj c) Y.property
  obtain ⟨y₁, e, hy₁, he⟩ := (leftFibrations_dgPointsMap c hc).exists_edge_lift y
    (((nerve.edgeMk m).map (finiteTypePoints X)).ofEq hq.symm hq'.symm)
  have hw : IsStronglyInitial y'.1.1 :=
    (AnimatedEquivalence.isEquivalence_dgPoints_fst Y').isStronglyInitial_app hy'
  obtain ⟨φ, hφ, hφy⟩ := leftFibrations.exists_map_of_isStronglyInitial hc (Hom.points c') hw
    y₁.1.1 (congrArg (fun v => v.1.1) hy₁)
  let g : Y' ⟶ Y := ObjectProperty.homMk (Over.homMk φ (by
    refine (congrArg (φ ≫ ·) (Hom.points_proj c)).symm.trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hφ).trans (Hom.points_proj c'))))
  have hg : (dgPointsMap g).app _ y' = y₁ := Subtype.ext (Prod.ext hφy
    (congrArg (fun v => v.1.2) hy₁).symm)
  refine ⟨g, ObjectProperty.hom_ext _ (Over.OverMorphism.ext hφ), e.ofEq rfl hg.symm, ?_⟩
  exact (congrArg ((dgPoints.algebra (schemeDeRham X)).app (op ⦋1⦌)) he).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (finiteTypePoints_algebra X) (op ⦋1⦌))
      (nerve.edgeMk m).edge).trans
      (congrArg ((resolvedPoints k).app (op ⦋1⦌)) (nerveMap_app_mk₁ (ReductionPoint.forget X) m)))

end SatakeTheory.CoarseFunctor

end

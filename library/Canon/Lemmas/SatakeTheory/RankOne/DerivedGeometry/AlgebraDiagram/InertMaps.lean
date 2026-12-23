import Canon.DerivedGeometry.DG.ConstantForms
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyBaseChange
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint

/-!
# CoCartesian edges from chain maps of tuples of semifree modules

A map of tuples of semifree modules over `R` that, over each position of its target, has one
position of the source and sends the generators there to the generators gives a coCartesian edge
of the modules over `R`.

## Main results

* `DerivedGeometry.constantForms_comp_toNFin`: the constant forms keep the positions.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The constant forms keep the maps of positions. -/
theorem constantFormsFunctor_comp_toFinPtd :
    constantFormsFunctor R ⋙ moduleTuplesToFinPtd k = SemifreeOperators.toFinPtd R.1 :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ F =>
    (levelExtension_indexHom F _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The constant forms are a map over pointed finite sets. -/
theorem constantForms_comp_toNFin :
    constantForms R ≫ modProj (algebraVertex R) = SemifreeOperators.toNFin R.1 := by
  ext d x
  exact (CoherentNerve.toNerveApp_ofOrderFunctor (isConstantOnEdges_moduleTuplesToFinPtd k)
    d.unop.len (x ⋙ constantFormsFunctor R)).trans
      (congrArg (x ⋙ ·) (constantFormsFunctor_comp_toFinPtd R))

open SemifreeTuple

end SatakeTheory.RankOne.DerivedGeometry

import Canon.Lemmas.DerivedGeometry.DG.TupleEdges
import Canon.Lemmas.DerivedGeometry.DGModule.ModulePairs
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ProperPushforward.UnitHomology

/-!
# The section of unit modules along strict families of algebras

Semifree algebras with all their maps map functorially to pairs, an algebra to itself as a module
over itself.  Along a strict family of semifree algebras the section of unit modules is the image
of this functor.

## Main definitions and results

* `DerivedGeometry.SemifreePair.unitPairs`: the functor;
* `DerivedGeometry.SemifreePair.algebraConstantForms_unitSection`: it gives the unit section.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SemifreePair

open _root_.DerivedGeometry _root_.DerivedGeometry.SemifreePair

variable (k : Type u) [CommRing k]

/-- An algebra as the pair of itself and itself, functorially. -/
def unitPairs : SemifreeAlgebraMaps k ⥤ SemifreePair k where
  obj R := unitPair R
  map φ := unitPairMap φ.hom
  map_id _ := DGModuleOver.hom_ext rfl fun _ => Finsupp.ext fun _ => rfl
  map_comp _ _ := DGModuleOver.hom_ext rfl fun _ => Finsupp.ext fun _ => rfl

variable {k}

/-- On forms the maps of unit pairs are the values of the simplicial functor of unit tuples. -/
theorem map_tupleConstantForms_unitPairMap {R S : SemifreeAlgebraMaps k} (φ : R ⟶ S) :
    (toTuples k ⋙ tupleConstantForms k).map ((unitPairs k).map φ) =
      (CoherentNerve.underlying (unitFunctor k)).map ((algebraConstantForms k).map φ) := by
  let x := CoherentNerve.down.{u} 1 ⋙
    ComposableArrows.mk₁ ((toTuples k ⋙ tupleConstantForms k).map ((unitPairs k).map φ))
  let y := CoherentNerve.down.{u} 1 ⋙
    ComposableArrows.mk₁ ((algebraConstantForms k).map φ)
  have h : CoherentNerve.ofOrderFunctor x =
      CoherentNerve.ofOrderFunctor (y ⋙ CoherentNerve.underlying (unitFunctor k)) :=
    Eq.trans (congrArg CoherentNerve.ofOrderFunctor
        (show x = CoherentNerve.down.{u} 1 ⋙ (ComposableArrows.mk₁ (unitPairMap φ.hom) ⋙
          toTuples k ⋙ tupleConstantForms k) from congrArg (CoherentNerve.down.{u} 1 ⋙ ·)
            (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)))
      <| (edge_unitPairMap φ.hom).trans
        (CoherentNerve.ofOrderFunctor_comp_enriched (unitFunctor k) y)
  let i : ULift.{u} (Fin 2) := ⟨0⟩
  let j : ULift.{u} (Fin 2) := ⟨1⟩
  have hij : i ≤ j := Fin.zero_le (1 : Fin 2)
  have e := congr_arg_heq (fun T => (CoherentNerve.underlying T).map
    (CoherentNerve.edgePath i j hij)) h
  rw [CoherentNerve.underlying_ofOrderFunctor_map_edgePath,
    CoherentNerve.underlying_ofOrderFunctor_map_edgePath] at e
  exact eq_of_heq e

/-- **The section of unit modules along strict maps of algebras is the functor of unit pairs.** -/
theorem algebraConstantForms_unitSection :
    (nerveMap (algebraConstantForms k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj) ≫
        unitSection k =
      nerveMap (unitPairs k ⋙ toTuples k) ≫ SemifreeTuples.toFamily k := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let x' : ComposableArrows (SemifreeAlgebraMaps k) d.unop.len := x
  refine (CoherentNerve.ofOrderFunctor_comp_enriched (unitFunctor k)
    (CoherentNerve.down.{u} _ ⋙ x' ⋙ algebraConstantForms k)).trans ?_
  refine congrArg CoherentNerve.ofOrderFunctor ?_
  have e : algebraConstantForms k ⋙ CoherentNerve.underlying (unitFunctor k) =
      (unitPairs k ⋙ toTuples k) ⋙ tupleConstantForms k :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun R S φ =>
      heq_of_eq (map_tupleConstantForms_unitPairMap φ).symm
  exact congrArg (fun G : SemifreeAlgebraMaps k ⥤ (moduleTuples k).Obj =>
    CoherentNerve.down.{u} _ ⋙ x' ⋙ G) e

end SatakeTheory.RankOne.DerivedGeometry.SemifreePair

end

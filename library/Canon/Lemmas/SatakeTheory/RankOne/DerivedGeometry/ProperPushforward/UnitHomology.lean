import Canon.Lemmas.DerivedGeometry.ProperPushforward.SheafHomology
import Canon.Lemmas.DerivedGeometry.StructureSheafHomology
import Canon.Lemmas.Quasicategory.NerveArrows

/-!
# Homology of the structure sheaf, as the homology of the algebras

At a dg point over a semifree algebra `R` the structure sheaf is `R` as a module over itself, so
its homology in degree `n` is `Hₙ(R)`, and along an edge of dg points over the edge of a map of
algebras it is the map induced by that map.

## Main definitions and results

* `DerivedGeometry.SemifreePair.unitPairMap φ`: a map of algebras as a map of pairs;
* `DerivedGeometry.SemifreePair.edge_unitPairMap`: its edge is that of the unit section;
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreePair

open _root_.DerivedGeometry.SemifreePair

variable {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- The pair of an algebra and itself. -/
abbrev unitPair (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) : SemifreePair k :=
  ⟨R, SemifreeModule.unit R.1.obj⟩

/-- A map of algebras as a map of the pairs of the algebras and themselves. -/
def unitPairMap (φ : R.1 ⟶ S.1) : unitPair R ⟶ unitPair S :=
  DGModuleOver.homMk φ.hom
    (Finsupp.mapRange.addMonoidHom φ.hom.toAlgHom.toRingHom.toAddMonoidHom)
    (fun a x => Finsupp.ext fun i => map_mul φ.hom.toAlgHom a _)
    (fun hx i => φ.hom.map_mem (hx i))
    (fun x => by
      change PUnit.{u + 1} →₀ R.1.obj.carrier at x
      rw [Finsupp.unique_single x]
      refine (congrArg _ (SemifreeModule.unit_d_single _)).trans ?_
      refine (Finsupp.mapRange_single (hf := map_zero _)).trans ?_
      refine Eq.trans ?_ (congrArg _ (Finsupp.mapRange_single (hf := map_zero _))).symm
      refine Eq.trans ?_ (SemifreeModule.unit_d_single _).symm
      exact congrArg (Finsupp.single PUnit.unit) (φ.hom.map_d _))

/-- The edge of the map of pairs of a map of algebras is that of the section of unit modules. -/
theorem edge_unitPairMap (φ : R.1 ⟶ S.1) :
    edge (unitPairMap φ) = (unitSection k).app (op ⦋1⦌) (algebraEdge φ).edge := by
  refine Eq.trans ?_ (CoherentNerve.eq_ofOrderFunctor_mk₁ _).symm
  refine congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let T : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2)))
    (semifreeAlgebras k).Obj := (algebraEdge φ).edge
  have hmap : ∀ {X Y : SimplicialThickening (ULift.{u} (Fin 2))} (p : X ⟶ Y),
      (CoherentNerve.underlying (EnrichedFunctor.comp SSet T (unitFunctor k))).map p =
        (CoherentNerve.underlying (unitFunctor k)).map ((CoherentNerve.underlying T).map p) := by
    intro X Y p
    rw [CoherentNerve.underlying_map, CoherentNerve.underlying_map, CoherentNerve.underlying_map]
    exact (congrArg (fun z => (SimplicialCategory.homEquiv' _ _).symm
      (((unitFunctor k).map _ _).app _ z)) (Equiv.apply_symm_apply _ _)).symm
  have h : (CoherentNerve.underlying T).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        algebraMapHom φ := CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _
  refine Eq.trans ?_ ((congrArg (CoherentNerve.underlying (unitFunctor k)).map h).symm.trans
    (hmap _).symm)
  refine Subtype.ext (NatTrans.ext (funext fun d => ?_))
  refine Eq.trans ?_ (underlying_unitFunctor_app k (algebraMapHom φ) d).symm
  show tupleExtension (tupleHom (unitPairMap φ)) d = unitLevelHom (formsMap φ d)
  refine SemifreeTuple.hom_ext_constants (tupleExtension_algHom _ d)
    (tupleExtension_indexHom _ d) ?_
  refine (constants_tupleExtension _ d).trans (ModuleTuple.Hom.ext ?_ rfl fun a x => ?_)
  · exact (constIncl_formsMap φ d).symm
  refine Eq.trans ?_ (SemifreeTuple.constants_comp_maps
    (X := (unitPair R).tuple) (unitLevelHom (formsMap φ d)) a x).symm
  show ((Koszul.crossing _ _ _).negOnePow : ℤ) • (SemifreeModule.unit S.1.obj).toBaseChange
      ((constIncl S.1).app d).hom (DGModuleOver.Hom.apply (unitPairMap φ) (x a).val) =
    sectionUnitMap ((constIncl R.1).app d).hom ((constIncl S.1).app d).hom (formsMap φ d).hom
      ((SemifreeModule.unit R.1.obj).toBaseChange ((constIncl R.1).app d).hom (x a).val)
  rw [show Koszul.crossing (tupleHom (unitPairMap φ)).indexHom _ _ = 0 from
    Koszul.crossing_id_eq_zero _ _, Int.negOnePow_zero, Units.val_one, one_smul]
  refine Finsupp.ext fun i => ?_
  exact congrArg (fun g : R.1 ⟶ (tensorForms S.1).obj d => g.hom.toAlgHom
    (DFunLike.coe (F := PUnit.{u + 1} →₀ R.1.obj.carrier) (x a).val i))
      (constIncl_formsMap φ d).symm

end SemifreePair

end SatakeTheory.RankOne.DerivedGeometry

end

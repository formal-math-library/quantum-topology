import Canon.Lemmas.DerivedGeometry.DGModule.StrictModelsGenerators
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Unit.Sections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Tower.Proofs.Crystal
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The unit cycle over the points under the universal point

A cycle `y` of the resolution of the operators, pushed from `1 ⊗ y` at the universal point, gives
a map from the section of the shifted unit to the restriction of the crystal of the operators.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.PointModels.underCycle`: the pushed cycles;
* `DerivedGeometry.SmoothCrystals.PointModels.underUnitHom`: the map at a point, with
  `DerivedGeometry.SmoothCrystals.PointModels.totalMap_underUnitHom`;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_unitToCrystal`: the map of sections.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.sectionArrows (objPoint)

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  _root_.DerivedGeometry.SmoothCrystals.PointModels
open DerivedGeometry.SmoothCrystals.ClassicalPoint (UnderUniversal underPoints)

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]
  (Q : PointModels k R) {n : ℤ}
  {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
  (y : L.X (-n)) (hy : (L.d (-n) (-n + 1)).hom y = 0)

/-- The crystal at the points under the universal point. -/
abbrev underCrystal (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    AsSmall.{u + 1} (UnderUniversal k R) ⥤ DGModulePair k :=
  underPoints k R ⋙ Q.crystalAt L

/-- The cycle `1 ⊗ y`, pushed from the universal point. -/
def underCycle (w : AsSmall.{u + 1} (UnderUniversal k R)) :
    {v : ((Q.underCrystal L).obj w).module.Homog // ((Q.underCrystal L).obj w).module.d v.val =
       0} :=
  DGModulePair.mapCycle ((Q.crystalAt L).map (AsSmall.down.obj w).hom)
    (Q.tmulCycle (ClassicalPoint.universal k R) y hy)

omit [CharZero k] in
/-- The pushed cycles are compatible. -/
theorem apply_underCycle {v w : AsSmall.{u + 1} (UnderUniversal k R)} (g : v ⟶ w) :
    DGModuleOver.Hom.apply ((Q.underCrystal L).map g) (Q.underCycle y hy v).1.val =
      (Q.underCycle y hy w).1.val := by
  let P := Q.crystalAt L
  refine Eq.trans ?_ (congrArg
    (fun f : P.obj (ClassicalPoint.universal k R) ⟶ P.obj ((underPoints k R).obj w) =>
      DGModuleOver.Hom.apply f (Q.tmulCycle (ClassicalPoint.universal k R) y hy).1.val)
    ((P.map_comp _ _).symm.trans (congrArg P.map (Under.w (AsSmall.down.map g)))))
  rfl

omit [CharZero k] [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n,
    Module.Projective R (PrincipalParts k R n)] in
/-- A shifted unit has no differential. -/
theorem differential_shiftedUnitModule (z : ClassicalPoint k R) (n : ℤ)
    (i : (Q.shiftedUnitModule z n).basis) : (Q.shiftedUnitModule z n).differential i = 0 := by
  show (n.negOnePow : ℤ) • (SemifreeModule.unit (Q.alg.obj z).1.obj).suspend n 0 = 0
  rw [map_zero, smul_zero]

/-- The base change of the shifted unit, to the free module on one generator. -/
abbrev underUnitToFree : StrictModels.strictPairs (P := Q.underCrystal L) Q.underStructureMap
      (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) ⟶
    StrictModels.strictPairs (P := Q.underCrystal L) Q.underStructureMap
      (SemifreeModule.free Q.universalAlg.1.obj fun _ : PUnit.{u + 1} => n) :=
  StrictModels.genPairs (P := Q.underCrystal L) Q.underStructureMap Q.underStructureMap
    (M := Q.shiftedUnitModule (ClassicalPoint.universal k R) n)
    (M' := SemifreeModule.free Q.universalAlg.1.obj fun _ : PUnit.{u + 1} => n) (fun i => i)
    (fun _ => (zero_add n).symm) (Q.differential_shiftedUnitModule _ n) fun _ => rfl

/-- The map from the shifted unit to the resolution at a point given by the cycle. -/
def underUnitHom (w : AsSmall.{u + 1} (UnderUniversal k R)) :
    (StrictModels.moduleAt Q.underStructureMap
      (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) w).toDGModule ⟶
      (DGModule.Resolution.total ((Q.underCrystal L).obj w).module).toDGModule :=
  StrictModels.genHom (P := Q.underCrystal L) Q.underStructureMap Q.underStructureMap
      (M := Q.shiftedUnitModule (ClassicalPoint.universal k R) n)
      (M' := SemifreeModule.free Q.universalAlg.1.obj fun _ : PUnit.{u + 1} => n)
      (fun i => i) (fun _ => (zero_add n).symm) (Q.differential_shiftedUnitModule _ n)
      (fun _ => rfl) w ≫
    DGModulePair.cyclesHom ((Q.underCrystal L).obj w) (Q.underStructureMap.app w).hom
      (fun _ : PUnit.{u + 1} => Q.underCycle y hy w) fun _ => rfl

omit [CharZero k] in
/-- Its value at the generator lies over the pushed cycle. -/
theorem totalMap_underUnitHom (w : AsSmall.{u + 1} (UnderUniversal k R))
    (i : (StrictModels.moduleAt Q.underStructureMap
      (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) w).basis) :
    (DGModule.Resolution.totalMap ((Q.underCrystal L).obj w).module).toLinearMap
      ((Q.underUnitHom y hy w).toLinearMap ((StrictModels.moduleAt Q.underStructureMap
        (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) w).gen i).val) =
      (Q.underCycle y hy w).1.val := by
  refine (congrArg (fun x => (DGModule.Resolution.totalMap
    ((Q.underCrystal L).obj w).module).toLinearMap
      ((DGModulePair.cyclesHom ((Q.underCrystal L).obj w) (Q.underStructureMap.app w).hom
        (fun _ : PUnit.{u + 1} => Q.underCycle y hy w) fun _ => rfl).toLinearMap x))
    (StrictModels.genHom_gen (P := Q.underCrystal L) Q.underStructureMap Q.underStructureMap
      _ _ _ _ w i)).trans ?_
  exact (congrArg _ (DGModulePair.cyclesHom_gen _ _ _ _ _)).trans
    (DGModulePair.totalMap_cycleGen _)

variable {Q}

/-- **The cycle maps the section of the shifted unit to the restricted crystal.** -/
theorem exists_unitToCrystal (hQ : Q.IsResolved)
    (y : ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).X (-n))
    (hy : (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).d (-n) (-n + 1)).hom y = 0) :
    ∃ ε : Edge (Q.shiftedUnitSection n) (Q.restrictUnder.app _
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))),
      ∀ w : UnderUniversal k R,
        (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ nerve (UnderUniversal k R)) ▷ Δ[1] ≫
            sectionsAt.cylinder ε =
          snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
            (R := Q.alg.obj w.right) (Q.underUnitHom y hy (AsSmall.up.obj w)))) := by
  let K := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex (k := k) (R := R) n)
  let P := Q.underCrystal K
  let τ : StrictModels.strictFamily Q.underStructureMap
      (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) ⟶
        P ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k :=
    Functor.whiskerRight (Q.underUnitToFree ≫ StrictModels.cyclesPairs (P := P)
      Q.underStructureMap (fun w _ => Q.underCycle y hy w) (fun _ _ => rfl)
      fun g _ => Q.apply_underCycle y hy g) (SemifreePair.toTuples k)
  have hτ : ∀ w, τ.app w = SemifreeTuples.oneHom (R := (P.obj w).alg)
      (M := StrictModels.moduleAt Q.underStructureMap
        (Q.shiftedUnitModule (ClassicalPoint.universal k R) n) w)
      (N := DGModule.Resolution.total (P.obj w).module) (Q.underUnitHom y hy w) := fun w =>
    InducedCategory.hom_ext (ModuleTuple.Hom.ext rfl rfl fun _ _ => rfl)
  obtain ⟨η, hη, hη'⟩ := SemifreeTuples.exists_transformationSection τ
    (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  have hb : nerveToAsSmall (UnderUniversal k R) ≫ CoherentNerve.nerveToCoherent
      ((P ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k) ⋙ tupleConstantForms k) =
      sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1) (Q.restrictUnder.app _
          ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))) := by
    rw [sectionsAt.value_app Q.whiskerLeft_restrictUnder, value_crystalSections]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have ho := Q.value_shiftedUnitSection n
  obtain ⟨m, hm, hm'⟩ := sectionArrows.exists_lift (q := moduleFamilyProj k)
    (a := sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) (Q.shiftedUnitSection n))
    (b := sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1) (Q.restrictUnder.app _
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))))
    (𝟙 _) ((Δ[1] : SSet.{u + 1}) ◁ nerveToAsSmall (UnderUniversal k R) ≫ sectionArrows.arrow η)
    ((endIncl_naturality_assoc 0 (nerveToAsSmall (UnderUniversal k R))
      (sectionArrows.arrow η)).symm.trans
      ((congrArg (nerveToAsSmall (UnderUniversal k R) ≫ ·)
        ((sectionArrows.endIncl_zero_arrow η).trans ((reassoc_of% hη) _))).trans
          (ho.symm.trans (Category.id_comp _).symm)))
    ((endIncl_naturality_assoc 1 (nerveToAsSmall (UnderUniversal k R))
      (sectionArrows.arrow η)).symm.trans
      ((congrArg (nerveToAsSmall (UnderUniversal k R) ≫ ·)
        ((sectionArrows.endIncl_one_arrow η).trans ((reassoc_of% hη) _))).trans
          (hb.trans (Category.id_comp _).symm)))
    ((Category.assoc _ _ _).trans ((congrArg
      ((Δ[1] : SSet.{u + 1}) ◁ nerveToAsSmall (UnderUniversal k R) ≫ ·)
      ((sectionArrows.arrow_comp_proj η).trans
        (congrArg (snd _ _ ≫ ·) ((reassoc_of% hη) _)))).trans
      ((whiskerLeft_snd_assoc _ _ _).trans (congrArg (snd _ _ ≫ ·)
        (by rw [Category.id_comp, ho, shiftedUnitValues, Category.assoc]; rfl)))))
  obtain ⟨ε, hε⟩ := sectionsAt.exists_edge m hm
  refine ⟨ε, fun w => ?_⟩
  have hcyl : sectionsAt.cylinder ε = nerveToAsSmall (UnderUniversal k R) ▷ Δ[1] ≫
      sectionArrows.cylinder η := by
    show _ = _ ≫ (β_ _ _).hom ≫ sectionArrows.arrow η
    rw [BraidedCategory.braiding_naturality_left_assoc, ← hm', hε.2,
      SymmetricCategory.symmetry_assoc]
  have hpt : (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ _) ≫ nerveToAsSmall (UnderUniversal k R) =
      objPoint (AsSmall.up.obj w) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))
  rw [hcyl, ← comp_whiskerRight_assoc, hpt]
  refine (congrArg (fun g => objPoint (AsSmall.up.obj w) ▷ Δ[1] ≫ (β_ _ _).hom ≫ g) hη').trans ?_
  refine (CoherentNerve.vertex_transformationCylinder _ (AsSmall.up.obj w)).trans ?_
  refine congrArg (fun x =>
    snd _ _ ≫ SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _ x))
    (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact congrArg (tupleConstantForms k).map (hτ (AsSmall.up.obj w))

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

end

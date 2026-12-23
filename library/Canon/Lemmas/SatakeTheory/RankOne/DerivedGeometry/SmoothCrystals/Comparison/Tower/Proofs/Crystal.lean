import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Tower.CrystalMaps
import Canon.Lemmas.InfinityCat.TransformationComponents
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.ModuleArrowsPoint
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.StrictModelArrows
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.StrictModelsTransformation
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# The free module on exponents mapped to the crystal of the operators over the tower

Over a point and its thickenings the coordinate cycles give a map from the free module on
exponents to the crystal of the operators, invertible at the point.  At a thickening the
exponential map followed by it has the class of every map sending the generator to a class over
`1 ⊗ y`.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.value_crystalSections`: the values of a crystal;
* `DerivedGeometry.SmoothCrystals.PointModels.exists_exponentsToCrystal`: the map to the crystal;
* `DerivedGeometry.SmoothCrystals.PointModels.compClass_expHom_cyclesHom`: the classes agree.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open InfinityCat.Monadicity (objVertex)
open InfinityCat.sectionArrows (objPoint)

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

/-- A quasi-isomorphism of modules over one algebra gives an invertible edge of its map of
tuples. -/
theorem SemifreeTuples.isInvertibleEdge_edge_oneHom {k : Type u} [Field k] [CharZero k]
    {S : {A : CommDGAlgCat.{u} k // IsSemifree A}} {M N : SemifreeModule S.1.obj}
    {g : M.toDGModule ⟶ N.toDGModule} (hg : DGModule.quasiIsomorphisms S.1.obj g) :
    (moduleFamily k).IsInvertibleEdge (SemifreeTuples.edge (SemifreeTuples.oneHom g)) := by
  let X : SemifreeOperators S.1 := ⟨FinPtd.of 1, fun _ => M⟩
  let Y : SemifreeOperators S.1 := ⟨FinPtd.of 1, fun _ => N⟩
  let G : X ⟶ Y := ⟨ModuleTuple.unaryHom (X := X.toModuleTuple) (Y := Y.toModuleTuple) (𝟙 _)
    (𝟙 _) id (fun j => ModuleTuple.fibre_id j) fun _ => ModuleTuple.toRestrictId g, rfl⟩
  exact SemifreeTuples.isInvertibleEdge_edge (R := S) G
    (isQuasiIso_unaryHom_id (n := FinPtd.of 1) (fun _ => g) fun _ => hg)

namespace SmoothCrystals.PointModels

open _root_.DerivedGeometry.SmoothCrystals _root_.DerivedGeometry.SmoothCrystals.PointModels
open DerivedGeometry.SmoothCrystals.ClassicalPoint (TowerIndex)

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {Q : PointModels k R}

/-- **The values of the crystal of a complex** are the resolved comparison at that complex. -/
theorem value_crystalSections (hQ : Q.IsResolved)
    (L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ) :
    sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ L)) =
      nerveMap (Q.crystalAt ((CochainComplex.SemifreeResolution.functor
          (differentialOperators k R)).obj L) ⋙ DGModulePair.resolution k ⋙
            SemifreePair.toTuples k) ≫
        SemifreeTuples.toFamily k := by
  let v : (nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)) _⦋0⦌ :=
    ComposableArrows.mk₀ L
  let h := (exists_crystalTuples (Q := Q) hQ).choose
  have hh := (exists_crystalTuples (Q := Q) hQ).choose_spec.1
  rw [sectionsAt.value, sectionsAt.family, lift_whiskerLeft_assoc,
    show SSet.const ((crystalSections hQ).app (op ⦋0⦌) v) ≫
      (sectionsAt (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).ι = SSet.const v ≫ h by
      rw [SSet.const_comp, SSet.const_comp]; rfl,
    ← lift_whiskerLeft_assoc, ← MonoidalClosed.uncurry_natural_left, hh]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  let F := CochainComplex.SemifreeResolution.functor (differentialOperators k R)
  let x' : ComposableArrows (ClassicalPoint k R) d.unop.len := x
  have e : x'.prod' ((Functor.const _).obj L) ⋙ (𝟭 (ClassicalPoint k R)).prod F =
      x' ⋙ CategoryTheory.Prod.sectL _ (F.obj L) :=
    CategoryTheory.Functor.hext (fun _ => rfl) fun i j g =>
      heq_of_eq (Prod.ext rfl (F.map_id L))
  exact congrArg (fun G => (CoherentNerve.ofNerve (moduleTuples k).Obj).app d
    (G ⋙ Q.crystal ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k ⋙
      tupleConstantForms k)) e

variable {σ : Type u} [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
  [Algebra.FormallyEtale (MvPolynomial σ k) R] [Finite σ] {n : ℤ}

variable (σ) in
/-- **The coordinate cycles map the free module on exponents to the crystal of the operators over
the point and its thickenings, invertibly at the point.** -/
theorem exists_exponentsToCrystal (hQ : Q.IsResolved) (z : ClassicalPoint k R)
    (y : ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).X (-n))
    (hy : (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n)).d (-n) (-n + 1)).hom y = 0)
    (hy' : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
      (ModuleCat.of _ (differentialOperators k R))).hom).hom
        ((((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
          (operatorsComplex n)).f (-n)).hom y) = (1 : differentialOperators k R)) :
    ∃ ζ : nerve TowerIndex.{u} ⟶ sectionArrows (moduleFamilyProj k)
        (StrictModels.strictSection (Q.towerStructureMap z) (Q.exponentModule z σ n))
        (z.towerMap ≫ sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1)
          ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))),
      ζ ≫ sectionArrows.proj _ _ _ = 𝟙 _ ∧
      (∀ j, sectionArrows.cylinder (objPoint j ≫ ζ) =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
          (DGModulePair.cyclesHom ((z.towerDiagram ⋙ Q.crystalAt _).obj j)
            ((Q.towerStructureMap z).app j).hom (Q.towerCycles σ z y hy j)
            (Q.towerCycles_degree z y hy j))))) ∧
      IsInvertibleTransformation
        (sectionArrows.cylinder (objPoint (WithInitial.star : TowerIndex.{u}) ≫ ζ)) := by
  let L := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex (k := k) (R := R) n)
  let P := z.towerDiagram ⋙ Q.crystalAt L
  let τ : StrictModels.strictFamily (Q.towerStructureMap z) (Q.exponentModule z σ n) ⟶
      P ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k :=
    StrictModels.cyclesTransformation (P := P) (Q.towerStructureMap z) (Q.towerCycles σ z y hy)
      (Q.towerCycles_degree z y hy) fun g d => Q.apply_towerCycles z y hy g d
  obtain ⟨η, hη, hη'⟩ := SemifreeTuples.exists_transformationSection τ
    (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩
  have hb : CoherentNerve.nerveToCoherent
      ((P ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k) ⋙ tupleConstantForms k) =
      z.towerMap ≫ sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) := by
    rw [value_crystalSections]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  have h : ∀ j, sectionArrows.cylinder (objPoint j ≫ η) = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (DGModulePair.cyclesHom (P.obj j)
        ((Q.towerStructureMap z).app j).hom (Q.towerCycles σ z y hy j)
        (Q.towerCycles_degree z y hy j)))) := fun j => by
    refine (sectionArrows.cylinder_comp _ _).trans
      ((congrArg (fun g => objPoint j ▷ Δ[1] ≫ (β_ _ _).hom ≫ g) hη').trans
        ((CoherentNerve.vertex_transformationCylinder _ j).trans (congrArg (fun x =>
          snd _ _ ≫ SSet.yonedaEquiv.symm ((CoherentNerve.ofNerve (moduleTuples k).Obj).app _ x))
            (ComposableArrows.ext₁ rfl rfl ?_))))
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact congrArg (tupleConstantForms k).map (StrictModels.cyclesTransformation_app _ _ _ _ j)
  refine hb ▸ ⟨η, hη, h, fun p => ?_⟩
  have := quasicategory_moduleFamily k
  refine (isInvertibleEdge_iff_edge _).2 ?_
  refine cast (congrArg (moduleFamily k).IsInvertibleEdge
    (((congrArg (fun H => SSet.yonedaEquiv (lift (SSet.const p) (𝟙 Δ[1]) ≫ H)) (h _)).trans
      ((congrArg SSet.yonedaEquiv ((lift_snd_assoc _ _ _).trans (Category.id_comp _))).trans
        (Equiv.apply_symm_apply _ _))).symm)) (SemifreeTuples.isInvertibleEdge_edge_oneHom ?_)
  have e := Q.towerCycles_star z y hy (σ := σ)
  revert e
  generalize Q.towerCycles_degree z y hy (σ := σ) WithInitial.star = hv
  generalize Q.towerCycles σ z y hy WithInitial.star = v at hv ⊢
  rintro rfl
  exact quasiIsomorphisms_cyclesHom_coordinateCycle σ hQ z y hy hy' _

/-- **The classes at a thickening agree.**  The exponential map followed by the cycles has the
class of every composite sending the generator to a class over `1 ⊗ y`. -/
theorem compClass_expHom_cyclesHom [SSet.InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})]
    (hQ : Q.IsResolved) (z : ClassicalPoint k R)
    {L : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ} (y : L.X (-n))
    (hy : (L.d (-n) (-n + 1)).hom y = 0) (m : ℕ)
    {B₀ : SemifreeModule (Q.alg.obj (z.thickening (m - 1))).1.obj}
    (w : (StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
      (towerStage m)).toDGModule ⟶ B₀.toDGModule)
    (h' : B₀.toDGModule ⟶ (DGModule.Resolution.total
      ((z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage m)).module).toDGModule)
    (hwh : ∀ i, (DGModule.Resolution.totalMap
      ((z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage m)).module).toLinearMap
        (h'.toLinearMap (w.toLinearMap ((StrictModels.moduleAt (Q.towerStructureMap z)
          (Q.shiftedUnitModule z n) (towerStage m)).gen i).val)) =
      (Q.tmulCycle (z.thickening (m - 1)) y hy).1.val)
    {A B B' C : (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k}
    (hA : A.app _ ModuleArrows.point₀ = (moduleNerveMap (Q.alg.obj (z.thickening (m - 1)))).app _
      (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) (StrictModels.moduleAt
        (Q.towerStructureMap z) (Q.shiftedUnitModule z n) (towerStage m))))
    (hB : B.app _ ModuleArrows.point₀ = (moduleNerveMap (Q.alg.obj (z.thickening (m - 1)))).app _
      (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) (StrictModels.moduleAt
        (Q.towerStructureMap z) (Q.exponentModule z σ n) (towerStage m))))
    (hB' : B'.app _ ModuleArrows.point₀ = (moduleNerveMap (Q.alg.obj (z.thickening (m - 1)))).app _
      (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) B₀))
    (hC : C.app _ ModuleArrows.point₀ = (moduleNerveMap (Q.alg.obj (z.thickening (m - 1)))).app _
      (CoherentNerve.vertexOf (C := (semifreeModules _).Obj) (DGModule.Resolution.total
        ((z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage m)).module)))
    (hab : A ≫ moduleFamilyProj k = B ≫ moduleFamilyProj k)
    (hbc : B ≫ moduleFamilyProj k = C ≫ moduleFamilyProj k)
    (hab' : A ≫ moduleFamilyProj k = B' ≫ moduleFamilyProj k)
    (hbc' : B' ≫ moduleFamilyProj k = C ≫ moduleFamilyProj k)
    {a : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B}
    (ha : sectionArrows.cylinder a = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (expHom σ hQ z n m))))
    {b : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B C}
    (hb : sectionArrows.cylinder b = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom
        (DGModulePair.cyclesHom ((z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage m))
          ((Q.towerStructureMap z).app (towerStage m)).hom (Q.towerCycles σ z y hy (towerStage m))
          (Q.towerCycles_degree z y hy (towerStage m))))))
    {a' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) A B'}
    (ha' : sectionArrows.cylinder a' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom w)))
    {b' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B' C}
    (hb' : sectionArrows.cylinder b' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom h'))) :
    sectionArrows.compClass hab (HigherCat.HomotopyClass.mk a) (HigherCat.HomotopyClass.mk b) =
      sectionArrows.compClass hab' (HigherCat.HomotopyClass.mk a')
        (HigherCat.HomotopyClass.mk b') := by
  let U := StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
    (towerStage.{u} m)
  let X := (z.towerDiagram ⋙ Q.crystalAt L).obj (towerStage.{u} m)
  let h := DGModulePair.cyclesHom X ((Q.towerStructureMap z).app (towerStage m)).hom
    (Q.towerCycles σ z y hy (towerStage m)) (Q.towerCycles_degree z y hy (towerStage m))
  let t := DGModule.Resolution.totalMap X.module
  let T := (DGModule.Resolution.total X.module).toDGModule
  have hU : ∀ i, U.differential i = 0 := differential_shiftedUnit z n _
  have hd : ∀ i, ∃ c ∈ T.deg (U.degree i + 1),
      T.d c = h.toLinearMap ((expHom σ hQ z n m).toLinearMap (U.gen i).val) -
        (w ≫ h').toLinearMap (U.gen i).val := fun i => by
    obtain ⟨-, hk⟩ := DGModule.Resolution.isAcyclicSurjection_totalMap X.module
    have hcyc : ∀ f : U.toDGModule ⟶ T, T.d (f.toLinearMap (U.gen i).val) = 0 := fun f => by
      rw [← f.map_d, U.d_gen, hU]
      exact map_zero f.toLinearMap
    obtain ⟨c, hc, -, hdc⟩ := hk (U.degree i)
      ((expHom σ hQ z n m ≫ h).toLinearMap (U.gen i).val - (w ≫ h').toLinearMap (U.gen i).val)
      (sub_mem ((expHom σ hQ z n m ≫ h).map_mem (U.gen_mem i))
        ((w ≫ h').map_mem (U.gen_mem i)))
      (((map_sub t.toLinearMap _ _).trans (congrArg₂ (· - ·)
        ((congrArg (fun x => t.toLinearMap (h.toLinearMap x)) (expHom_gen hQ z n m i)).trans
          (totalMap_cyclesHom_expValue z y hy hQ m)) (hwh i))).trans (sub_self _))
      ((map_sub T.d _ _).trans (by rw [hcyc, hcyc, sub_self]))
    exact ⟨c, hc, hdc⟩
  choose c hc hdc using hd
  refine (ModuleArrows.compClass_of_edges hA hB hC hU (g' := w ≫ h') c hc
    (fun i => (hdc i).symm) hab hbc ha hb).trans ?_
  exact (ModuleArrows.compClass_of_edges hA hB' hC hU (g' := w ≫ h') (fun _ => 0)
    (fun _ => zero_mem _) (fun _ => (sub_self _).trans (map_zero _).symm) hab' hbc' ha' hb').symm

end SmoothCrystals.PointModels

end SatakeTheory.RankOne.DerivedGeometry

end

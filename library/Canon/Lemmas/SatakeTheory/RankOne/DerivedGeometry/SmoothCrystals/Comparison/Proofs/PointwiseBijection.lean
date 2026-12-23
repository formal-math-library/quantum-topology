import Canon.Lemmas.InfinityCat.Proofs.PrecompositeSections
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Proofs.TowerValues
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.ThickeningCycle
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Comparison.Unit.Proofs.TowerUnit
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# Maps out of the crystal of the operators are maps out of the shifted unit

In coordinates, composition with a map from the section of the shifted unit to the restricted
crystal of the operators, given at every point by a unit cycle, is bijective on the classes of
maps: the pointwise criterion holds at every point by its tower of thickenings.

## Main results

* `DerivedGeometry.SmoothCrystals.PointModels.isWeakEquivalence_pairsPush_operators`: the
  criterion at a point;
* `DerivedGeometry.SmoothCrystals.PointModels.bijective_comp_restrictUnder`: the bijection.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory CartesianMonoidalCategory InfinityCat
open CategoryTheory.Limits (pullback)
open InfinityCat.sectionArrows (objPoint)
open InfinityCat.Monadicity (objVertex)
open SSet.ArrowRetraction

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

open SatakeTheory.RankOne _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  _root_.DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {Q : PointModels k R} (hQ : Q.IsResolved)
  (n : ℤ)

/-- The values of the crystal of the operators. -/
abbrev operatorsValues : nerve (ClassicalPoint k R) ⟶ moduleFamily k :=
  sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
    ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))

/-- The values of the section of the shifted unit. -/
abbrev unitValues (Q : PointModels k R) (n : ℤ) :
    nerve (ClassicalPoint.UnderUniversal k R) ⟶ moduleFamily k :=
  sectionsAt.value (moduleFamilyProj k) (Q.underAlgebras ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)
    (Q.shiftedUnitSection n)

/-- The value of the crystal at a point is its resolved module there. -/
theorem operatorsValues_app (w : ClassicalPoint k R) :
    (operatorsValues hQ n).app (op ⦋0⦌) (nerveEquiv.symm w) =
      (moduleNerveMap (Q.alg.obj w)).app _ (CoherentNerve.vertexOf
        (C := (semifreeModules _).Obj) (DGModule.Resolution.total ((Q.crystalAt
          ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
            (operatorsComplex n))).obj w).module)) := by
  let P : ClassicalPoint k R ⥤ DGModulePair k :=
    Q.crystalAt ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
      (operatorsComplex n))
  let F : AsSmall.{u + 1} (ClassicalPoint k R) ⥤ (moduleTuples k).Obj :=
    (AsSmall.down ⋙ P ⋙ DGModulePair.resolution k ⋙ SemifreePair.toTuples k) ⋙
      tupleConstantForms k
  have h : operatorsValues hQ n = nerveToAsSmall (ClassicalPoint k R) ≫
      CoherentNerve.nerveToCoherent F := by
    rw [operatorsValues, value_crystalSections]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  refine (congrArg (fun f => f.app (op ⦋0⦌) (nerveEquiv.symm w)) h).trans
    ((NatTrans.comp_app_apply (nerveToAsSmall (ClassicalPoint k R)) _ _ _).trans
      ((congrArg ((CoherentNerve.nerveToCoherent F).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl : _ = objVertex (AsSmall.up.obj w))).trans
          ((CoherentNerve.nerveToCoherent_objVertex F _).trans ?_)))
  exact (CoherentNerve.mapOfEnriched_vertexOf (semifreeModulesIncl (Q.alg.obj w)) _).symm

/-- A map out of a vertex, at the point, is the value at the vertex. -/
theorem const_comp_app_point {X Y : SSet.{u + 1}} (v : X _⦋0⦌) (f : X ⟶ Y) :
    ((SSet.const v : Δ[0] ⟶ X) ≫ f).app (op ⦋0⦌) ModuleArrows.point₀ = f.app (op ⦋0⦌) v :=
  (NatTrans.comp_app_apply _ f _ _).trans (congrArg (f.app (op ⦋0⦌)) (by simp))

omit [Field k] [CharZero k] in
/-- The ends of an arrow at a point lie over one point of the base. -/
theorem proj_eq_of_arrow {E S : SSet.{u + 1}} {q : E ⟶ S} {A B : (Δ[0] : SSet.{u + 1}) ⟶ E}
    (m : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows q A B) : A ≫ q = B ≫ q := by
  have h := congrArg (ι₁ ≫ ·) (sectionArrows.cylinder_comp_proj m)
  have hm : m ≫ sectionArrows.proj q A B = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [reassoc_of% hm, ι₁_fst_assoc] at h
  exact h.symm.trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ q)
    ((sectionArrows.ι₁_cylinder m).trans (by rw [reassoc_of% hm]))))

omit [CharZero k] [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n,
    Module.Projective R (PrincipalParts k R n)] in
/-- The stages of the tower, under the universal point. -/
theorem point_towerArrowsMap (z : ClassicalPoint k R) (m : ℕ) :
    TowerSections.point m ≫ z.towerArrowsMap ≫
        nerveMap (StructuredArrow.proj z (Under.forget (ClassicalPoint.universal k R))) =
      SSet.const (nerveEquiv.symm (AsSmall.down.obj
        (z.towerToUnder.obj (AsSmall.up.obj (op m))))) :=
  SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)

variable {σ : Type u} [Finite σ] [Algebra (MvPolynomial σ k) R]
  [IsScalarTower k (MvPolynomial σ k) R] [Algebra.FormallyEtale (MvPolynomial σ k) R]
  (y : ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex n)).X (-n))
  (hy : (((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex n)).d (-n) (-n + 1)).hom y = 0)
  (hy' : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-n)
    (ModuleCat.of _ (differentialOperators k R))).hom).hom
      ((((CochainComplex.SemifreeResolution.augmentation (differentialOperators k R)).app
        (operatorsComplex n)).f (-n)).hom y) = (1 : differentialOperators k R))

omit [CharZero k] [Finite σ] [Algebra (MvPolynomial σ k) R] [IsScalarTower k (MvPolynomial σ k) R]
    [Algebra.FormallyEtale (MvPolynomial σ k) R] hy' in
/-- At a thickening the shifted unit followed by the unit cycle goes to a class over `1 ⊗ y`. -/
theorem totalMap_underUnitHom_thickeningUnitHom (z : ClassicalPoint k R) (m : ℕ)
    (i : (Q.shiftedUnitModule z n).basis) :
    (DGModule.Resolution.totalMap ((Q.underCrystal
        ((CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
          (operatorsComplex n))).obj
            (z.towerToUnder.obj (AsSmall.up.obj (op m)))).module).toLinearMap
      ((Q.underUnitHom y hy (z.towerToUnder.obj (AsSmall.up.obj (op m)))).toLinearMap
        ((Q.thickeningUnitHom z n (AsSmall.up.obj (op m))).toLinearMap
          ((StrictModels.moduleAt (Q.towerStructureMap z) (Q.shiftedUnitModule z n)
            (towerStage m)).gen i).val)) =
      (Q.tmulCycle (z.thickening (m - 1)) y hy).1.val := by
  let w : AsSmall.{u + 1} (ClassicalPoint.UnderUniversal k R) :=
    z.towerToUnder.obj (AsSmall.up.obj (op m))
  let L := (CochainComplex.SemifreeResolution.functor (differentialOperators k R)).obj
    (operatorsComplex (k := k) (R := R) n)
  let t := DGModule.Resolution.totalMap ((Q.underCrystal L).obj w).module
  have h₁ := Q.thickeningUnitHom_gen z n (AsSmall.up.obj (op m)) i
  have h₂ := Q.totalMap_underUnitHom y hy w i
  refine (congrArg (fun x => t.toLinearMap ((Q.underUnitHom y hy w).toLinearMap x)) h₁).trans ?_
  exact h₂.trans (Q.underCycle_thickening y hy z m)

variable (σ) in
/-- At a thickening the exponential map followed by the cycles, and the shifted unit followed by
the unit cycle, give one class. -/
theorem compClass_towerArrows (z : ClassicalPoint k R) (m : ℕ)
    [SSet.InnerFibration (moduleFamilyProj k)]
    [SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1})]
    {C B' : (Δ[0] : SSet.{u + 1}) ⟶ moduleFamily k}
    (hB' : B' = (TowerSections.point m ≫ z.towerArrowsMap ≫
      nerveMap (StructuredArrow.proj z (Under.forget (ClassicalPoint.universal k R)))) ≫
        unitValues Q n)
    (hC : C = (TowerSections.point m ≫ z.towerArrowsMap ≫
      nerveMap (StructuredArrow.proj z (Under.forget (ClassicalPoint.universal k R)))) ≫
        nerveMap (Under.forget (ClassicalPoint.universal k R)) ≫ operatorsValues hQ n)
    (hab : (objPoint (towerStage.{u} m) ≫ StrictModels.strictSection (Q.towerStructureMap z)
        (Q.shiftedUnitModule z n)) ≫ moduleFamilyProj k =
      (objPoint (towerStage.{u} m) ≫ StrictModels.strictSection (Q.towerStructureMap z)
        (Q.exponentModule z σ n)) ≫ moduleFamilyProj k)
    (hab' : (objPoint (towerStage.{u} m) ≫ StrictModels.strictSection (Q.towerStructureMap z)
        (Q.shiftedUnitModule z n)) ≫ moduleFamilyProj k = B' ≫ moduleFamilyProj k)
    {b : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k)
      (objPoint (towerStage.{u} m) ≫ StrictModels.strictSection (Q.towerStructureMap z)
        (Q.exponentModule z σ n)) C}
    (hb : sectionArrows.cylinder b = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (DGModulePair.cyclesHom
        ((z.towerDiagram ⋙ Q.crystalAt _).obj (towerStage m))
        ((Q.towerStructureMap z).app (towerStage m)).hom (Q.towerCycles σ z y hy (towerStage m))
        (Q.towerCycles_degree z y hy (towerStage m))))))
    {a' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k)
      (objPoint (towerStage.{u} m) ≫ StrictModels.strictSection (Q.towerStructureMap z)
        (Q.shiftedUnitModule z n)) B'}
    (ha' : sectionArrows.cylinder a' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (R := Q.alg.obj (z.thickening (m - 1)))
        (Q.thickeningUnitHom z n (AsSmall.up.obj (op m))))))
    {b' : (Δ[0] : SSet.{u + 1}) ⟶ sectionArrows (moduleFamilyProj k) B' C}
    (hb' : sectionArrows.cylinder b' = snd _ _ ≫ SSet.yonedaEquiv.symm
      (SemifreeTuples.edge (SemifreeTuples.oneHom (R := Q.alg.obj (z.thickening (m - 1)))
        (Q.underUnitHom y hy (z.towerToUnder.obj (AsSmall.up.obj (op m))))))) :
    sectionArrows.compClass hab (HigherCat.HomotopyClass.mk (StrictModels.mapArrow
          (φ := Q.towerStructureMap z) (i := towerStage.{u} m) (Q.exponentModule z σ n)
          (expHom σ hQ z n m)))
        (HigherCat.HomotopyClass.mk b) =
      sectionArrows.compClass hab' (HigherCat.HomotopyClass.mk a')
        (HigherCat.HomotopyClass.mk b') := by
  subst hB' hC
  refine compClass_expHom_cyclesHom hQ z y hy m
    (Q.thickeningUnitHom z n (AsSmall.up.obj (op m)))
    (Q.underUnitHom y hy (z.towerToUnder.obj (AsSmall.up.obj (op m)))) (fun i => ?_)
    ((const_comp_app_point _ _).trans
      (StrictModels.strictSection_app_objVertex (Q.towerStructureMap z) _ (towerStage m)))
    ((const_comp_app_point _ _).trans
      (StrictModels.strictSection_app_objVertex (Q.towerStructureMap z) _ (towerStage m)))
    ?_ ?_ hab (proj_eq_of_arrow b) hab' (proj_eq_of_arrow b')
    (StrictModels.cylinder_mapArrow (φ := Q.towerStructureMap z) (i := towerStage.{u} m) _ _)
    hb ha' hb'
  · exact totalMap_underUnitHom_thickeningUnitHom n y hy z m i
  · refine (congrArg (fun f => (f ≫ unitValues Q n).app (op ⦋0⦌) ModuleArrows.point₀)
      (point_towerArrowsMap z m)).trans ((const_comp_app_point _ _).trans ?_)
    refine (congrArg (fun f : nerve (ClassicalPoint.UnderUniversal k R) ⟶ moduleFamily k =>
      f.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.down.obj
        (z.towerToUnder.obj (AsSmall.up.obj (op m))))))
      (Q.value_shiftedUnitSection n)).trans ?_
    refine (NatTrans.comp_app_apply _ _ _ _).trans ?_
    exact (congrArg _ (ComposableArrows.ext₀ rfl :
        _ = objVertex (z.towerToUnder.obj (AsSmall.up.obj (op m))))).trans
      (StrictModels.strictSection_app_objVertex Q.underStructureMap _ _)
  · refine (congrArg (fun f => (f ≫ nerveMap (Under.forget (ClassicalPoint.universal k R)) ≫
      operatorsValues hQ n).app (op ⦋0⦌) ModuleArrows.point₀) (point_towerArrowsMap z m)).trans
        ((const_comp_app_point _ _).trans ((NatTrans.comp_app_apply _ _ _ _).trans ?_))
    exact (congrArg _ (ComposableArrows.ext₀ rfl :
        _ = nerveEquiv.symm (z.towerDiagram.obj (towerStage m)))).trans (operatorsValues_app _ _ _)

include σ hy' in
/-- **The pointwise criterion at a point, by its tower of thickenings.** -/
theorem isWeakEquivalence_pairsPush_operators (z : ClassicalPoint k R) (b : Q.sections _⦋0⦌)
    (εs : nerve (ClassicalPoint.UnderUniversal k R) ⟶ sectionArrows (moduleFamilyProj k)
      (unitValues Q n)
      (nerveMap (Under.forget (ClassicalPoint.universal k R)) ≫ operatorsValues hQ n))
    (hεs : εs ≫ sectionArrows.proj _ _ _ = 𝟙 _)
    (hεw : ∀ w : ClassicalPoint.UnderUniversal k R,
      (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ _) ▷ Δ[1] ≫ sectionArrows.cylinder εs =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
          (R := Q.alg.obj w.right) (Q.underUnitHom y hy (AsSmall.up.obj w)))))
    (c : pullback (sectionArrows.proj (moduleFamilyProj k) (operatorsValues hQ n)
        (sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) b)) (nerveMap (Under.forget (ClassicalPoint.universal k R))) ⟶
      sectionArrows (moduleFamilyProj k) (unitValues Q n)
        (nerveMap (Under.forget (ClassicalPoint.universal k R)) ≫
          sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
            (NFin.pt.{u + 1} 1) b))
    (hc : c ≫ sectionArrows.proj _ _ _ = Limits.pullback.snd _ _)
    (hcε : sectionArrows.IsComposite (Limits.pullback.snd _ _ ≫ εs)
      (sectionArrows.restrictPairs (operatorsValues hQ n)
        (sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
          (NFin.pt.{u + 1} 1) b) (nerveMap (Under.forget (ClassicalPoint.universal k R)))) c) :
    HigherCat.IsWeakEquivalence (pairsPush c hc (outArrows (SSet.const (nerveEquiv.symm z) :
      Δ[0] ⟶ nerve (ClassicalPoint k R)))) := by
  have : SSet.Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have : SSet.Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin _
  have := innerFibration_moduleFamilyProj k
  let j := nerveMap (Under.forget (ClassicalPoint.universal k R))
  let bv := sectionsAt.value (moduleFamilyProj k) (Q.pointAlgebras ▷ NFin.{u + 1})
    (NFin.pt.{u + 1} 1) b
  have ha : operatorsValues hQ n ≫ moduleFamilyProj k = bv ≫ moduleFamilyProj k :=
    (sectionsAt.value_comp _).trans (sectionsAt.value_comp b).symm
  have hoa : unitValues Q n ≫ moduleFamilyProj k = j ≫ operatorsValues hQ n ≫ moduleFamilyProj k :=
    by
    rw [unitValues, operatorsValues, sectionsAt.value_comp, sectionsAt.value_comp, base_sections,
      sectionsAt.base, lift_whiskerRight, Category.id_comp, comp_lift, SSet.comp_const]
  have hp : SSet.leftFibrations (sectionArrows.proj (moduleFamilyProj k) (unitValues Q n)
      (j ≫ bv)) :=
    sectionArrows.leftFibrations_proj_of_source
      (hoa.trans ((congrArg (j ≫ ·) ha).trans (Category.assoc _ _ _).symm))
      (sectionsAt.isCoCartesianEdge_value _)
  refine (mapOver.isWeakEquivalence_precomp_iso
    (structuredArrowPairsIso.{u, u + 1} z (Under.forget (ClassicalPoint.universal k R)))
    (structuredArrowToPairs_snd.{u, u + 1} z (Under.forget (ClassicalPoint.universal k R)))
      _).of_comp_right ?_
  obtain ⟨M, η, hη, hη'⟩ := Q.exists_invertible_towerSection z b
  obtain ⟨ζ, hζ, hζc, hζ₀⟩ := exists_exponentsToCrystal σ hQ z y hy hy'
  obtain ⟨eO, heO, heO', heOc⟩ := Q.exists_towerUnitArrows z n
  obtain ⟨μ, hμ, hμ', hμw⟩ := StrictModels.exists_comparison_atPoint (Q.towerStructureMap z)
    (Q.exponentModule z σ n) M
  obtain ⟨μ₁, hμ₁, hμ₁', hμ₁w⟩ := StrictModels.exists_comparison_atPoint (Q.towerStructureMap z)
    (Q.shiftedUnitModule z n) M
  have := StrictModels.kanComplex_valueDiagram (Q.towerStructureMap z) (Q.exponentModule z σ n) M
  have := StrictModels.kanComplex_valueDiagram (Q.towerStructureMap z) (Q.shiftedUnitModule z n) M
  have : ∀ i : ℕ, SSet.KanComplex (∏ᶜ fun _ : Fin (exponentCount σ i) => Q.pointValues z n M) :=
    fun i => Q.kanComplex_pi_pointValues z n M _
  have hs : ∀ N N' : SemifreeModule (Q.alg.obj z).1.obj,
      StrictModels.strictSection (Q.towerStructureMap z) N ≫ moduleFamilyProj k =
        StrictModels.strictSection (Q.towerStructureMap z) N' ≫ moduleFamilyProj k :=
    StrictModels.strictSection_proj_eq (Q.towerStructureMap z)
  refine isWeakEquivalence_pairsPush_structuredArrow_models.{u, u + 1}
    (C := ClassicalPoint k R) (U := ClassicalPoint.UnderUniversal k R)
    (J := ClassicalPoint.TowerIndex.{u})
    ha hoa hp εs hεs c hc hcε z z.towerArrowsMap
    (z.isWeakEquivalence_precomp_towerArrowsMap _ hp) WithInitial.incl WithInitial.star
    (fun m => WithInitial.starInitial.to _) z.towerOutArrows z.towerMap
    z.towerOutArrows_hom z.nerveMap_incl_towerOutArrows
    (z.isWeakEquivalence_precomp_towerOutArrows
      (sectionArrows.leftFibrations_proj_of_source ha (sectionsAt.isCoCartesianEdge_value _)))
    (f := StrictModels.strictSection (Q.towerStructureMap z) (Q.exponentModule z σ n))
    (s₁ := StrictModels.strictSection (Q.towerStructureMap z) (Q.shiftedUnitModule z n))
    (sM := StrictModels.strictSection (Q.towerStructureMap z) M)
    ((Q.strictSection_tower_proj z _).trans
      (congrArg (z.towerMap ≫ ·) ((sectionsAt.value_comp _).trans Q.base_sections).symm))
    (hs _ _) (hs _ _) (StrictModels.isCoCartesianEdge_strictSection _ _)
    (StrictModels.isCoCartesianEdge_strictSection _ _) ζ hζ hζ₀ η hη hη' eO heO heO'
    μ hμ (hμw _) μ₁ hμ₁ (fun m => hμ₁w _)
    (fun m => StrictModels.mapArrow (φ := Q.towerStructureMap z) (i := towerStage.{u} m)
      (Q.exponentModule z σ n) (expHom σ hQ z n m))
    (fun m => StrictModels.precompValues (φ := Q.towerStructureMap z) (i := towerStage.{u} m)
      (Q.exponentModule z σ n) M (expHom σ hQ z n m))
    (fun m => StrictModels.compClass_mapArrow _ _ _ hμ hμ' hμ₁ hμ₁' _) ?_
    (A := fun i => ∏ᶜ fun _ : Fin (exponentCount σ i) => Q.pointValues z n M)
    (fun i => Q.towerTheta z σ n M i) ?_
    (Q.isWeakEquivalence_pi_freeValues z σ n M hQ (fun m d => monomialCycle σ hQ z m d.1)
      (fun m d => monomialCycle_mem hQ z m d.1) (fun m d => d_monomialCycle hQ z m d.1)
      (fun m d => aug_monomialCycle hQ z m d.1) (fun m => expHom σ hQ z n (m + 1))
      (fun m => expHom_gen hQ z n (m + 1) PUnit.unit)
      (fun m => StrictModels.precompValues (φ := Q.towerStructureMap z) (i := towerStage.{u} m)
        (Q.exponentModule z σ n) M (expHom σ hQ z n m)) fun _ _ _ => rfl)
  · intro m
    exact compClass_towerArrows hQ n σ y hy z m rfl rfl _ _
      ((sectionArrows.cylinder_sectionAt _ _ _ _).trans
        ((sectionArrows.cylinder_comp _ _).symm.trans (hζc (towerStage m))))
      ((sectionArrows.cylinder_sectionAt _ _ _ _).trans (heOc m))
      ((sectionArrows.cylinder_sectionAt _ _ _ _).trans
        ((congrArg (fun w => w ▷ Δ[1] ≫ sectionArrows.cylinder εs) (point_towerArrowsMap z m)).trans
          (hεw _)))
  · exact fun m => Q.isWeakEquivalence_pi_towerTheta z σ n M hQ m

include σ hy' in
/-- **Composition with the map of the unit cycle is bijective on the classes of maps out of the
crystal of the operators.** -/
theorem bijective_comp_restrictUnder
    (ε : Edge (Q.shiftedUnitSection n) (Q.restrictUnder.app _
      ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n)))))
    (hε : ∀ w : ClassicalPoint.UnderUniversal k R,
      (SSet.const (nerveEquiv.symm w) : Δ[0] ⟶ _) ▷ Δ[1] ≫ sectionsAt.cylinder ε =
        snd _ _ ≫ SSet.yonedaEquiv.symm (SemifreeTuples.edge (SemifreeTuples.oneHom
          (R := Q.alg.obj w.right) (Q.underUnitHom y hy (AsSmall.up.obj w)))))
    (b : Q.sections _⦋0⦌) :
    Function.Bijective (fun g : Truncated.HomotopyCategory.mk (V := (truncation 2).obj Q.sections)
        ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ (operatorsComplex n))) ⟶
          Truncated.HomotopyCategory.mk b =>
      Truncated.HomotopyCategory.homMk ε.toTruncated ≫
        (Truncated.mapHomotopyCategory ((truncation 2).map Q.restrictUnder)).map g) := by
  have hq := innerFibration_moduleFamilyProj k
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k)
      (Q.pointAlgebras ▷ NFin.{u + 1})) := innerFibration_familiesProj hq
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k)
      (Q.underAlgebras ▷ NFin.{u + 1})) := innerFibration_familiesProj hq
  obtain ⟨εs, c, hc, hεs, hεs', hcε, hbij⟩ :=
    sectionsAt.exists_precomposite_sections (b := b) Q.whiskerLeft_restrictUnder ε
  refine hbij fun v => ?_
  obtain ⟨z, rfl⟩ := nerveEquiv.symm.surjective v
  refine isWeakEquivalence_pairsPush_operators (σ := σ) hQ n y hy hy' z b εs hεs
    (fun w => ?_) c hc hcε
  rw [hεs']
  exact hε w

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.PointModels

end

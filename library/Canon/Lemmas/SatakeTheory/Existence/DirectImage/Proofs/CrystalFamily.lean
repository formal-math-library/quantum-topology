import Canon.Lemmas.DerivedGeometry.IndProper.ProperScheme
import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CrystalComplexes
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.CrystalLocalisation

/-!
# Crystals on functors of points as complexes of D-modules

The crystals on smooth separated schemes of finite type, on the de Rham prestacks of their functors
of points, are seen at the points in reductions, and there complexes of D-modules give a family.  So
one family of modules compares complexes of D-modules with crystals, along all maps of schemes.

## Main results

* `SatakeTheory.exists_isFamilyComparison_of_reductionPoints`: comparisons from families at points.
* `SatakeTheory.exists_isFamilyComparison_schemeDeRham`: the comparison.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.MarkedPair InfinityCat.RelativeLocalization
  CobordismGeneral.Localisation AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory

open SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] smooth_hom isSeparated_hom

variable {G : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  {j : ReductionPoint.diagram (smoothSeparatedFiniteType k).ι ⟶ G ⋙ Prestack.dgPointsFunctor k}

/-- A family extending the crystals at points in reductions localises the complexes of D-modules
on each scheme. -/
theorem exists_isLocalizationAt_of_reductionPoints
    (hj : j ≫ dgPointsAlgebras G = reductionPairs.resolvedAlgebras k _)
    (hres : ∀ X, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}) (j.app X)))
    {Φ : (familyPairs DModuleTuple.proj G : SSet.{u + 1}) ⟶ moduleFamily k}
    {Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.QCohTensor (G.obj X)}
    (hΦ : IsFamilyOver DModuleTuple.proj G Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
      (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X)),
      s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
      l ≫ (QCoh (G.obj X)).ι = s ≫ Λ X ∧
      IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) l := by
  have hM := isCoCartesianFibration_moduleFamilyProj (k := k)
  have := quasicategory_dgAlgebra k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have := hM.1
  let P := smoothSeparatedFiniteType k
  have hloc := SmoothCrystalsLight.isLocalizationAt_crystalPointSections X X.property
  obtain ⟨s, hs⟩ : ∃ s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶
      (dModuleOver X).toSSet, s ≫ (operatorFibre (DModuleTuple.proj (P := P)) X).ι =
        nerveMap (DModuleTuple.single X) :=
    have h : nerveMap (DModuleTuple.single X) ≫ operatorToBase (DModuleTuple.proj.{u} (P := P)) =
        SSet.const (nerveEquiv.symm (op X)) := by
      ext d σ
      exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
    ⟨Subcomplex.lift _ (range_le_fibre _ _ _ h), Subcomplex.lift_ι _ _⟩
  have hsp : (s ≫ Λ X) ≫ qcohProj (G.obj X) = SSet.const (NFin.pt 1) := by
    refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (hΦ.proj X)).trans ?_)
    rw [reassoc_of% hs]
    ext d σ
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  let l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (G.obj X) :=
    Subcomplex.lift (s ≫ Λ X) (range_le_fibre _ _ _ hsp)
  refine ⟨s, l, hs, Subcomplex.lift_ι _ _, ?_⟩
  let v : nerve (ReductionPoint X.obj) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k
  let gQ : (dgPoints (G.obj X) : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      DGAlgebra k ⊗ NFin.{u + 1} := dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}
  let t : nerve (ReductionPoint X.obj) ⟶ (dgPoints (G.obj X) : SSet.{u + 1}) := j.app X
  have ha : t ▷ NFin.{u + 1} ≫ gQ = v ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (NatTrans.congr_app hj X))
  let Γ := coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})
  have hΓ : IsCoCartesianFibration Γ := hM.isCoCartesianFibration_familiesProj
  have hΓQ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) :=
    hM.isCoCartesianFibration_familiesProj
  have : InnerFibration Γ := hΓ.1
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) := hΓQ.1
  have : Quasicategory (coCartesianSections (moduleFamilyProj k) (v ▷ NFin.{u + 1}) :
      SSet.{u + 1}) := quasicategory_of_innerFibration Γ
  have hR : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha) :=
    (hres X).comp (isEquivalence_homOfLE_of_eq ha _)
  have hRo := hR.isEquivalenceOver hΓQ hΓ (coCartesianSectionsRestrictTo_proj t ha)
  obtain ⟨φ, hφ, hφf⟩ := exists_isIso_sectionsAt_of_isPullback
    (isPullback_moduleOneProj (k := k)) hM (fst (nerve (ReductionPoint X.obj)) Δ[0] ≫ v)
    (stdSimplex.obj₀Equiv.symm 0) (v ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) (by
      rw [baseAt_fst, baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
        SSet.comp_const])
  let n := SmoothCrystalsLight.crystalPointSections X ≫ φ
  have hq : InnerFibration (moduleOneProj k) :=
    (hM.of_isPullback isPullback_moduleOneProj).1
  have := quasicategory_sectionsOver hq v
  have hn : IsLocalizationAt (nerveEdges ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))) n :=
    isLocalizationAt_comp_of_isEquivalence hloc (isEquivalence_of_isIso φ)
  have hnf : familyOf (n ≫ (MarkedPair.sectionsAt (moduleFamilyProj k) (v ▷ NFin.{u + 1})
      (NFin.pt.{u + 1} 1)).ι) = nerveProdMap _ _ ≫ ReductionPoint.crystalFamily X := by
    refine Eq.trans ?_ (SmoothCrystalsLight.crystalPointSections_sectionFamily X)
    refine Eq.trans ?_ (congrArg (nerve (ReductionPoint X.obj) ◁
      SmoothCrystalsLight.crystalPointSections X ≫ ·) hφf)
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalClosed.uncurry_natural_left]
    rfl
  have hfm : AreNaturallyEquivalentOver Γ
      ((s ≫ Λ X) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha)
      (n ≫ (MarkedPair.sectionsAt (moduleFamilyProj k) (v ▷ NFin.{u + 1})
        (NFin.pt.{u + 1} 1)).ι) := by
    refine areNaturallyEquivalentOver_of_familyOf ?_ ?_
    · exact ((Category.assoc _ _ _).trans ((congrArg ((s ≫ Λ X) ≫ ·) hRo.1).trans hsp)).trans
        ((Category.assoc _ _ _).trans ((congrArg (n ≫ ·) (fibre_ι_comp _ _)).trans
          (SSet.comp_const _ _))).symm
    have e : familyOf ((s ≫ Λ X) ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha) =
        nerve (ReductionPoint X.obj) ◁ s ≫
          pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫ pairsMap j ≫ Φ := by
      refine (familyOf_restrictTo t ha (s ≫ Λ X)).trans ?_
      have e₁ : familyOf (q := moduleFamilyProj k) (g := gQ) (s ≫ Λ X) =
          (dgPoints (G.obj X) : SSet.{u + 1}) ◁ s ≫ pairsOver DModuleTuple.proj G X ≫ Φ := by
        rw [← hΦ.restrict X, ← MonoidalClosed.uncurry_natural_left]
        exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)
      rw [e₁, ← whisker_exchange_assoc]
      exact congrArg (nerve (ReductionPoint X.obj) ◁ s ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ)
          (pairsAt_pairsMap DModuleTuple.proj j X).symm).trans (Category.assoc _ _ _)))
    refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) e hnf).mpr ?_
    exact CatTransfer.areNaturallyEquivalentOver_trans hM
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ he)) (by
        rw [crystalPairs_single X s hs]
        have := hM.1
        exact CatTransfer.areNaturallyEquivalentOver_rfl _)
  exact isLocalizationAt_fibre_of_isEquivalenceOver hRo hsp hfm (Subcomplex.lift_ι _ _) rfl hn

/-- **Comparisons of D-modules from points in reductions**, where restriction to these is an
equivalence. -/
theorem exists_isFamilyComparison_of_reductionPoints
    (hj : j ≫ dgPointsAlgebras G = reductionPairs.resolvedAlgebras k _)
    (hres : ∀ X, InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}) (j.app X))) :
    ∃ (Φ : (familyPairs DModuleTuple.proj G : SSet.{u + 1}) ⟶ moduleFamily k)
      (Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.QCohTensor (G.obj X)),
      IsFamilyComparison DModuleTuple.proj G (DModuleTuple.quasiIso _) Φ Λ ∧
        AreNaturallyEquivalentOver (moduleFamilyProj k) (pairsMap j ≫ Φ)
          (reductionPairs.family (smoothSeparatedFiniteType k)) := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyOver_of_restrict j
    (isCoCartesianFibration_moduleFamilyProj k) hres
    (Φ' := reductionPairs.family (smoothSeparatedFiniteType k))
    { comp := by
        rw [reductionPairs.family_proj, hj, Category.id_comp, pairsBase, Category.comp_id,
          reductionPairs.desc_resolvedAlgebras]
      edge := fun e he =>
        reductionPairs.isCoCartesianEdge_family _ e (isStronglyCocartesian_of_degenerate _ _ he) }
    (reductionPairs.isCoCartesianEdge_family _)
  refine ⟨Φ, Λ, ⟨hΦ, fun X => ?_⟩, he⟩
  obtain ⟨s, l, hs, hlι, hl⟩ := exists_isLocalizationAt_of_reductionPoints hj hres hΦ he X
  exact isLocalization_of_isFamilyOver_dModuleTuple (fun _ h => h.1) hΦ X hs hlι
    (inverseImage_fromKFlat_qcQuasiIso X.obj ▸ hl)

end SatakeTheory

namespace LanglandsTheory.CrystalPoint

variable {k : Type u} [Field k] [CharZero k]

/-- Maps of points agree when their ends, their maps of algebras and their maps of points do. -/
private theorem map_heq {X : ClassicalPrestack k} {z w z' w' : CrystalPoint X} {f : z ⟶ w}
    {g : z' ⟶ w'} (hz : z = z') (hw : w = w') (ha : f.alg ≍ g.alg) (hp : f.pt ≍ g.pt) : f ≍ g := by
  subst hz hw
  exact heq_of_eq (Hom.ext (eq_of_heq ha) (eq_of_heq hp))

/-- Functors to points agree when their algebras and their points of the prestack do. -/
private theorem functor_ext {A : Type (u + 1)} [Category.{u} A] {X : ClassicalPrestack k}
    {F G : A ⥤ CrystalPoint X} (ha : F ⋙ toAlgebra X = G ⋙ toAlgebra X)
    (hp : F ⋙ toPoint X = G ⋙ toPoint X) : F = G := by
  have h : ∀ a, F.obj a = G.obj a := fun a => by
    have h₁ : (F.obj a).alg = (G.obj a).alg := CategoryTheory.Functor.congr_obj ha a
    have h₂ : (F.obj a).pt = (G.obj a).pt := CategoryTheory.Functor.congr_obj hp a
    generalize F.obj a = z at h₁ h₂
    generalize G.obj a = w at h₁ h₂
    obtain ⟨_, _, _⟩ := z
    obtain ⟨_, _, _⟩ := w
    obtain rfl := h₁
    obtain rfl := h₂
    rfl
  exact CategoryTheory.Functor.hext h fun a b f => map_heq (h a) (h b)
    (CategoryTheory.Functor.hcongr_hom ha f) (CategoryTheory.Functor.hcongr_hom hp f)

/-- Points in reductions along a map of schemes are points of the prestacks along it. -/
theorem map_ofReductionPoint {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    ReductionPoint.map f ⋙ ofReductionPoint Y = ofReductionPoint X ⋙
      mapPoints (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)) :=
  functor_ext (Eq.trans (b := ReductionPoint.forget X) rfl rfl)
    (ReductionPoint.map_toSchemePoint f)

/-- The nerves of a commutative square of functors. -/
private theorem nerveMap_comp_nerveMap {A B C D : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} C] [Category.{u} D] {F : A ⥤ B} {G : B ⥤ D} {F' : A ⥤ C} {G' : C ⥤ D}
    (h : F ⋙ G = F' ⋙ G') : nerveMap F ≫ nerveMap G = nerveMap F' ≫ nerveMap G' :=
  congrArg nerveMap h

/-- The dg points of points in reductions are natural in the scheme. -/
theorem finiteTypePoints_natural {X Y : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y) :
    nerveMap (ReductionPoint.map f) ≫ finiteTypePoints Y =
      finiteTypePoints X ≫ Prestack.dgPointsMap ((Prestack.schemeDeRham k).map f) := by
  change _ = finiteTypePoints X ≫ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
    (ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)))
  rw [finiteTypePoints, finiteTypePoints, Category.assoc, toDgPoints_mapPoints, ← Category.assoc,
    ← Category.assoc]
  exact congrArg (· ≫ toDgPoints (schemePrestack Y))
    (nerveMap_comp_nerveMap (map_ofReductionPoint f))

/-- The points in reductions as dg points of the de Rham prestacks, naturally in the scheme. -/
def finiteTypePointsFamily {C : Type (u + 1)} [Category.{u} C]
    (H : C ⥤ Over (Spec (CommRingCat.of k))) :
    ReductionPoint.diagram H ⟶ (H ⋙ Prestack.schemeDeRham k) ⋙ Prestack.dgPointsFunctor k where
  app c := finiteTypePoints (H.obj c)
  naturality _ _ f := finiteTypePoints_natural (H.map f)

/-- Their algebras are the resolved algebras. -/
theorem finiteTypePointsFamily_algebras {C : Type (u + 1)} [Category.{u} C]
    (H : C ⥤ Over (Spec (CommRingCat.of k))) :
    finiteTypePointsFamily H ≫ dgPointsAlgebras (H ⋙ Prestack.schemeDeRham k) =
      SatakeTheory.SmoothCrystalsLight.reductionPairs.resolvedAlgebras k H :=
  NatTrans.ext (funext fun c => finiteTypePoints_algebra (H.obj c))

end LanglandsTheory.CrystalPoint

namespace SatakeTheory

variable (k : Type u) [Field k] [CharZero k]

attribute [local instance] smooth_hom isSeparated_hom

/-- **Crystals compare with D-modules** on smooth separated schemes of finite type, along all maps
of schemes, on the de Rham prestacks of the functors of points. -/
theorem exists_isFamilyComparison_schemeDeRham :
    let G := (smoothSeparatedFiniteType k).ι ⋙ Prestack.schemeDeRham k
    ∃ (Φ : (familyPairs DModuleTuple.proj G : SSet.{u + 1}) ⟶ moduleFamily k)
      (Λ : ∀ X, (dModuleOver X).toSSet ⟶ Prestack.QCohTensor (G.obj X)),
      IsFamilyComparison DModuleTuple.proj G (DModuleTuple.quasiIso _) Φ Λ ∧
        AreNaturallyEquivalentOver (moduleFamilyProj k)
          (pairsMap (LanglandsTheory.CrystalPoint.finiteTypePointsFamily
            (smoothSeparatedFiniteType k).ι) ≫ Φ)
          (SmoothCrystalsLight.reductionPairs.family (smoothSeparatedFiniteType k)) :=
  exists_isFamilyComparison_of_reductionPoints
    (LanglandsTheory.CrystalPoint.finiteTypePointsFamily_algebras _) fun X =>
      LanglandsTheory.CrystalPoint.isEquivalence_restrict_ofReductionPoint X.obj
        (isEquivalence_toAnimated k)

end SatakeTheory

end

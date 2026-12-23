import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.TupleLocalization
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.Proofs.CrystalFamily
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Proofs.AssemblyLocalization
import Canon.Lemmas.SatakeTheory.RankOne.IndProper.Proofs.CrystalPairs
import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Proofs.CrystalPointsLocalisation

/-!
# Crystals as localisations of complexes of D-modules

The family of crystals at points in reductions extends to all dg points of the derived stacks of
smooth separated schemes of finite type. On one scheme restriction to its classical points is an
equivalence of sections, and there the crystals of K-flat complexes are a localisation at
quasi-isomorphisms; so the extended family localises complexes of D-modules. Only crystals enter:
no comparison of quasi-coherent sheaves is needed.

## Main results

* `SatakeTheory.exists_crystalComparison_localization`: crystals with their localisations.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex InfinityCat.MarkedPair InfinityCat.RelativeLocalization
  CobordismGeneral.Localisation AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.RankOne

open SatakeTheory.RankOne.SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- A map into one family restricts to a localisation over a vertex if an equivalence over the
base carries it to one that does, up to equivalence. -/
theorem isLocalizationAt_fibre_of_isEquivalenceOver {A Γ Γ' Z : SSet.{u}} {p : Γ ⟶ Z}
    {r : Γ' ⟶ Z} [Quasicategory A] [InnerFibration p] [InnerFibration r] {R : Γ ⟶ Γ'}
    (hR : IsEquivalenceOver p r R) {s : Z _⦋0⦌} {f : A ⟶ Γ} {g : A ⟶ Γ'}
    (hf : f ≫ p = SSet.const s) (h : AreNaturallyEquivalentOver r (f ≫ R) g)
    {S : A _⦋1⦌ → Prop} {l : A ⟶ (fibre p s : SSet.{u})} (hl : l ≫ (fibre p s).ι = f)
    {n : A ⟶ (fibre r s : SSet.{u})} (hn : n ≫ (fibre r s).ι = g)
    (hloc : IsLocalizationAt S n) :
    IsLocalizationAt S l := by
  let e := InfinityCat.fibreMap R hR.1 s
  have he : InfinityCat.IsEquivalence e := hR.isEquivalence_fibreMap s
  have hab : AreNaturallyEquivalent (l ≫ e) n := by
    obtain ⟨H, h₀, h₁, hHp, hH⟩ := h.exists_invertibleTransformation
    refine areNaturallyEquivalent_fibre (q := r) H ?_ ?_ ?_ hH
    · rw [h₀, Category.assoc, Straightening.fibreMap_ι, reassoc_of% hl]
    · rw [h₁, hn]
    · rw [hHp, Category.assoc, hR.1, hf, SSet.comp_const]
  obtain ⟨hQ, hQ', e', he₁, he₂⟩ := id he
  have : Quasicategory (fibre r s : SSet.{u}) := hQ'
  have : Quasicategory (fibre p s : SSet.{u}) := hQ
  have hla := isLocalizationAt_of_natEquiv inferInstance inferInstance hloc
    (natEquiv_of_areNaturallyEquivalent hab.symm)
  have he' : InfinityCat.IsEquivalence e' := ⟨hQ', hQ, e, he₂.symm, he₁.symm⟩
  refine isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hla he') (natEquiv_of_areNaturallyEquivalent ?_)
  simpa only [Category.assoc, Category.comp_id] using (he₁.comp_left l).symm

/-- The family of the restriction of a map into sections is the restricted family. -/
theorem familyOf_restrictTo {B Q T X Y Z : SSet.{u}} {q : X ⟶ B} {g : Q ⊗ Z ⟶ B}
    {g₁ : T ⊗ Z ⟶ B}
    (a : T ⟶ Q) (h : a ▷ Z ≫ g = g₁) (f : Y ⟶ (coCartesianSections q g : SSet.{u})) :
    familyOf (f ≫ coCartesianSectionsRestrictTo q a h) = a ▷ Y ≫ familyOf f := by
  subst h
  refine Eq.trans ?_ (uncurry_comp_coCartesianSectionsRestrict a f)
  rw [coCartesianSectionsRestrictTo]
  rfl

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- The schemes in question are smooth. -/
theorem smooth_hom (X : (smoothSeparatedFiniteType k).FullSubcategory) : Smooth X.obj.hom :=
  X.property.1

omit [CharZero k] in
/-- The schemes in question are separated. -/
theorem isSeparated_hom (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    IsSeparated X.obj.hom :=
  X.property.2.1

attribute [local instance] smooth_hom isSeparated_hom

variable
  {F : (smoothSeparatedFiniteType k).FullSubcategory ⥤ Prestack k}
  (η : (smoothSeparatedFiniteType k).ι ⋙ schemeOrdinaryPoints k ⟶ F ⋙ ObjectProperty.ι _)

omit [CharZero k] in
/-- Quasi-isomorphisms of complexes with K-flat underlying complexes are those of the underlying
complexes. -/
theorem inverseImage_fromKFlat_qcQuasiIso (X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))) :
    (qcQuasiIso X).inverseImage (fromKFlat X) =
      (HomologicalComplex.quasiIso X.left.Modules (ComplexShape.up ℤ)).inverseImage
        ((isKFlatDModuleComplex X).ι ⋙ forgetActionComplex X) := by
  ext K L f
  refine ((MorphismProperty.arrow_mk_iso_iff (HomologicalComplex.quasiIso _ _)
    (Arrow.isoMk ((fromKFlatIso X).app K) ((fromKFlatIso X).app L)
      ((fromKFlatIso X).hom.naturality f).symm)).trans
      (HomologicalComplex.mem_quasiIso_iff _)).trans ?_
  exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology f.hom (forgetAction X)).symm.trans
    (HomologicalComplex.mem_quasiIso_iff _).symm

/-- A family extending the crystals at points in reductions localises the complexes of D-modules
on each scheme. -/
theorem exists_isLocalizationAt_of_extends_crystals
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X))
    {Φ : crystalPairs F ⟶ moduleFamily k} {Λ : ∀ X, (dModuleOver X).toSSet ⟶ DModTensor (F.obj X)}
    (hΦ : IsFamilyOver DModuleTuple.proj (F ⋙ deRhamFunctor k) Φ Λ)
    (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
      (pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ)
      (reductionPairs.family (smoothSeparatedFiniteType k)))
    (X : (smoothSeparatedFiniteType k).FullSubcategory) :
    ∃ (s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet)
      (l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X)),
      s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X) ∧
      l ≫ (DMod (F.obj X)).ι = s ≫ Λ X ∧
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
  have hsp : (s ≫ Λ X) ≫ qcohProj (deRham (F.obj X)) = SSet.const (NFin.pt 1) := by
    refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) (hΦ.proj X)).trans ?_)
    rw [reassoc_of% hs]
    ext d σ
    exact CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl
  let l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ DMod (F.obj X) :=
    Subcomplex.lift (s ≫ Λ X) (range_le_fibre _ _ _ hsp)
  refine ⟨s, l, hs, Subcomplex.lift_ι _ _, ?_⟩
  let v : nerve (ReductionPoint X.obj) ⟶ DGAlgebra k :=
    nerveMap (ReductionPoint.forget X.obj) ≫ resolvedPoints k
  let gQ : (dgPoints (deRham (F.obj X)) : SSet.{u + 1}) ⊗ NFin.{u + 1} ⟶
      DGAlgebra k ⊗ NFin.{u + 1} := dgPoints.algebra (deRham (F.obj X)) ▷ NFin.{u + 1}
  let t := ReductionPoint.toDgPoints (η.app X)
  have ha : t ▷ NFin.{u + 1} ≫ gQ = v ▷ NFin.{u + 1} :=
    (comp_whiskerRight _ _ _).symm.trans
      (congrArg (· ▷ NFin.{u + 1}) (ReductionPoint.toDgPoints_algebra (η.app X)))
  let Γ := coCartesianSectionsProj (moduleFamilyProj k) (v ▷ NFin.{u + 1})
  have hΓ : IsCoCartesianFibration Γ := hM.isCoCartesianFibration_familiesProj
  have hΓQ : IsCoCartesianFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) :=
    hM.isCoCartesianFibration_familiesProj
  have : InnerFibration Γ := hΓ.1
  have : InnerFibration (coCartesianSectionsProj (moduleFamilyProj k) gQ) := hΓQ.1
  have : Quasicategory (coCartesianSections (moduleFamilyProj k) (v ▷ NFin.{u + 1}) :
      SSet.{u + 1}) := quasicategory_of_innerFibration Γ
  have : LocallyOfFiniteType ((smoothSeparatedFiniteType k).ι.obj X).hom :=
    inferInstanceAs (LocallyOfFiniteType X.obj.hom)
  have : IsSeparated ((smoothSeparatedFiniteType k).ι.obj X).hom :=
    inferInstanceAs (IsSeparated X.obj.hom)
  have hR : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) t ha) :=
    (ReductionPoint.isEquivalence_restrict_of_isUniversalMapTo (η.app X) (hη X)).comp
      (isEquivalence_homOfLE_of_eq ha _)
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
          pairsAt DModuleTuple.proj (ReductionPoint.diagram P.ι) X ≫
            pairsMap (ReductionPoint.toPointsFamily η) ≫ Φ := by
      refine (familyOf_restrictTo t ha (s ≫ Λ X)).trans ?_
      have e₁ : familyOf (q := moduleFamilyProj k) (g := gQ) (s ≫ Λ X) =
          (dgPoints (deRham (F.obj X)) : SSet.{u + 1}) ◁ s ≫
            pairsOver DModuleTuple.proj (F ⋙ deRhamFunctor k) X ≫ Φ := by
        rw [← hΦ.restrict X, ← MonoidalClosed.uncurry_natural_left]
        exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)
      rw [e₁, ← whisker_exchange_assoc]
      exact congrArg (nerve (ReductionPoint X.obj) ◁ s ≫ ·)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ)
          (pairsAt_pairsMap DModuleTuple.proj (ReductionPoint.toPointsFamily η) X).symm).trans
            (Category.assoc _ _ _)))
    refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) e hnf).mpr ?_
    exact CatTransfer.areNaturallyEquivalentOver_trans hM
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ he)) (by
        rw [crystalPairs_single X s hs]
        have := hM.1
        exact CatTransfer.areNaturallyEquivalentOver_rfl _)
  exact isLocalizationAt_fibre_of_isEquivalenceOver hRo hsp hfm (Subcomplex.lift_ι _ _) rfl hn

/-- **Crystals compare with D-modules.** On smooth separated schemes of finite type over a field
of characteristic zero there is a comparison of crystals whose functors localise complexes of
D-modules. -/
theorem exists_crystalComparison_localization
    (hη : ∀ X, IsUniversalMapTo IsDerivedStack (η.app X)) :
    ∃ Φ Λ, IsCrystalPointComparison F Φ Λ ∧ ∀ X, ∃ L, IsCompatibleLocalization (Λ X) L := by
  obtain ⟨Φ, Λ, hΦ, he⟩ := exists_isFamilyOver_crystalPairs_of_isUniversalMapTo η hη
    (reductionPairs.isFamily_family _ η) (reductionPairs.isCoCartesianEdge_family _)
  have hs := exists_isLocalizationAt_of_extends_crystals η hη hΦ he
  refine ⟨Φ, Λ, ⟨hΦ, fun X => ?_⟩, fun X => ?_⟩
  · obtain ⟨s, l, hs, hlι, hl⟩ := hs X
    exact isLocalization_of_isFamilyOver_dModuleTuple (fun _ h => h.1) hΦ X hs hlι
      (inverseImage_fromKFlat_qcQuasiIso X.obj ▸ hl)
  · obtain ⟨s, l, hs, hlι, hl⟩ := hs X
    have := X.property.2.2
    have : X.obj.left.IsSeparated := ⟨by
      rw [Limits.terminal.hom_ext (Limits.terminal.from X.obj.left)
        (X.obj.hom ≫ Limits.terminal.from _)]
      infer_instance⟩
    have : CompactSpace X.obj.left := QuasiCompact.compactSpace_of_compactSpace X.obj.hom
    exact exists_isCompatibleLocalization_of_isLocalizationAt hs hlι hl

end SatakeTheory.RankOne

end

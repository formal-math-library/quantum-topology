import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ModuleCrystals
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison

/-!
# Crystals of D-modules on smooth schemes, over affine opens

On a smooth separated scheme complexes of D-modules are crystals, by an equivalence that carries
exterior products to exterior products.  On an affine scheme with coordinates complexes of modules
over the operators are crystals, too.  Here the two are compared: over an affine open the crystal of
a complex of D-modules is that of its complex of sections.

## Main results

* `SatakeTheory.toSchemeDeRhamPoints_eq`: the two ways in which points of a scheme in reductions are
  points of its de Rham prestack agree.
* `SatakeTheory.ExtendsReductionPoints.nonempty_openSections_iso`: the comparison.
-/

universe w u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.diagramMappingSimplex AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.SmoothCrystals
open LanglandsTheory.CrystalPoint (finiteTypePoints_algebra finiteTypePointsFamily schemePrestack
  smooth_of_fullSubcategory isSeparated_of_fullSubcategory)

noncomputable section

namespace InfinityCat

/-- Maps to the coCartesian sections over one parameter are naturally equivalent if their families
are. -/
theorem areNaturallyEquivalent_fibre_of_familyOf {Q S X Y Z : SSet.{u}} [Quasicategory S]
    [Quasicategory Z] {q : X ⟶ S} {g : Q ⊗ Z ⟶ S} [InnerFibration q] {t : Z _⦋0⦌}
    {f f' : Y ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (familyOf (f ≫ (fibre (coCartesianSectionsProj q g) t).ι))
      (familyOf (f' ≫ (fibre (coCartesianSectionsProj q g) t).ι))) :
    AreNaturallyEquivalent f f' := by
  have := innerFibration_familiesProj (g := g) (show InnerFibration q from inferInstance)
  have hf (f : Y ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})) :
      (f ≫ (fibre (coCartesianSectionsProj q g) t).ι) ≫ coCartesianSectionsProj q g =
        SSet.const t := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
  obtain ⟨H, h₀, h₁, hp, hH⟩ := (areNaturallyEquivalentOver_of_familyOf
    ((hf f).trans (hf f').symm) h).exists_invertibleTransformation
  exact areNaturallyEquivalent_fibre H h₀ h₁ (hp.trans (by rw [hf f, SSet.comp_const])) hH

end InfinityCat

namespace SatakeTheory

/-- The family of a map to sections over the set with one element, restricted to other indices. -/
theorem familyOf_comp_restrictTo {K L B X Y : SSet.{u + 1}} {q : X ⟶ B} {g : K ⊗ NFin.{u + 1} ⟶ B}
    {g₁ : L ⊗ NFin.{u + 1} ⟶ B} (a : L ⟶ K) (h : a ▷ NFin.{u + 1} ≫ g = g₁)
    (f : Y ⟶ (underlying (coCartesianSectionsProj q g) : SSet.{u + 1})) :
    familyOf ((f ≫ underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h)) ≫
          (underlying (coCartesianSectionsProj q g₁)).ι) =
      a ▷ Y ≫ familyOf (f ≫ (underlying (coCartesianSectionsProj q g)).ι) := by
  rw [← familyOf_restrictTo a h, Category.assoc, underlyingMap_ι, ← Category.assoc]

/-- Restrictions of sections over the set with one element compose. -/
theorem underlyingMap_restrictTo_comp {X B K K' K₁ : SSet.{u}} {q : X ⟶ B} {g : K ⊗ NFin.{u} ⟶ B}
    {g₁ : K₁ ⊗ NFin.{u} ⟶ B} {g' : K' ⊗ NFin.{u} ⟶ B} (a : K₁ ⟶ K) (h : a ▷ NFin.{u} ≫ g = g₁)
    (b : K' ⟶ K₁) (h' : b ▷ NFin.{u} ≫ g₁ = g') (c : K' ⟶ K) (h'' : c ▷ NFin.{u} ≫ g = g')
    (e : b ≫ a = c) :
    underlyingMap (coCartesianSectionsRestrictTo q a h)
        (coCartesianSectionsRestrictTo_proj a h) ≫
      underlyingMap (coCartesianSectionsRestrictTo q b h')
        (coCartesianSectionsRestrictTo_proj b h') =
    underlyingMap (coCartesianSectionsRestrictTo q c h'')
        (coCartesianSectionsRestrictTo_proj c h'') := by
  subst e
  rw [← cancel_mono (underlying (coCartesianSectionsProj q g')).ι]
  simp only [Category.assoc, underlyingMap_ι, underlyingMap_ι_assoc,
    coCartesianSectionsRestrictTo_comp]

section Restrict

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {X : Over (Spec (CommRingCat.of k))}
  (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)

/-- The points along a map from a spectrum are those of the spectrum, mapped. -/
theorem toReductionPoint_id_map :
    ClassicalPoint.toReductionPoint (𝟙 _) ⋙ ReductionPoint.map p =
      ClassicalPoint.toReductionPoint p := by
  refine CategoryTheory.Functor.ext (fun z => congrArg (Functor.elementsMk _ _) ?_)
    fun z w g => (CategoryOfElements.π _).map_injective (Eq.symm ?_)
  · exact congrArg (· ≫ p) (Category.comp_id _)
  · refine ((CategoryOfElements.π _).map_comp _ _).trans
      ((congrArg₂ (· ≫ ·) (eqToHom_map (CategoryOfElements.π _) _)
        (((CategoryOfElements.π _).map_comp _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_map (CategoryOfElements.π _) _)))).trans ?_)
    exact (Category.id_comp _).trans (Category.comp_id _)

/-- Restriction to the points along a map from a spectrum is pullback followed by restriction. -/
theorem underlyingPullback_restrictSchemeDeRham [CharZero k] :
    underlyingPullback ((schemeDeRham k).map p) ≫ restrictSchemeDeRham (𝟙 _) =
      restrictSchemeDeRham p := by
  have hd : dgPointsMap ((schemeDeRham k).map p) ▷ NFin.{u + 1} ≫
      dgPoints.algebra ((schemeDeRham k).obj X) ▷ NFin.{u + 1} =
        dgPoints.algebra ((schemeDeRham k).obj _) ▷ NFin.{u + 1} := by
    rw [← comp_whiskerRight, dgPointsMap_algebra]
  refine underlyingMap_restrictTo_comp (q := moduleFamilyProj k) _ hd _
    (whiskerRight_schemeDeRhamPoints_algebra (𝟙 _)) _ (whiskerRight_schemeDeRhamPoints_algebra p) ?_
  rw [← toReductionPoint_id_map p]
  exact (Category.assoc _ _ _).trans
    ((congrArg (nerveMap (ClassicalPoint.toReductionPoint (𝟙 _)) ≫ ·)
      (ReductionPoint.toSchemeDeRhamPoints_natural p).symm).trans (Category.assoc _ _ _).symm)

end Restrict

variable {k : Type u} [Field k] [CharZero k]

section Modules

attribute [local instance] DerivedGeometry.SmoothCrystals.functionsModule

/-- The family of the crystals of complexes of modules over the operators. -/
theorem familyOf_crystalSections (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R]
    {A : SSet.{u + 1}}
    (T : A ⟶ nerve (CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)) :
    familyOf ((T ≫ PointModels.crystalSections (PointModels.isResolved_standard k R)) ≫
        (underlying (coCartesianSectionsProj (moduleFamilyProj k)
          ((PointModels.standard k R).pointAlgebras ▷ NFin.{u + 1}))).ι) =
      nerve (ClassicalPoint k R) ◁ T ≫ PointModels.pointPairs ≫
        (PointModels.standard k R).resolvedComparison := by
  let hQ := PointModels.isResolved_standard k R
  refine Eq.trans ?_ (congrArg (nerve (ClassicalPoint k R) ◁ T ≫ ·)
    (PointModels.exists_crystalTuples hQ).choose_spec.1)
  refine Eq.trans ?_ (MonoidalClosed.uncurry_natural_left _ _)
  refine congrArg MonoidalClosed.uncurry ?_
  rw [PointModels.crystalSections, Category.assoc, Category.assoc, Subcomplex.lift_ι_assoc]

end Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  DerivedGeometry.SmoothCrystals.functionsModule sectionsAlgebra

/-- The two ways in which points of a scheme in reductions are points of its de Rham prestack
agree. -/
theorem toSchemeDeRhamPoints_eq (X : Over (Spec (CommRingCat.of k))) :
    ReductionPoint.toSchemeDeRhamPoints X = LanglandsTheory.CrystalPoint.finiteTypePoints X := by
  refine (ReductionPoint.isPullback_schemePointOfDgPoint X).hom_ext ?_ ?_
  · rw [ReductionPoint.toSchemeDeRhamPoints_point]
    have h₁ := (isPullback_dgPoints (schemePrestack X).deRham).lift_fst _ _
      (LanglandsTheory.CrystalPoint.toDeRham_proj (schemePrestack X))
    have h₂ := (isPullback_fibreProduct (schemePrestack X).pointsProjection
      (animatedAlgebras.reducedPiZero k)).lift_fst _ _
      (LanglandsTheory.CrystalPoint.nerveMap_toPoint_proj (schemePrestack X))
    refine Eq.symm ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (nerveMap (LanglandsTheory.CrystalPoint.ofReductionPoint X) ≫ ·)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans h₂))).trans ?_
    rfl
  · rw [ReductionPoint.toSchemeDeRhamPoints_algebra]
    exact (finiteTypePoints_algebra X).symm

section Family

variable {Φ : (familyPairs DModuleTuple.proj ((smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k) :
    SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (dModuleOver X).toSSet ⟶ QCohTensor ((schemeDeRham k).obj X.obj)}
  (hΦ : IsFamilyOver DModuleTuple.proj _ Φ Λ)
  (he : AreNaturallyEquivalentOver (moduleFamilyProj k)
    (pairsMap (finiteTypePointsFamily (smoothSeparatedFiniteType k).ι) ≫ Φ)
    (SmoothCrystalsLight.reductionPairs.family (smoothSeparatedFiniteType k)))
  {X : (smoothSeparatedFiniteType k).FullSubcategory}
  {s : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ (dModuleOver X).toSSet}
  (hs : s ≫ (operatorFibre DModuleTuple.proj X).ι = nerveMap (DModuleTuple.single X))

include hΦ he hs

/-- The family of the crystals of K-flat complexes on one scheme, at the points in reductions. -/
theorem areNaturallyEquivalentOver_familyOf :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (LanglandsTheory.CrystalPoint.finiteTypePoints X.obj ▷ _ ≫ familyOf (s ≫ Λ X))
      (nerveProdMap (ReductionPoint X.obj) (isKFlatDModuleComplex X.obj).FullSubcategory ≫
        SmoothCrystalsLight.ReductionPoint.crystalFamily X) := by
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerve (ReductionPoint X.obj) ◁ s) (CatTransfer.areNaturallyEquivalentOver_comp_left
      (pairsAt DModuleTuple.proj (ReductionPoint.diagram (smoothSeparatedFiniteType k).ι) X) he)
  rw [crystalPairs_single X s hs] at h
  refine Eq.mp (congrArg (fun f => AreNaturallyEquivalentOver _ f _) ?_) h
  let G := (smoothSeparatedFiniteType k).ι ⋙ schemeDeRham k
  have e₁ : familyOf (q := moduleFamilyProj k)
      (g := dgPoints.algebra (G.obj X) ▷ NFin.{u + 1}) (s ≫ Λ X) =
        (dgPoints (G.obj X) : SSet.{u + 1}) ◁ s ≫ pairsOver DModuleTuple.proj G X ≫ Φ := by
    rw [← hΦ.restrict X, ← MonoidalClosed.uncurry_natural_left]
    exact congrArg MonoidalClosed.uncurry (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (LanglandsTheory.CrystalPoint.finiteTypePoints X.obj ▷ _ ≫ ·) e₁).symm
  refine Eq.trans ?_ (whisker_exchange_assoc (LanglandsTheory.CrystalPoint.finiteTypePoints X.obj) s
    (pairsOver DModuleTuple.proj G X ≫ Φ))
  exact congrArg (nerve (ReductionPoint X.obj) ◁ s ≫ ·)
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Φ) (pairsAt_pairsMap DModuleTuple.proj
      (finiteTypePointsFamily (smoothSeparatedFiniteType k).ι) X)).trans (Category.assoc _ _ _)))

/-- The crystals of K-flat complexes on a scheme and those of their sections over an affine open, as
crystals on the points of the open. -/
theorem areNaturallyEquivalent_restrict_openPoint
    {l : nerve (isKFlatDModuleComplex X.obj).FullSubcategory ⟶ QCoh (schemePrestack X.obj).deRham}
    (hl : l ≫ (QCoh (schemePrestack X.obj).deRham).ι = s ≫ Λ X)
    {W : X.obj.left.Opens} (hW : IsAffineOpen W) :
    haveI := smooth_functions (k := k) hW
    AreNaturallyEquivalent
      (l ≫ restrictSchemeDeRham (SmoothCrystalsLight.openPoint hW))
      ((nerveMap (SmoothCrystalsLight.openSectionsComplex hW) ≫
        PointModels.crystalSections (PointModels.isResolved_standard k Γ(X.obj.left, W))) ≫
          restrictFiniteType k Γ(X.obj.left, W)) := by
  have := smooth_functions (k := k) hW
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := innerFibration_moduleFamilyProj k
  refine areNaturallyEquivalent_fibre_of_familyOf ?_
  let p := SmoothCrystalsLight.openPoint hW
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left
    (nerveMap (ClassicalPoint.toReductionPoint p) ▷ _)
    (areNaturallyEquivalentOver_familyOf hΦ he hs)
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (nerveProdMap _ _)
    (SmoothCrystalsLight.areNaturallyEquivalentOver_crystalFamily_openSections (X := X) hW)
  have h₃ : nerveMap (ClassicalPoint.toReductionPoint p) ▷ _ ≫ nerveProdMap (ReductionPoint X.obj)
      (isKFlatDModuleComplex X.obj).FullSubcategory =
      nerveProdMap _ _ ≫ nerveMap (SmoothCrystalsLight.landsInPairs hW) :=
    SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  rw [reassoc_of% h₃] at h₁
  have h := CatTransfer.areNaturallyEquivalentOver_trans
    (isCoCartesianFibration_moduleFamilyProj (k := k)) h₁ h₂
  refine (congrArg₂ (AreNaturallyEquivalentOver (moduleFamilyProj k)) ?_ ?_).mpr h
  · refine (familyOf_comp_restrictTo _ (whiskerRight_schemeDeRhamPoints_algebra p) l).trans ?_
    rw [toSchemeDeRhamPoints_eq, comp_whiskerRight, Category.assoc]
    exact congrArg (fun f => nerveMap (ClassicalPoint.toReductionPoint p) ▷ _ ≫
      LanglandsTheory.CrystalPoint.finiteTypePoints X.obj ▷ _ ≫ familyOf f) hl
  · refine (familyOf_comp_restrictTo _ _ _).trans ?_
    rw [familyOf_crystalSections]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

end Family

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Over an affine open the crystal of a complex of D-modules is that of its sections.** -/
theorem ExtendsReductionPoints.nonempty_openSections_iso
    {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
      hoFunctor.obj (QCoh (schemePrestack X.obj).deRham : SSet.{u + 1})}
    (hE : ExtendsReductionPoints E) {X : (smoothSeparatedFiniteType k).FullSubcategory}
    {W : X.obj.left.Opens} (hW : IsAffineOpen W)
    (F : haveI := smooth_functions (k := k) hW
      DerivedCategory (ModuleCat.{u} (differentialOperators k Γ(X.obj.left, W))) ⥤
        AlgSheaves (deRhamSpec k) Γ(X.obj.left, W))
    (hF : haveI := smooth_functions (k := k) hW; CoarseFunctor.Joint.IsCrystalFunctor F) :
    Nonempty ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ⋙
        (hoFunctor.map (underlyingPullback
          ((schemeDeRham k).map (SmoothCrystalsLight.openPoint hW)))).toFunctor ≅
      SmoothCrystalsLight.openSectionsComplex hW ⋙ DerivedCategory.Q ⋙ F) := by
  have := smooth_functions (k := k) hW
  obtain ⟨Φ, Λ, hΦ, he, h⟩ := hE
  obtain ⟨s, l, hs, hl, ⟨e⟩⟩ := h X
  obtain ⟨c, -, hc, ⟨i⟩⟩ := hF
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) :=
    quasicategory_tensor_NFin (DGAlgebra k)
  let R := Γ(X.obj.left, W)
  have := locallyOfFiniteType_algSpec (CommAlgCat.of k R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  let q := 𝟙 ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)))
  have hr : InfinityCat.IsEquivalence (restrictSchemeDeRham q) :=
    isEquivalence_underlyingMap_restrictTo (isCoCartesianFibration_moduleFamilyProj k) _
      (whiskerRight_schemeDeRhamPoints_algebra q)
      (ClassicalPoint.isEquivalence_restrict_schemeDeRham q (isEquivalence_toAnimated k))
  have := hr.1
  have := hr.2.1
  let H := (hoFunctor.map (restrictSchemeDeRham q)).toFunctor
  have : H.IsEquivalence := isEquivalence_hoFunctor_map hr
  let P := underlyingPullback ((schemeDeRham k).map (SmoothCrystalsLight.openPoint hW))
  let T := SmoothCrystalsLight.openSectionsComplex hW
  have h₁ := areNaturallyEquivalent_restrict_openPoint hΦ he hs hl hW
  rw [← underlyingPullback_restrictSchemeDeRham] at h₁
  have h₂ : AreNaturallyEquivalent (l ≫ P ≫ restrictSchemeDeRham q)
      (nerveMap T ≫ c ≫ restrictSchemeDeRham q) :=
    h₁.trans ((congrArg (AreNaturallyEquivalent (nerveMap T ≫ c ≫ restrictSchemeDeRham q))
      (Category.assoc _ _ _).symm).mp (hc.comp_left (nerveMap T))).symm
  obtain ⟨j⟩ := h₂.nonempty_iso_hoFunctor
  let hoIso {U V V' : SSet.{u + 1}} (a : U ⟶ V) (b : V ⟶ V') :
      (hoFunctor.map (a ≫ b)).toFunctor ≅
        (hoFunctor.map a).toFunctor ⋙ (hoFunctor.map b).toFunctor :=
    eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp a b))
  let a : ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X ⋙ (hoFunctor.map P).toFunctor) ⋙ H ≅
      nerveToHo ⋙ (hoFunctor.map (nerveMap T ≫ c ≫ restrictSchemeDeRham q)).toFunctor :=
    Functor.isoWhiskerRight e ((hoFunctor.map P).toFunctor ⋙ H) ≪≫
      Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerLeft (hoFunctor.map l).toFunctor
        (hoIso P _).symm ≪≫ (hoIso l _).symm ≪≫ j)
  let b : nerveToHo ⋙ (hoFunctor.map (nerveMap T ≫ c ≫ restrictSchemeDeRham q)).toFunctor ≅
      (T ⋙ DerivedCategory.Q ⋙ F) ⋙ H :=
    Functor.isoWhiskerLeft nerveToHo (hoIso (nerveMap T) _ ≪≫
        Functor.isoWhiskerLeft (hoFunctor.map (nerveMap T)).toFunctor (hoIso c _)) ≪≫
      Functor.isoWhiskerRight (eqToIso (nerveToHo_comp_nerveMap T))
        ((hoFunctor.map c).toFunctor ⋙ H) ≪≫
      Functor.isoWhiskerLeft T (Functor.isoWhiskerRight i.symm H)
  exact ⟨Functor.fullyFaithfulCancelRight H (a ≪≫ b)⟩

end SatakeTheory

end

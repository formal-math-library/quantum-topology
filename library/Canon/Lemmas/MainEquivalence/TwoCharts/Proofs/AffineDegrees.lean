import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SchemeModules
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.AffineVanishing

/-!
# The degrees of crystals on smooth affine schemes

A crystal on a smooth affine scheme with coordinates is a complex of modules over the differential
operators. The degrees in which its values at the smooth charts vanish are those of the complex, and
a bound at the smooth quasi-finite charts is a lower bound of the complex.

## Main results

* `SatakeTheory.MainEquivalence.chartsVanish_iff_isZero_homology`
* `SatakeTheory.MainEquivalence.isGE_iff_hasChartBound`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory DerivedGeometry
open DerivedGeometry.Prestack DerivedGeometry.SmoothCrystals LanglandsTheory
open LanglandsTheory.CrystalPoint SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

attribute [local instance] DerivedGeometry.sectionsAlgebra smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory

variable {k : Type u} [Field k]

/-- The spectrum of a smooth algebra is smooth, separated and of finite type. -/
theorem smoothSeparatedFiniteType_spec (R : Type u) [CommRing R] [Algebra k R]
    [Algebra.Smooth k R] : smoothSeparatedFiniteType k (specOver (CommAlgCat.of k R)) :=
  ⟨HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R)))),
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩

section Flat

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A B : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B]

/-- Derived inverse image along a flat map is exact. -/
theorem isZero_homology_derivedPullback (f : A →ₐ[k] B) (hf : f.toRingHom.Flat)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {n : ℤ}
    (h : IsZero ((homologyFunctor _ n).obj K)) :
    IsZero ((homologyFunctor _ n).obj ((derivedPullback f).obj K)) := by
  let := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (f.commutes c).symm
  have : Module.Flat A B := hf
  obtain ⟨_, _⟩ := preservesFiniteLimits_colimits_inverseImage (k := k) (R := A) (S := B)
  obtain ⟨d⟩ := IsDerivedInverseImage.nonempty_iso_mapDerivedCategory
    (isInverseImageAlong_derivedPullback f)
  exact ((inverseImage k A B).map_isZero h).of_iso ((homologyFunctor _ n).mapIso (d.app K) ≪≫
    ((inverseImage k A B).mapDerivedHomologyIso n).app K)

/-- Derived inverse image along an isomorphism keeps the degrees. -/
theorem isZero_homology_derivedPullback_algEquiv_iff [Algebra.Smooth k B] (f : A ≃ₐ[k] B)
    {K : DerivedCategory (ModuleCat.{u} (differentialOperators k A))} {n : ℤ} :
    IsZero ((homologyFunctor _ n).obj ((derivedPullback f.toAlgHom).obj K)) ↔
      IsZero ((homologyFunctor _ n).obj K) := by
  refine ⟨fun h => ?_, isZero_homology_derivedPullback _ (.of_bijective f.bijective)⟩
  obtain ⟨e⟩ := (isInverseImageAlong_derivedPullback (AlgHom.id k A)).nonempty_id_iso
  obtain ⟨e'⟩ := (isInverseImageAlong_derivedPullback f.toAlgHom).nonempty_comp_iso
    (show AlgHom.id k A = f.symm.toAlgHom.comp f.toAlgHom from
      AlgHom.ext fun x => (f.symm_apply_apply x).symm)
    (isInverseImageAlong_derivedPullback f.symm.toAlgHom)
    (isInverseImageAlong_derivedPullback (AlgHom.id k A))
  exact (isZero_homology_derivedPullback f.symm.toAlgHom (.of_bijective f.symm.bijective)
    h).of_iso ((homologyFunctor _ n).mapIso ((e' ≪≫ e).app K).symm)

end Flat

variable [CharZero k]

section Scheme

variable {X : (smoothSeparatedFiniteType k).FullSubcategory}
  (hX : IsAffineOpen (⊤ : X.obj.left.Opens)) {d : ℕ}
  (c : CoordinateSystem k Γ(X.obj.left, ⊤) (Fin d)) (M : HoCrystals (schemePrestack X.obj))

include hX c

/-- On a smooth affine scheme with coordinates a bound at the smooth quasi-finite charts is one for
the degrees at the smooth charts. -/
theorem hasChartBound_iff_chartsVanish [IsAlgClosed k] (s : ℤ) :
    HasChartBound (schemePrestack X.obj) s M.as.as ↔
      ∀ n, s - d < n → ChartsVanish M.as.as n := by
  let := HasDerivedCategory.standard (DModule X.obj)
  have : Algebra.Smooth k Γ(X.obj.left, ⊤) := smooth_functions (k := k) hX
  obtain ⟨E, hE, -⟩ := exists_isCrystalComparison_unit X
  have := hE.isEquivalence
  let e : E.obj (E.objPreimage M) ≅ M := E.objObjPreimageIso M
  refine (hE.hasChartBound_iff e (U := ⊥)
    (fun x _ => le_dimensionLocus_of_coordinateSystem hX c (Set.mem_univ x))
    (fun n V hV h => ?_) s).trans ((DerivedCategory.isGE_iff _ _).trans
      ⟨fun h n hn => (hE.chartsVanish_iff e n).2 (h _ (by lia)), fun h i hi => ?_⟩)
  · obtain rfl := le_bot_iff.1 h
    have : Subsingleton (differentialOperators k Γ(X.obj.left, ⊥)) := inferInstance
    have := Module.subsingleton (differentialOperators k Γ(X.obj.left, ⊥))
      ((openSections hV).obj ((homologyFunctor _ n).obj (E.objPreimage M)))
    exact ModuleCat.isZero_of_subsingleton _
  · have h' := (hE.chartsVanish_iff e (-i)).1 (h _ (by lia))
    rwa [neg_neg] at h'

/-- On a smooth affine scheme with coordinates the degrees of a crystal at the smooth charts are
those of its complex of sections. -/
theorem chartsVanish_iff_isZero_homology_sections [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] (n : ℤ) :
    haveI := smooth_functions (k := k) hX
    ChartsVanish M.as.as n ↔ IsZero ((homologyFunctor _ (-n)).obj
      ((complexCrystal k Γ(X.obj.left, ⊤)).inv.obj
        ((hoPullback (schemeMap (SmoothCrystalsLight.openPoint hX))).obj M))) := by
  let (X : (smoothSeparatedFiniteType k).FullSubcategory) :=
    HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, hloc, -, -, -, -, hE'⟩ := exists_monoidal_isCrystalComparison k
  have : Algebra.Smooth k Γ(X.obj.left, ⊤) := smooth_functions (k := k) hX
  obtain ⟨i⟩ := hE'.nonempty_openSections_iso hX (moduleCrystal k _)
    (isCrystalFunctor_moduleCrystal k _ c)
  have := (hE X).isEquivalence
  have := hloc X
  have := Localization.essSurj (fromKFlat X.obj ⋙ Q)
    ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj))
  let K := (fromKFlat X.obj ⋙ Q).objPreimage ((E X).objPreimage M)
  let K₀ := (fromKFlat X.obj).obj K
  let j : (E X).obj (Q.obj K₀) ≅ M := (E X).mapIso ((fromKFlat X.obj ⋙ Q).objObjPreimageIso _) ≪≫
    (E X).objObjPreimageIso M
  have : X.obj.left.IsSeparated := isSeparated_of_smoothSeparatedFiniteType X.property
  let S := openSections hX
  have := isEquivalence_openSections hX
  let C := complexCrystal k Γ(X.obj.left, ⊤)
  let e : (homologyFunctor _ (-n)).obj (Q.obj ((S.mapHomologicalComplex _).obj K₀)) ≅
      S.obj ((homologyFunctor _ (-n)).obj (Q.obj K₀)) :=
    (homologyFunctor _ (-n)).mapIso (S.mapDerivedCategoryFactors.app K₀).symm ≪≫
      (S.mapDerivedHomologyIso (-n)).app (Q.obj K₀)
  let a : C.obj (Q.obj ((S.mapHomologicalComplex _).obj K₀)) ≅
      (hoPullback (schemeMap (SmoothCrystalsLight.openPoint hX))).obj M :=
    (i.app K).symm ≪≫ (hoPullback (schemeMap (SmoothCrystalsLight.openPoint hX))).mapIso j
  let b : Q.obj ((S.mapHomologicalComplex _).obj K₀) ≅ C.inv.obj
      ((hoPullback (schemeMap (SmoothCrystalsLight.openPoint hX))).obj M) :=
    C.preimageIso (a ≪≫ (C.asEquivalence.counitIso.app _).symm)
  refine ((hE X).chartsVanish_iff (Iso.refl _ ≪≫ j) n).trans
    (Iff.trans ⟨fun h => (S.map_isZero h).of_iso e, fun h =>
      IsZero.of_full_of_faithful_of_isZero S _ (h.of_iso e.symm)⟩
      ((homologyFunctor _ (-n)).mapIso b).isZero_iff)

end Scheme

variable {R : Type u} [CommRing R] [Algebra k R] [Algebra.Smooth k R] {d : ℕ}
  (c : CoordinateSystem k R (Fin d)) (M : AffineCrystals k R)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include c

/-- **The degrees of a crystal at the smooth charts** of a smooth affine scheme with coordinates are
those of its complex. -/
theorem chartsVanish_iff_isZero_homology (n : ℤ) :
    ChartsVanish (X := specOver (CommAlgCat.of k R)) M.as.as n ↔
      IsZero ((homologyFunctor _ (-n)).obj ((complexCrystal k R).inv.obj M)) := by
  let X : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_spec R⟩
  have : IsAffine X.obj.left := inferInstanceAs (IsAffine (Spec _))
  have hX : IsAffineOpen (⊤ : X.obj.left.Opens) := isAffineOpen_top _
  obtain ⟨c'⟩ := nonempty_coordinateSystem_spec (B := CommAlgCat.of k R) c
  have := smooth_of_fullSubcategory X
  have := smooth_functions (k := k) hX
  refine (chartsVanish_iff_isZero_homology_sections (X := X) hX c' M n).trans ?_
  let R₁ := Γ(X.obj.left, ⊤)
  let g : specOver (CommAlgCat.of k R₁) ⟶ specOver (CommAlgCat.of k R) :=
    SmoothCrystalsLight.openPoint hX
  have : IsIso g.left := by
    change IsIso hX.fromSpec
    rw [IsAffineOpen.fromSpec_top]
    infer_instance
  have : IsIso ((Over.forget _).map g) := this
  have : IsIso g := isIso_of_reflects_iso g (Over.forget _)
  let F := algSpec.fullyFaithful (R := CommRingCat.of k)
  let β : R ≃ₐ[k] R₁ := CommAlgCat.algEquivOfIso (F.preimageIso (asIso g)).unop
  have hg : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom β.toAlgHom).op = g :=
    F.map_preimage g
  let N := (complexCrystal k R).inv.obj M
  let v : (complexCrystal k R).obj N ≅ M := (complexCrystal k R).asEquivalence.counitIso.app M
  let T : AffineCrystals k R ⥤ AffineCrystals k R₁ := algHomPullback (deRhamSpec k) β.toAlgHom
  have hT : T = hoPullback (schemeMap g) := by
    rw [← hg]
    rfl
  let C := complexCrystal k R₁
  let a : C.obj ((derivedPullback β.toAlgHom).obj N) ≅ (hoPullback (schemeMap g)).obj M :=
    (derivedPullbackCompModuleCrystal β.toAlgHom).app N ≪≫ T.mapIso v ≪≫
      eqToIso (Functor.congr_obj hT M)
  let b := C.preimageIso (a ≪≫ (C.asEquivalence.counitIso.app _).symm)
  exact ((homologyFunctor _ (-n)).mapIso b).isZero_iff.symm.trans
    (isZero_homology_derivedPullback_algEquiv_iff β)

/-- **Bounds at the smooth quasi-finite charts** are lower bounds of the complex. -/
theorem isGE_iff_hasChartBound [IsAlgClosed k] (s : ℤ) :
    ((complexCrystal k R).inv.obj M).IsGE s ↔
      HasChartBound (schemePrestack (specOver (CommAlgCat.of k R))) (d - s) M.as.as := by
  let X : (smoothSeparatedFiniteType k).FullSubcategory := ⟨_, smoothSeparatedFiniteType_spec R⟩
  have : IsAffine X.obj.left := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨c'⟩ := nonempty_coordinateSystem_spec (B := CommAlgCat.of k R) c
  refine Iff.trans ?_ (hasChartBound_iff_chartsVanish (X := X) (isAffineOpen_top _) c' M _).symm
  rw [DerivedCategory.isGE_iff]
  refine ⟨fun h n hn => (chartsVanish_iff_isZero_homology c M n).2 (h _ (by lia)), fun h i hi => ?_⟩
  have h' := (chartsVanish_iff_isZero_homology c M (-i)).1 (h _ (by lia))
  rwa [neg_neg] at h'

end SatakeTheory.MainEquivalence

end

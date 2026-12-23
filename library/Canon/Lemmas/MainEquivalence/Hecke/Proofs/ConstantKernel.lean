import Canon.Lemmas.LanglandsStatement.DualClassifyingStack
import Canon.Lemmas.MainEquivalence.FacedProducts.Proofs.SatakeProducts
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SatakeLines
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeValues
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalFunctors
import Canon.Lemmas.SatakeTheory.Existence.Framed.Proofs.FramedUnits
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.MonoidalSatake
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeMultiplication
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DeltaObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeJoins
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakePerverse
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeScalars
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSums
import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.SimpleSatake
import Canon.Lemmas.SatakeTheory.Existence.Values.Rational.Proofs.UnitDelta
import Canon.Lemmas.SatakeTheory.Unique.BigModules.LevelSemisimple

/-!
# The kernels of Hecke functors are constant along the curve

Let a connected reductive group be dual to the structure group, with pinnings.  There is a Satake
functor constructed from the Satake category.  The kernel of the Hecke functor of an irreducible
representation of highest weight `μ` is a half-twisted crystal on chains of two bundles on the disc
at a point of the curve.  It is, up to a line bundle with connection on the curve, the same one for
all Satake functors.  At the points of each affine open of the curve with a coordinate this crystal
is the crystal of `IC_μ` on loops, so it does not depend on the point.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.2.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_constructedSatake`: a constructed Satake functor.
* `SatakeTheory.MainEquivalence.exists_constantKernel`: the kernels of irreducible representations.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits DerivedGeometry InfinityCat SSet LanglandsStatement
  LanglandsSatake LanglandsTheory SatakeTheory.OneLabel SatakeTheory.LocalHecke
open LanglandsStatement.FactorisationOperation (identity)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory additiveColours

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  (hH : HopfAlgebra.IsReductive k H)
  [Algebra.FinitePresentation k H] (𝒜 : HalfFormAtlas X) (F₀ : AdjointForm k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (CrystalPoint.schemePrestack Y.obj)}

/-- **A Satake functor constructed from the Satake category.** -/
theorem nonempty_constructedSatake
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))] (hA : HopfAlgebra.IsReductive k A)
    (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (Prestack.underlyingPullback
            ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
    (hEc : ∀ (Y : (smoothSeparatedFiniteType k).FullSubcategory)
      (K : DerivedCategory (DModule Y.obj)) (c : k),
        (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
      ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        hoObj (Prestack.structureSheaf (CrystalPoint.schemePrestack Y.obj).deRham)))
    (hext : KeepsExternalProducts E) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η) :
    Nonempty (ConstructedSatake hH 𝒜 F₀ hL E P.toBorelTorus Pd.toBorelTorus η) := by
  have := hA.1
  have := hH.1
  have : Algebra.FiniteType k A := inferInstance
  have : TensorCat.IsSemisimple (FDComod.{u, u} k A) :=
    ⟨fun N => (hA.isActSemisimple N).isSemisimpleObject⟩
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  let _ : RigidCategory (FDComod.{u, u} k A) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  have := ((isChainDatum_framedSpace k H X).isCoCartesianFibration hH).1
  obtain ⟨ρ, hρ, hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩,
    hI⟩ := exists_satakeEquivalence hH hA hdual
  have hI₁ {V : FDComod.{u, u} k A} (hV : Module.finrank k V = 1)
      (hV' : ∀ v, V.coact v = v ⊗ₜ[k] 1) : IsDeltaAtBasePoint ρ P.toBorelTorus (C.obj V) :=
    isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH
      (hI 0 V (FDComod.simple_of_finrank_eq_one _ hV) (isHighestWeight_zero hV hV'))
  have hC := hI₁ FDComod.finrank_tensorUnit fun _ => rfl
  have hdec := isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss
  obtain ⟨L, hLE⟩ := exists_latticeCrystals hH hdec hE hloc hpull
  obtain ⟨m⟩ := nonempty_satakeMultiplication hH hρ hdec hE hloc hpull hEc hext hLE hA C hψ he hn ha
    hpsi
  obtain ⟨F, hF⟩ := exists_oneLabelFunctor_satake hH 𝒜 F₀ hL hρ hE hloc hpull
    hext.takesExternalProducts hLE hM (MatrixRealisation.isSumOfIntersectionCohomology_of_level hH
      P.toBorelTorus ρ hdec) C m
  have := OneLabelFunctor.preservesFiniteCoproducts_of_satake (fun Y => (hE Y).isEquivalence) hLE
    (S := C) inferInstance hF
  have hFV (V) := congrArg (fun T => T.obj V) hF
  have hF𝒬 (V) : halfTwisted k H X (F.toFunctor.obj V) :=
    (hFV V).symm ▸ halfTwisted_stepSheaf hH 𝒜 F₀ hL _
  have hFl := OneLabelFunctor.map_smul_of_satake hH 𝒜 F₀ hL hEc hLE C hF
  have hN := isUnitCrystal_toCrystals hE₀ hH L hLE hC (I := Fin 2) 0 1
  have hU := keepsUnitsIn_stepSheaf hq hN (hFV _) (hP := hP)
  have hU' := keepsUnitsFirst_stepSheaf hq hN (hFV _) (hP := hP) hF𝒬
  have h : ∀ s : Fin 1, s = 0 := fun s => Subsingleton.elim s 0
  obtain ⟨F', T, hF', hFe, hFf, hFR, hFJ, hT, hv⟩ := exists_hasSatakeValues_of_functor hH hA
    (hdual.isDualClassifyingStack hH hA hη) hL hq hF𝒬 hFl
    (fun hd => OneLabelFunctor.valueJoins_le_trivialCoaisle hE hLE hF hq fun _ => hd) hU hU'
    (fun g hg => by
      cases F
      cases hF
      obtain ⟨f, hf, hf'⟩ := existsUnique_stepSheaf_map hH 𝒜 F₀ P.toBorelTorus hL hρ hE hloc hpull L
        hLE g hg
      obtain ⟨f, rfl⟩ := C.map_surjective f
      exact ⟨f, hf, fun f' h => C.map_injective (hf' _ h)⟩)
    (fun _ _ _ _ hJ _ _ hN => hom_shift_eq_zero_of_isValueJoin_unit hE₀ hLE hC hF hJ h hN)
    (fun hJ _ _ _ hij _ _ hG hG' =>
      hom_eq_zero_of_isSupportedOnDiagonal hE₀ hLE hC hF hJ h hG hij hG')
    (fun hJ hM => isShiftedPerverse_satake hρ hE hloc hpull hE₀ hext.takesExternalProducts
      hLE hC hF hU' (keepsUnitsIn_framedTwisted hH hq hN (hFV _)) hJ hM)
    (fun {V μ _} _ hμ h hM x => isSimpleOfWeightAt_satake hH P.toBorelTorus 𝒜 F₀ hL hM x hρ hE L hLE
      (isDominant_of_isHighestWeight hH hA hdual hμ) (hI μ V inferInstance hμ)
      ((hFV V).symm.trans h))
    fun {V _} hV hV' h hM x => isDeltaAtUnit_satake hH P.toBorelTorus 𝒜 F₀ hL hM x hE₀ L hLE
      (hI₁ hV hV') ((hFV V).symm.trans h)
  have : PreservesFiniteCoproducts F'.toFiber := by
    clear hFe hFf hFR hFJ hv
    cases F'
    cases F
    cases hF'
    assumption
  exact ⟨{
    realisation := ρ
    isSelfDual := hρ
    isSum := hdec
    crystals := L
    crystal_eq := hLE
    system := C
    isEquivalence := inferInstance
    isIntersectionCohomologySystem := hI
    exists_product := exists_product_satake hH 𝒜 F₀ hL hρ hE hloc hpull hext.takesExternalProducts
      hLE hM (MatrixRealisation.isSumOfIntersectionCohomology_of_level hH P.toBorelTorus ρ hdec) C m
    functor := F'
    toFunctor_eq := hF'.trans hF
    isFullyFaithful := hFf
    isExchanged := hFe
    isRigid := hFR
    preservesFiniteCoproducts := this
    map_smul := hF' ▸ hFl
    keepsUnitsIn := fun _ => (keepsUnitsIn_stepSheaf hq hN (hFV _)).congr hF'
    hasRigidJoins := fun _ => hFJ
    map := T
    isSatakeMap := isSatakeMap_of_hasSatakeValues hT
    exists_iso := hv }⟩

/-- **The kernels of irreducible representations are constant along the curve**, up to a line bundle
with connection. -/
theorem exists_constantKernel (hA : HopfAlgebra.IsReductive k A)
    (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((SmoothCrystals.qcQuasiIso Y.obj).inverseImage (SmoothCrystals.fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (SmoothCrystals.fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((SmoothCrystals.fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (Prestack.underlyingPullback
            ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
    (hEc : ∀ (Y : (smoothSeparatedFiniteType k).FullSubcategory)
      (K : DerivedCategory (DModule Y.obj)) (c : k),
        (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
      ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        hoObj (Prestack.structureSheaf (CrystalPoint.schemePrestack Y.obj).deRham)))
    (hext : KeepsExternalProducts E) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η) :
    ∃ (ρ : MatrixRealisation k H) (hρ : IsSelfDual ρ)
      (J : FDComod.{u, u} k A → HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))),
      (∀ {V : FDComod.{u, u} k A} {μ : Module.Dual ℤ Λ}, Simple V → Pd.IsHighestWeight V μ →
        ∀ {U : X.left.Opens} {s : Γ(X.left, U)} (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s),
          OpenWindow.HasWeightWindows hU hs hH 𝒜 F₀ hL P.toBorelTorus hρ E (J V)
            μ.toAddMonoidHom) ∧
      ∀ (S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})),
        IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S → ∀ V, Simple V →
          IsKernelUpToLine hL η S V (J V) := by
  have : Algebra.Smooth k A := hA.1
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  obtain ⟨T⟩ := nonempty_constructedSatake hH 𝒜 F₀ hL hA hE hloc hpull hEc hE₀ hext hdual hη
  exact ⟨T.realisation, T.isSelfDual, _, fun {V μ} hV hμ _ _ hU hs =>
    OpenWindow.hasWeightWindows_rootedCrystals hU hs hH 𝒜 F₀ hL P.toBorelTorus T.crystals
      T.isSelfDual (T.isIntersectionCohomologySystem μ V hV hμ) T.crystal_eq, fun S hS V hV =>
    T.isKernelUpToLine hA hE₀ hE hloc hpull hext.takesExternalFunctors hη hS hV⟩

end SatakeTheory.MainEquivalence

end

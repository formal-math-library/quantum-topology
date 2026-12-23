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
# Satake functors constructed from a Satake equivalence

A monoidal equivalence between the representations of the dual group and the Satake category, with
pairings that give the convolution, and the crystals of its systems give a constructed Satake
functor with these data.  So the kernels of the irreducible representations under every Satake
functor are the half-twisted crystals of the systems, up to a line on the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_constructedSatake`
* `SatakeTheory.MainEquivalence.isKernelUpToLine_system`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSatake LanglandsTheory SatakeTheory.OneLabel SatakeTheory.LocalHecke
  SatakeTheory.CoarseFunctor LanglandsSatake.PairingWindows
open ClassicalLanglands (pushforwardDModule)
open CategoryTheory.Abelian (Ext)
open LanglandsStatement.FactorisationOperation (identity)

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory additiveColours zariskiTopologyPoints
  SheafOfModules.hasExt MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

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

/-- **A Satake functor constructed from a Satake equivalence** and the crystals of its systems. -/
theorem exists_constructedSatake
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
    (hext : KeepsExternalProducts E) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    (hss : IsSemisimpleCategory (ρ.SatakeCategory P.toBorelTorus))
    [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
    (C : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) [C.Monoidal] [C.IsEquivalence]
    [C.Additive] [C.Linear k] [MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus)]
    [MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)]
    (hM : ρ.HasConvolutionMembers P.toBorelTorus)
    {ψ : ∀ (A B : ρ.SatakeCategory P.toBorelTorus) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c)))
          (liftPair ρ P.toBorelTorus A B a b c) n}
    {psi : PsiFamily (systemMult ρ) (windowObj ρ P.toBorelTorus)}
    (hψ : IsUniversalPairing ρ P.toBorelTorus ψ) (he : IsEvenFamily psi)
    (hn : IsNaturalFamily (windowHom ρ P.toBorelTorus) psi)
    (ha : IsAssociativeFamily (windowHom ρ P.toBorelTorus) (isAssociativeMult_systemMult ρ) psi)
    (hpsi : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      psi A B a b c ≍ ψ A B a b c)
    (hI : ∀ l : Module.Dual ℤ Λ, ∀ V : FDComod k A, Simple V → Pd.IsHighestWeight V l →
      ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (C.obj V))
    {K : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
      fun _ _ => LanglandsSatake.isSatakeModule_pushforward ρ hH}
    (hK : K.crystal = levelCrystal ρ P.toBorelTorus E) :
    ∃ T : ConstructedSatake hH 𝒜 F₀ hL E P.toBorelTorus Pd.toBorelTorus η,
      T.realisation = ρ ∧ T.crystals ≍ K ∧ T.system ≍ C := by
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
  have hI₁ {V : FDComod.{u, u} k A} (hV : Module.finrank k V = 1)
      (hV' : ∀ v, V.coact v = v ⊗ₜ[k] 1) : IsDeltaAtBasePoint ρ P.toBorelTorus (C.obj V) :=
    isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH
      (hI 0 V (FDComod.simple_of_finrank_eq_one _ hV) (isHighestWeight_zero hV hV'))
  have hC := hI₁ FDComod.finrank_tensorUnit fun _ => rfl
  have hdec := isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss
  obtain ⟨m⟩ := nonempty_satakeMultiplication hH hρ hdec hE hloc hpull hEc hext hK hA C hψ he hn ha
    hpsi
  obtain ⟨F, hF⟩ := exists_oneLabelFunctor_satake hH 𝒜 F₀ hL hρ hE hloc hpull
    hext.takesExternalProducts hK hM (MatrixRealisation.isSumOfIntersectionCohomology_of_level hH
      P.toBorelTorus ρ hdec) C m
  have := OneLabelFunctor.preservesFiniteCoproducts_of_satake (fun Y => (hE Y).isEquivalence) hK
    (S := C) inferInstance hF
  have hFV (V) := congrArg (fun T => T.obj V) hF
  have hF𝒬 (V) : halfTwisted k H X (F.toFunctor.obj V) :=
    (hFV V).symm ▸ halfTwisted_stepSheaf hH 𝒜 F₀ hL _
  have hFl := OneLabelFunctor.map_smul_of_satake hH 𝒜 F₀ hL hEc hK C hF
  have hN := isUnitCrystal_toCrystals hE₀ hH K hK hC (I := Fin 2) 0 1
  have hU := keepsUnitsIn_stepSheaf hq hN (hFV _) (hP := hP)
  have hU' := keepsUnitsFirst_stepSheaf hq hN (hFV _) (hP := hP) hF𝒬
  have h : ∀ s : Fin 1, s = 0 := fun s => Subsingleton.elim s 0
  obtain ⟨F', T, hF', hFe, hFf, hFR, hFJ, hT, hv⟩ := exists_hasSatakeValues_of_functor hH hA
    (hdual.isDualClassifyingStack hH hA hη) hL hq hF𝒬 hFl
    (fun hd => OneLabelFunctor.valueJoins_le_trivialCoaisle hE hK hF hq fun _ => hd) hU hU'
    (fun g hg => by
      cases F
      cases hF
      obtain ⟨f, hf, hf'⟩ := existsUnique_stepSheaf_map hH 𝒜 F₀ P.toBorelTorus hL hρ hE hloc hpull K
        hK g hg
      obtain ⟨f, rfl⟩ := C.map_surjective f
      exact ⟨f, hf, fun f' h => C.map_injective (hf' _ h)⟩)
    (fun _ _ _ _ hJ _ _ hN => hom_shift_eq_zero_of_isValueJoin_unit hE₀ hK hC hF hJ h hN)
    (fun hJ _ _ _ hij _ _ hG hG' =>
      hom_eq_zero_of_isSupportedOnDiagonal hE₀ hK hC hF hJ h hG hij hG')
    (fun hJ hM => isShiftedPerverse_satake hρ hE hloc hpull hE₀ hext.takesExternalProducts
      hK hC hF hU' (keepsUnitsIn_framedTwisted hH hq hN (hFV _)) hJ hM)
    (fun {V μ _} _ hμ h hM x => isSimpleOfWeightAt_satake hH P.toBorelTorus 𝒜 F₀ hL hM x hρ hE K hK
      (isDominant_of_isHighestWeight hH hA hdual hμ) (hI μ V inferInstance hμ)
      ((hFV V).symm.trans h))
    fun {V _} hV hV' h hM x => isDeltaAtUnit_satake hH P.toBorelTorus 𝒜 F₀ hL hM x hE₀ K hK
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
    crystals := K
    crystal_eq := hK
    system := C
    isEquivalence := inferInstance
    isIntersectionCohomologySystem := hI
    exists_product := exists_product_satake hH 𝒜 F₀ hL hρ hE hloc hpull hext.takesExternalProducts
      hK hM (MatrixRealisation.isSumOfIntersectionCohomology_of_level hH P.toBorelTorus ρ hdec) C m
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
    exists_iso := hv }, rfl, .rfl, .rfl⟩

/-- **The kernels of the systems** of a Satake equivalence, up to a line on the curve. -/
theorem isKernelUpToLine_system (hA : HopfAlgebra.IsReductive k A)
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
    (hext : KeepsExternalProducts E) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)
    {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
    (hss : IsSemisimpleCategory (ρ.SatakeCategory P.toBorelTorus))
    [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
    (C : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) [C.Monoidal] [C.IsEquivalence]
    [C.Additive] [C.Linear k] [MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus)]
    [MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)]
    (hM : ρ.HasConvolutionMembers P.toBorelTorus)
    {ψ : ∀ (A B : ρ.SatakeCategory P.toBorelTorus) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c)))
          (liftPair ρ P.toBorelTorus A B a b c) n}
    {psi : PsiFamily (systemMult ρ) (windowObj ρ P.toBorelTorus)}
    (hψ : IsUniversalPairing ρ P.toBorelTorus ψ) (he : IsEvenFamily psi)
    (hn : IsNaturalFamily (windowHom ρ P.toBorelTorus) psi)
    (ha : IsAssociativeFamily (windowHom ρ P.toBorelTorus) (isAssociativeMult_systemMult ρ) psi)
    (hpsi : ∀ A B : ρ.SatakeCategory P.toBorelTorus, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      psi A B a b c ≍ ψ A B a b c)
    (hI : ∀ l : Module.Dual ℤ Λ, ∀ V : FDComod k A, Simple V → Pd.IsHighestWeight V l →
      ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (C.obj V))
    {K : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
      fun _ _ => LanglandsSatake.isSatakeModule_pushforward ρ hH}
    (hK : K.crystal = levelCrystal ρ P.toBorelTorus E)
    {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) {V : FDComod.{u, u} k A} (hV : Simple V) :
    IsKernelUpToLine hL η S V ((rootedCrystals hH 𝒜 F₀ hasOneLabel_identity hL startEnd).obj
      ((K.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (C.obj V))) := by
  have : Algebra.Smooth k A := hA.1
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  obtain ⟨T, rfl, h₁, h₂⟩ := exists_constructedSatake hH 𝒜 F₀ hL hA hE hloc hpull hEc hE₀ hext
    hdual hη hρ hss C hM hψ he hn ha hpsi hI hK
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  exact T.isKernelUpToLine hA hE₀ hE hloc hpull hext.takesExternalFunctors hη hS hV

end SatakeTheory.MainEquivalence

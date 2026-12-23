import Canon.Lemmas.LanglandsStatement.DualClassifyingStack
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.FunctorSatake
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeEquivalence
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalFunctors
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.MonoidalComparison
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
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.Comparisons
import Canon.Lemmas.SatakeTheory.Unique.BigModules.LevelSemisimple
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.ConstructedFunctor
import Canon.Lemmas.SatakeTheory.Unique.Final.SimpleValues

/-!
# Satake functors for a pinned dual group

Let a connected reductive group be dual to the structure group, with pinnings.  Its representations
are equivalent to the Satake category, and the systems of this category are half-twisted sheaves on
the local Hecke spaces over one label.  This functor is monoidal and gives a Satake functor.  All
Satake functors differ from it by twists by local systems of the centre.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.2.

## Main results

* `SatakeTheory.exists_isSatakeMap_of_isDual`: a Satake functor, unique up to a twist.
* `SatakeTheory.exists_isSatakeMap_and_values`: the values of all Satake functors on irreducible
  representations.
-/

universe w u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory DerivedGeometry InfinityCat SSet
  LanglandsStatement LanglandsSpectral LanglandsSatake LanglandsTheory SatakeTheory.OneLabel
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory additiveColours

variable {k H A : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]

variable {P : HopfAlgebra.Pinning k H Λ} {Pd : HopfAlgebra.Pinning k A (Module.Dual ℤ Λ)}
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}
  (hH : HopfAlgebra.IsReductive k H) (hA : HopfAlgebra.IsReductive k A)
  (θ : CanonicalSquareRoot X.hom) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k A η)

include hH hA θ hdual hη

/-- **A Satake functor exists, two of them differ by a twist**, and the values of all of them on
irreducible representations are those of intersection cohomology times line bundles on the curve. -/
theorem exists_isSatakeMap_and_values [InnerFibration (automorphicFamily.proj k H X)]
    [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) :
    ((∃ S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) ∧
    ∀ S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S →
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S' →
      ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
        (hi : IsCentreInclusion i) (BZ : Prestack k)
        (ηZ : classifyingPoints k Hz ⟶ BZ.obj) (_ : IsClassifyingStack k Hz ηZ)
        (m : Over.mk (Limits.pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
        (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
        AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
          (representationFamily.twist X m τ ≫ S)) ∧
    ∃ (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) (ρ : MatrixRealisation k H) (_ : IsSelfDual ρ)
      (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
        HoCrystals (CrystalPoint.schemePrestack Y.obj))
      (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
        (F := fun N => ClassicalLanglands.pushforwardDModule (ρ.ambientInclusion N k))
        fun _ _ => isSatakeModule_pushforward ρ hH)
      (C : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus)
      (R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X W)))
      (G : OneLabelFunctor (FDComod.{u, u} k A) (LocalHecke.twistedIndex k H X)),
      C.IsEquivalence ∧ HeckeSlices.AreComparisons E ∧
      L.crystal = levelCrystal ρ P.toBorelTorus E ∧
      (∀ V, ∃ v, R.toFunctor.obj V = HomotopyCategory.mk v ∧
        IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v) ∧
      (∀ V, ∃ i : (mapHo (automorphicFamily k H X).ι).obj (G.toFunctor.obj V) ≅
          (stepSheaf hH 𝒜 F hL).obj ((L.toCrystals
            (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (C.obj V)),
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) i.hom) ∧
      ∀ {S}, HasSatakeValues P.toBorelTorus Pd.toBorelTorus η S →
        IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S ∧ HasLineFactors hL R G S := by
  have := hA.1
  have := hH.1
  have : Algebra.FiniteType k A := inferInstance
  have : Algebra.FinitePresentation k H := inferInstance
  have : TensorCat.IsSemisimple (FDComod.{u, u} k A) :=
    ⟨fun N => (hA.isActSemisimple N).isSemisimpleObject⟩
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  let _ : RigidCategory (FDComod.{u, u} k A) := BraidedCategory.rigidCategoryOfRightRigidCategory
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hP := hasTuples_localHeckeSheaves (X := X) hH
  have := ((isChainDatum_framedSpace k H X).isCoCartesianFibration hH).1
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F₀⟩ := nonempty_adjointForm hH
  obtain ⟨ρ, hρ, hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩,
    hI⟩ := exists_satakeEquivalence hH hA hdual
  have hI₁ {V : FDComod.{u, u} k A} (hV : Module.finrank k V = 1)
      (hV' : ∀ v, V.coact v = v ⊗ₜ[k] 1) : IsDeltaAtBasePoint ρ P.toBorelTorus (C.obj V) :=
    isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH
      (hI 0 V (FDComod.simple_of_finrank_eq_one _ hV) (isHighestWeight_zero hV hV'))
  have hC := hI₁ FDComod.finrank_tensorUnit fun _ => rfl
  have hdec := isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, hEr⟩ := exists_monoidal_isCrystalComparison.{w} k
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
  have hC₀ := hI 0 _ inferInstance (isHighestWeight_zero FDComod.finrank_tensorUnit fun _ => rfl)
  have hCl (l) (hl : P.toBorelTorus.IsDominant l) :=
    exists_simple_isIntersectionCohomologySystem hH C hl
  obtain ⟨R, G, hR, -, hG, key⟩ := exists_hasLineFactors_of_isSatakeMap hE₀ hE hloc hpull
    hext.takesExternalFunctors hρ hdec hLE hq hA hη hCl hC₀ (hF'.trans hF) hFf hFe hFR (hF' ▸ hFl)
    (hU.congr hF') hT hv
  exact ⟨⟨⟨T, (key hT).1⟩, fun S S' hS hS' => exists_twist_of_isSatakeMap hE₀ hE hloc hpull
    hext.takesExternalFunctors hρ hdec hLE hq hA hη hCl hC₀ (hF'.trans hF) hFf hFe hFR (hF' ▸ hFl)
    (hF' ▸ hF𝒬) hFJ (hU.congr hF') hT hv hS hS'⟩, 𝒜, F₀, ρ, hρ, E, L, C, R, G, inferInstance,
    ⟨hE, hloc, hpull, hE₀, hEr⟩, hLE, hR, hG, key⟩

/-- **A Satake functor exists, and two of them differ by a twist**. -/
theorem exists_isSatakeMap_of_isDual :
    (∃ S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) ∧
    ∀ S S' : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S →
      IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S' →
      ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : A →ₐc[k] Hz)
        (hi : IsCentreInclusion i) (BZ : Prestack k)
        (ηZ : classifyingPoints k Hz ⟶ BZ.obj) (_ : IsClassifyingStack k Hz ηZ)
        (m : Over.mk (Limits.pullback.fst W.proj BZ.proj ≫ W.proj) ⟶ W.obj)
        (_ : IsCentralAction η ηZ hi m) (τ : LanglandsStatement.schemeDeRham X ⟶ BZ),
        AreNaturallyEquivalentOver (automorphicFamily.proj k H X) S'
          (representationFamily.twist X m τ ≫ S) := by
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have hq' : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)
  have := hq'.1
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  exact (exists_isSatakeMap_and_values hH hA θ hdual hη (leftFibrations_chains hH).1).1

end SatakeTheory

end

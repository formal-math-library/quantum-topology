import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.SatakeTheory.Existence.Duals.UnitValues
import Canon.Lemmas.SatakeTheory.Unique.Final.Proofs.LineFactors
import Canon.Lemmas.SatakeTheory.Unique.MappedSums
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.AdditiveSteps
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitClasses
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitMaps
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.UnitMultiples

/-!
# Satake functors have line factors

Let one Satake functor take irreducible representations to the half-twisted crystals of the
intersection cohomology of their highest weights.  Every Satake functor differs from it at each
irreducible representation by a line on the curve: over two affine opens with coordinates, which
cover the curve, its values are sums of products with crystals, and it is full on units there.

## Main result

* `SatakeTheory.OpenWindow.hasLineFactors_satake`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory SSet InfinityCat Simplicial MonoidalCategory Limits
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke

namespace SatakeTheory.OpenWindow

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {σ : MatrixRealisation k H}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}
variable (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty
    ((E Y).obj ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham)))
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E) (hσ : IsSelfDual σ)
  (hdec : σ.IsSumOfIntersectionCohomologyAtLevels P)
  {L : LatticeCrystals σ (P := σ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (σ.ambientInclusion N k))
    fun _ _ => LanglandsSatake.isSatakeModule_pushforward σ hH}
  (hLE : L.crystal = levelCrystal σ P E)
  [InnerFibration (automorphicFamily.proj k H X)]
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {A : Type u} [CommRing A] [HopfAlgebra k A] {Pd : BorelTorus k A (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {S S₀ : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasSatakeValues P Pd η S) (hS₀ : HasSatakeValues P Pd η S₀)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}
  {hT₀ : mapHomotopyCategory ((truncation 2).map S₀) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk₀ hP₀ hQ₀}
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X)) (hHd : HopfAlgebra.IsReductive k A)
  [ConnectedSpace (PrimeSpectrum A)] (hη : IsClassifyingStack k A η)
  (hRs : ∀ V (c : k), R.toFunctor.map (c • 𝟙 V) = scalarMap _ fun _ => c)
  (hval : ∀ l, P.IsDominant l → ∃ (W : FDComod.{u, u} k A) (N : σ.SatakeCategory P)
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
      ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj W) ≅ (stepSheaf hH 𝒜 F hL).obj
        ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
    Simple W ∧ σ.IsIntersectionCohomologySystem P l N ∧
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)
  (hone : ∃ (N : σ.SatakeCategory P)
    (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
      ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj (𝟙_ _)) ≅ (stepSheaf hH 𝒜 F hL).obj
        ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
    σ.IsIntersectionCohomologySystem P 0 N ∧
      (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)

include hE₀ hE hloc hpull hext hσ hdec hLE hR hS hS₀ hval hHd hη hRs hone in
/-- **A Satake functor has line factors.** -/
theorem hasLineFactors_satake
    (hcomp : ∀ s, SSet.IsCocomplete.{u} (fibre (representationFamily.proj X BG) s : SSet.{u + 1}))
    (hr : IsCoCartesianFibration (representationFamily.proj X BG))
    [PreservesFiniteCoproducts R.toFiber]
    (hG : (R.map hT₀ hk₀ hP₀ hQ₀).IsFullyFaithful)
    (hGu : (R.map hT₀ hk₀ hP₀ hQ₀).KeepsUnits (hasTuples_automorphicFamily hH hA)) :
    HasLineFactors hL R (R.map hT₀ hk₀ hP₀ hQ₀) S := by
  have := hr.1
  have := quasicategory_of_innerFibration (representationFamily.proj X BG)
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
      indexFunctor (representationFamily.proj X BG) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hS.1.choose)
  have hk := keepsAt_of_preservesValuesAndColimits hr hA hS.1
  let F := R.map hT hk hP₀ hQ₀
  let G := R.map hT₀ hk₀ hP₀ hQ₀
  have := OneLabelFunctor.preservesFiniteCoproducts_map hS.1 hcomp R hT hk hP₀ hQ₀
  have := OneLabelFunctor.preservesFiniteCoproducts_map hS₀.1 hcomp R hT₀ hk₀ hP₀ hQ₀
  have := fun U => preservesFiniteCoproducts_crystalsIn hL U
  have hFU (U : X.left.Opens) : PreservesFiniteCoproducts (F.toFiber ⋙ crystalsIn hL U) :=
    ⟨fun _ => inferInstance⟩
  have hGU (U : X.left.Opens) : PreservesFiniteCoproducts (G.toFiber ⋙ crystalsIn hL U) :=
    ⟨fun _ => inferInstance⟩
  have uF : IsChainUnit hL hH ((stepCrystals hL).obj (F.toFiber.obj (𝟙_ _))).as.as :=
    isChainUnit_satake hL hH hS hη hR
  have uG : IsChainUnit hL hH ((stepCrystals hL).obj (G.toFiber.obj (𝟙_ _))).as.as :=
    isChainUnit_satake hL hH hS₀ hη hR
  obtain ⟨i⟩ := nonempty_iso_of_isChainUnit uF uG (negatedSteps_stepCrystals hL hH _)
    (negatedSteps_stepCrystals hL hH _)
  let e : F.toFiber.obj (𝟙_ _) ≅ G.toFiber.obj (𝟙_ _) := (stepCrystals hL).preimageIso i
  have hFu : F.KeepsUnits (hasTuples_automorphicFamily hH hA) :=
    OneLabelFunctor.KeepsUnits.of_iso hGu (Functor.Fiber.fiberInclusion.mapIso e) e.hom.2
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  let _ : RigidCategory (FDComod.{u, u} k A) := BraidedCategory.rigidCategoryOfRightRigidCategory
  obtain ⟨V₁, V₂, s₁, s₂, s, x, hV, h₁, h₂, h, hs₁, hs₂, hs, hx⟩ := exists_two_isCoordinate X
  have wF : F.HasWeights P Pd := hasWeights_satake hR hS
  have wG : G.HasWeights P Pd := hasWeights_satake hR hS₀
  have hFf {U : X.left.Opens} (hU : IsAffineOpen U) {s : Γ(X.left, U)} (hs : IsCoordinate X.hom s)
      (hxU : Set.range x.left ⊆ U) : F.IsFullyFaithfulIn hL U :=
    isFullyFaithfulIn hL hH hA hHd hFu hU (bijective_crystalsIn_map_unit hL hRs hS.1.choose
      hS₀.1.choose hS.2.1 hS₀.2.1 uF hG e hU hxU)
      (subsingleton_satake hE₀ hE hloc hpull hext hσ hdec hLE hR hS hS₀ hHd hη hval hone hU hs)
  have hGf {U : X.left.Opens} (hU : IsAffineOpen U) {s : Γ(X.left, U)} (hs : IsCoordinate X.hom s)
      (hxU : Set.range x.left ⊆ U) : G.IsFullyFaithfulIn hL U :=
    isFullyFaithfulIn hL hH hA hHd hGu hU (bijective_crystalsIn_map_unit hL hRs hS₀.1.choose
      hS₀.1.choose hS₀.2.1 hS₀.2.1 uG hG (Iso.refl _) hU hxU)
      (subsingleton_satake hE₀ hE hloc hpull hext hσ hdec hLE hR hS₀ hS₀ hHd hη hval hone hU hs)
  have hcan := injective_mul_stepClass hL hH uG
  have hJ {U : X.left.Opens} (hU : IsAffineOpen U) {s : Γ(X.left, U)} (hs : IsCoordinate X.hom s)
      (V) : IsIsotypicIn hL F G U V :=
    isIsotypicIn_satake hU hs hσ hE hloc hpull hext hdec hLE hR hS hS₀ hval V
  have key := exists_factors_of_isotypic hL hH hA hHd wF wG e hcan hV h₁ h₂ h hx
    (hFf h₁ hs₁ fun _ h => (hx h).1) (hFf h₂ hs₂ fun _ h => (hx h).2) (hFf h hs hx) (hGf h hs hx)
    (fun V _ => hJ h₁ hs₁ V) fun V _ => hJ h₂ hs₂ V
  exact hasLineFactors_of_crystals hL hH hA hHd hG (hT := hT) (hk := hk) (hP := hP₀) (hQ := hQ₀)
    (fun V _ => (key V).1) (fun V _ => (key V).2)
    fun V W _ _ c _ hc => eq_one_of_stepClass hL hH hA hHd wG x hG hcan hc

end SatakeTheory.OpenWindow

end

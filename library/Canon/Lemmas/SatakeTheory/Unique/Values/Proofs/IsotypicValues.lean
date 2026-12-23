import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.ConnectiveModules
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenSums
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.PerverseValues
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.StepLoops
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.TwistedSums
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WeightWindows

/-!
# Satake functors have isotypic values over opens of the curve

Let the values of one Satake functor at irreducible representations be the half-twisted crystals of
the intersection cohomology of their highest weights.  Over an affine open of the curve with a
coordinate the values of any Satake functor are sums of products of these values with crystals on
the open.

## Main results

* `SatakeTheory.OpenWindow.isIsotypicIn_satake`
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory SSet InfinityCat Simplicial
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
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {hH : IsReductive k H} {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {σ : MatrixRealisation k H} {hσ : IsSelfDual σ}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}

/-- Isomorphisms of values of functors do not change with equal functors. -/
theorem nonempty_iso_of_heq {𝒞 𝒟 : Type*} {ℬ ℬ' : Type w} [Category 𝒞] [b : Category.{u} ℬ]
    [b' : Category.{u} ℬ'] [Category 𝒟] (h : ℬ = ℬ') (hb : b ≍ b') {S : 𝒞 ⥤ ℬ} {S' : 𝒞 ⥤ ℬ'}
    (hS : S ≍ S') {G : ℬ ⥤ 𝒟} {G' : ℬ' ⥤ 𝒟} (hG : G ≍ G') {M : 𝒞} {N : 𝒟}
    (i : G.obj (S.obj M) ≅ N) : Nonempty (G'.obj (S'.obj M) ≅ N) := by
  subst h
  cases hb
  cases hS
  cases hG
  exact ⟨i⟩

omit [IsAlgClosed k] in
/-- The class of a D-module on a smooth affine scheme is that of connective crystals. -/
theorem exists_isConnectiveSheaf_dModuleClass (hE : ∀ Y, IsCrystalComparison Y (E Y))
    {Y : (smoothSeparatedFiniteType k).FullSubcategory} (hY : IsAffine Y.obj.left)
    (M : DModule Y.obj) : ∃ K : (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1}) _⦋0⦌,
      Prestack.IsConnectiveSheaf _ K ∧ sheafClass K = dModuleClass E M 0 := by
  obtain ⟨K, ⟨⟨i⟩⟩⟩ := exists_isCrystalOfModule E M 0
  refine ⟨K, (hE Y).isConnectiveSheaf (M := M) ?_, sheafClass_eq_dModuleClass_iff.2 ⟨i⟩⟩
  refine (nonempty_iso_of_heq ?_ ?_ ?_ ?_ i.symm).some
  exacts [rfl, HEq.rfl, HEq.rfl, HEq.rfl]

/-- Crystals isomorphic to one with the windows of a weight have these windows. -/
theorem HasWeightWindows.of_iso {J J' : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    {l : Λ →+ ℤ} (h : HasWeightWindows hV hs hH 𝒜 F hL P hσ E J l) (i : J ≅ J') :
    HasWeightWindows hV hs hH 𝒜 F hL P hσ E J' l where
  nonempty_iso hI := (h.nonempty_iso hI).map fun e => (hoPullback _).mapIso i.symm ≪≫ e
  mem_zeroCrystals hl := mem_zeroCrystals_iff.2
    ((mem_zeroCrystals_iff.1 (h.mem_zeroCrystals hl)).of_iso
      ((hoPullback (openChains hL hH 𝒜 F)).mapIso ((hoPullback (chainsInι hL V)).mapIso i)))

omit [Algebra.FinitePresentation k H] in
/-- The class of the product of a crystal with a D-module on the open, in terms of classes on the
chains over the open. -/
theorem exists_sheafClass_openTwists (hE : ∀ Y, IsCrystalComparison Y (E Y))
    (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
    (M : DModule (openSmooth hV).obj) :
    ∃ K : (Prestack.QCoh (schemePrestack (openOver V)).deRham : SSet.{u + 1}) _⦋0⦌,
      Prestack.IsConnectiveSheaf _ K ∧ sheafClass ((openTwists hV hH 𝒜 F E J).obj M).as.as =
        pullbackClass (deRhamMap (openChains hL hH 𝒜 F) ≫ curveIn hL V) (sheafClass K) *
          pullbackClass (deRhamMap (openChains hL hH 𝒜 F))
            (sheafClass ((hoPullback (chainsInι hL V)).obj J).as.as) := by
  obtain ⟨K, hK, hK'⟩ := exists_isConnectiveSheaf_dModuleClass hE (Y := openSmooth hV) hV M
  refine ⟨K, hK, (sheafClass_openTwists J M).trans ?_⟩
  rw [curveIn_eq hL hV, hK']
  exact congrArg₂ (· * ·) (congrArg (pullbackClass · _) (deRhamMap_comp' _ _))
    (pullbackClass_as _ _).symm

variable (hV) (hs) (hσ) (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  (hext : TakesExternalFunctors E)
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

include hV hs hσ hE hloc hpull hext hdec hLE hR hS hS₀ in
/-- **The values of Satake functors are isotypic** over opens of the curve: they are sums of
products with crystals on the open of the values of a Satake functor that takes irreducible
representations to the half-twisted crystals of intersection cohomology. -/
theorem isIsotypicIn_satake
    (hval : ∀ l, P.IsDominant l → ∃ (W : FDComod.{u, u} k A) (N : σ.SatakeCategory P)
      (e : (mapHomotopyCategory ((truncation 2).map (automorphicFamily k H X).ι)).obj
        ((R.map hT₀ hk₀ hP₀ hQ₀).toFunctor.obj W) ≅ (stepSheaf hH 𝒜 F hL).obj
          ((L.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj N)),
      Simple W ∧ σ.IsIntersectionCohomologySystem P l N ∧
        (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
          (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps.{u + 1} 1)) e.hom)
    (W : FDComod.{u, u} k A) :
    IsIsotypicIn hL (R.map hT hk hP hQ) (R.map hT₀ hk₀ hP₀ hQ₀) V W := by
  choose W' N e hW hN he using fun l : {l : Λ →+ ℤ // P.IsDominant l} => hval l.1 l.2
  have hB := isPerverseIn_satake (hT := hT) (hk := hk) (hP := hP) (hQ := hQ) (hH := hH) (𝒜 := 𝒜)
    (F := F) (hL := hL) hV hR hS W
  obtain ⟨M, φ, -, hφ⟩ := exists_isColimit_openTwists (hV := hV) hE hloc hpull hext hσ hdec
    (J := fun l => (stepCrystals hL).obj ((R.map hT₀ hk₀ hP₀ hQ₀).toFiber.obj (W' l)))
    (fun l => (hasWeightWindows_rootedCrystals hV hs hH 𝒜 F hL P L hσ (hN l) hLE).of_iso
      (nonempty_stepCrystals_iso _ (e l) (he l)).some.symm)
    (fun l => isPerverseIn_satake hV hR hS₀ (W' l)) hB
  refine isIsotypicIn_of_chartedOpen hL hH 𝒜 F hV hs hB.hasChartBound hB.subsingleton_hom hφ
    fun l => ?_
  obtain ⟨K, hK, hK'⟩ := exists_sheafClass_openTwists (hV := hV) hE
    ((stepCrystals hL).obj ((R.map hT₀ hk₀ hP₀ hQ₀).toFiber.obj (W' l))) (M l)
  exact ⟨K, W' l, hW l, hK, hK'⟩

end SatakeTheory.OpenWindow

end

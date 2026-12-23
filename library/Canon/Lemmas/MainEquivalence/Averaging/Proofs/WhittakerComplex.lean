import Canon.Lemmas.MainEquivalence.Averaging.Proofs.ExponentialComplexes
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.LoopCrystals
import Canon.Lemmas.MainEquivalence.Averaging.TranslatedLoops
import Canon.Lemmas.MainEquivalence.CasselmanShalika.ImmersedFamilies
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitOrigin

/-!
# The Whittaker crystal of the orbit of the origin

The orbit of `1` under the loops of the unipotent radical is an affine space, immersed in the
schemes of lattices.  The exponential of the character, extended by zero, is a Whittaker crystal
on the affine Grassmannian.  At each large level it comes from a holonomic complex of D-modules
that is supported on the lattices and is not zero at the origin.

## Main results

* `SatakeTheory.MainEquivalence.exists_whittakerComplex`
-/

universe w u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedCategory DerivedGeometry HopfAlgebra
  DerivedGeometry.ClassicalPrestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsSpectral
  LanglandsStatement SatakeTheory.OneLabel
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.Prestack (QCoh)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)
open SSet (hoObj)
open SatakeTheory.CoarseFunctor.Joint (algebraSpec)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- **The Whittaker crystal of the orbit of the origin** as a holonomic complex of D-modules. -/
theorem exists_whittakerComplex
    {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      DerivedCategory (DModule Y.obj) ⥤ HoCrystals (schemePrestack Y.obj)}
    (hE : ∀ Y, IsCrystalComparison Y (E Y)) (hX : ExtendsReductionPoints E)
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
    (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
        ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
          crystalPullback (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f.hom))))
    {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
    (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (μ : X →+ ℤ)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e) :
    ∃ N₀, ∀ N ≥ N₀,
    ∃ (M : DerivedCategory (DModule (ambientSmooth ρ N).obj)) (W : Crystals (framedChains k H 1)),
      holonomicComplexes (ambientSmooth ρ N).obj
        ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M) ∧
      (∀ n, IsZeroOn ((homologyFunctor _ n).obj
        ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M))
          (latticeLocus ρ N N).compl) ∧
      ¬ IsZero ((derivedInverseImage (ρ.loopPoint N (1 : LoopGroup k H k))).obj
        ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M)) ∧
      IsWhittakerCrystal D b (fun i => D.P.root' i μ) ((toSheafColours _).obj (hoObj e)) 0
        ((toSheafColours _).obj W) ∧
      ZeroOver {x | (framedToLoops k H 1).obj x ∈ Kashiwara.avoiding _ {Q | ofLevel
        (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}} W ∧
      Nonempty ((crystalPullback (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
        lineLevel_of_hom)).obj W ≅
          (crystalPullback (framedLinePoint ρ N).functor).obj ((E (ambientSmooth ρ N)).obj M)) := by
  have : Algebra.Smooth k H := hH.1
  let m : ι → ℤ := fun i => D.P.root' i μ
  let A := MvPolynomial (D.OrbitIndex b m 0) k
  let U : LoopGroup k H (CommAlgCat.of k A) :=
    D.orbitLoop b m 0 k * constantLoop k H (.of k A) (D.tpow (ofAdd 0))
  have hroot' (i : ι) (v : X →+ ℤ) : D.P.root' i v = v (D.P.root i) := hev _ _
  have hm (i j l) (h : D.P.root l = D.P.root i + D.P.root j) : m i + m j ≤ m l := by
    refine le_of_eq ?_
    change D.P.root' i μ + D.P.root' j μ = D.P.root' l μ
    rw [hroot', hroot', hroot', h, map_add]
  obtain ⟨N₀, hN₀⟩ := exists_hasLevel ρ U
  obtain ⟨a, ha⟩ := exists_hasLevel ρ (D.tpow (ofAdd μ))
  obtain ⟨a', ha'⟩ := exists_hasLevel ρ (P.loopPoint (0 + μ))
  refine ⟨N₀, fun N hN => ?_⟩
  have hU : OneLabel.HasLevel ρ N U := hN₀ N hN
  obtain ⟨h', _⟩ := (exists_orbitLoop D R hroot hev htor b hlpos ρ 0 μ hm fun i _ => le_rfl).1
    (N + (a + a')) (hasLevel_iff_isBounded.1 (ha' _ (by omega)))
  have hi : IsImmersion (windowPoint hU) :=
    isImmersion_windowPoint_of_mul (ha (a + a') (by omega)) hU h' le_rfl
  have : Finite (D.OrbitIndex b m 0) := inferInstance
  have : Algebra.Smooth k A := ⟨inferInstance, inferInstance⟩
  let f : algebraSpec k A ⟶ ambientSmooth ρ N := ObjectProperty.homMk (loopPointOver hU)
  have hf : IsImmersion f.hom.left := hi
  obtain ⟨M, hM, hoff, hfib, ⟨j⟩, hz⟩ :=
    exists_exponentialComplex hE hX hloc hpull he f (D.orbitCharacter b m 0 k)
  obtain ⟨W, hW, iW, ⟨i⟩, hW'⟩ := exists_crystal_of_immersed hU hz
  refine ⟨M, W, hM, hoff _ (TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun x hx =>
    hx (range_loopPointOver_subset hH P hU le_rfl ⟨x, rfl⟩))), fun h => ?_, ⟨?_, ?_⟩, hW, iW⟩
  · let φ : CommAlgCat.of k A ⟶ .of k k := CommAlgCat.ofHom (MvPolynomial.aeval 0)
    refine hfib φ ?_
    have e : (algSpec (.of k)).map φ.op ≫ f.hom = ρ.loopPoint N (1 : LoopGroup k H k) := by
      have h₁ : pointsMap k H (mapCoeffAlgHom φ.hom) U = 1 := by
        rw [map_mul, D.constantLoop_tpow_zero, map_one, mul_one]
        exact D.map_orbitLoop_zero b m 0
      exact Over.OverMorphism.ext ((map_windowPoint hU φ.hom).trans
        ((windowPoint_eq_loopPoint (hU.map φ.hom)).trans
          (congrArg (fun g => (ρ.loopPoint N g).left) h₁)))
    exact (congrArg (fun g => IsZero ((derivedInverseImage g).obj _)) e).mpr h
  · have κ {Z Z' : ClassicalPrestack k} (F : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory)
        (N : Crystals Z') : (colourPullback (deRhamMap F)).obj ((toSheafColours _).obj N) ≅
          (toSheafColours _).obj ((crystalPullback F).obj N) :=
      (InfinityCat.Operators.underlyingToColoursIso
        (isSymmetricMonoidalFunctor_pullback (deRhamMap F))).app N
    exact ⟨κ (orbitPoint D b m 0) W ≪≫ (toSheafColours _).mapIso (i ≪≫ j) ≪≫ (κ _ _).symm⟩
  · exact ⟨W, hW', ⟨Iso.refl _⟩⟩

end SatakeTheory.MainEquivalence

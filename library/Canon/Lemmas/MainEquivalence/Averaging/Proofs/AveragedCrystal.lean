import Canon.Lemmas.MainEquivalence.Averaging.BasePointAverage
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.AveragedComplexes
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.AveragedFamily
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.SatakeTower
import Canon.Lemmas.MainEquivalence.Averaging.Proofs.WhittakerComplex

/-!
# The average of the Whittaker crystal of the orbit of the origin

The arcs of a group act on the crystals on its affine Grassmannian.  The Whittaker crystal of the
orbit of `1`, moved by the jets of large order and extended by zero along an immersion of the jets
into a smooth proper scheme, has a universal arrow to the pullback of a crystal on the affine
Grassmannian.  This average is built from shifted crystals of the Satake category, which start with
a nonzero object.

## Main results

* `SatakeTheory.MainEquivalence.exists_averagedTower`: averages of complexes.
* `SatakeTheory.MainEquivalence.exists_averagedCrystal`: the average of the Whittaker crystal.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedCategory DerivedGeometry HopfAlgebra
  LanglandsTheory LanglandsTheory.CrystalPoint LanglandsSpectral LanglandsStatement Pretriangulated
  SatakeTheory.OneLabel
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (affineLine ofFunctorMap restrictPointsι)
open DerivedGeometry.Prestack (QCoh)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.Kashiwara (avoiding)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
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
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
    ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)

include hH hE hloc hpull hLE

/-- **The average of a complex on the affine Grassmannian** over the arcs is built from crystals of
the Satake category. -/
theorem exists_averagedTower [Algebra.Smooth k H] {N : ℕ}
    {M : DerivedCategory (DModule (ambientSmooth ρ N).obj)} {W : Crystals (framedChains k H 1)}
    (hM : holonomicComplexes (ambientSmooth ρ N).obj
        ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M))
    (hoff : ∀ n, IsZeroOn ((homologyFunctor _ n).obj
        ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M))
          (latticeLocus ρ N N).compl)
    (h0 : ¬ IsZero ((jetAverage ρ N).obj
        ((isQuasicoherentDModule (ambientSmooth ρ N).obj).ι.mapDerivedCategory.obj M)))
    (hWoff : ZeroOver {x | (framedToLoops k H 1).obj x ∈ Kashiwara.avoiding _ {Q | ofLevel
        (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}} W)
    (iW : Nonempty ((crystalPullback (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
        lineLevel_of_hom)).obj W ≅
          (crystalPullback (framedLinePoint ρ N).functor).obj ((E (ambientSmooth ρ N)).obj M))) :
    ∃ (Q : Over (Spec (CommRingCat.of k))) (_ : Smooth Q.hom) (_ : IsProper Q.hom)
      (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj
        (.of k (JetAlgebra k H (2 * N)))) (_ : IsImmersion v.left)
      (K : Crystals ((schemePrestack Q).prod (framedChains k H 1)))
      (V : ℕ → ρ.SatakeCategory P) (S : ℕ → Crystals (framedChains k H 1)) (n : ℕ) (c : ℤ),
      Nonempty ((crystalPullback (timesMap (ofFunctorMap (coyonedaEquiv.symm v))
          (framedChains k H 1))).obj K ≅
        (crystalPullback ((LoopFamily.ofLoop (ArcGroup.toLoopGroup k H _
          (jetArc (AlgHom.id k _)))).translate 1)).obj W) ∧
      ZeroOver (avoiding _ {x | ∃ z, Nonempty
        ((timesMap (ofFunctorMap (coyonedaEquiv.symm v)) (framedChains k H 1)).obj z ⟶ x)}) K ∧
      (∃ η : K ⟶ (crystalPullback (prodSnd _ _)).obj (S 0),
        (crystalPullback (prodSnd _ _)).IsUniversalArrowTo η) ∧
      IsZero (S (n + 1)) ∧ ¬ IsZero (V 0) ∧
      ∀ i : ℕ, ∃ (f : ((grassmannianCrystal L).obj (V i))⟦c - i⟧ ⟶ S i) (g : S i ⟶ S (i + 1))
        (h : _), Triangle.mk f g h ∈ distTriang _ := by
  obtain ⟨Q, hQ, hQ', v, hv, R, K₀, hb, hS, h0', hR, iK, hK, hKU, η, hη⟩ :=
    exists_jetAveragedComplex hE hloc hpull hH P hM hoff h0
  obtain ⟨V, S, n, c, hS₀, iS, hSn, hV, hT⟩ := exists_satakeTower hH hE hLE hb hS h0'
  obtain ⟨K, jK, hK', hη'⟩ := exists_averagedFamily hH P v hWoff iW hS₀ iS hR hKU hK iK hη
  exact ⟨Q, hQ.1, hQ', v, hv, K, V, S, n, c, jK, hK', hη', hSn, hV, hT⟩

include hX in
/-- **The average of the Whittaker crystal of the orbit of the origin** over the arcs is built from
crystals of the Satake category. -/
theorem exists_averagedCrystal
    {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
    (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
    (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
    (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (μ : X →+ ℤ)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e) :
    ∃ (A : CommAlgCat.{u} k) (_ : Algebra.Smooth k A) (a : ArcGroup k H A)
      (Q : Over (Spec (CommRingCat.of k))) (_ : Smooth Q.hom) (_ : IsProper Q.hom)
      (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj A) (_ : IsImmersion v.left)
      (W : Crystals (framedChains k H 1))
      (K : Crystals ((schemePrestack Q).prod (framedChains k H 1)))
      (V : ℕ → ρ.SatakeCategory P) (S : ℕ → Crystals (framedChains k H 1)) (n : ℕ) (c : ℤ),
      IsWhittakerCrystal D b (fun i => D.P.root' i μ) ((toSheafColours _).obj (hoObj e)) 0
        ((toSheafColours _).obj W) ∧
      Nonempty ((crystalPullback (timesMap (ofFunctorMap (coyonedaEquiv.symm v))
          (framedChains k H 1))).obj K ≅
        (crystalPullback ((LoopFamily.ofLoop (ArcGroup.toLoopGroup k H A a)).translate 1)).obj W) ∧
      ZeroOver (avoiding _ {x | ∃ z, Nonempty
        ((timesMap (ofFunctorMap (coyonedaEquiv.symm v)) (framedChains k H 1)).obj z ⟶ x)}) K ∧
      (∃ η : K ⟶ (crystalPullback (prodSnd _ _)).obj (S 0),
        (crystalPullback (prodSnd _ _)).IsUniversalArrowTo η) ∧
      IsZero (S (n + 1)) ∧ ¬ IsZero (V 0) ∧
      ∀ i : ℕ, ∃ (f : ((grassmannianCrystal L).obj (V i))⟦c - i⟧ ⟶ S i) (g : S i ⟶ S (i + 1))
        (h : _), Triangle.mk f g h ∈ distTriang _ := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨N₁, h₁⟩ :=
    exists_whittakerComplex (ρ := ρ) hH hE hX hloc hpull R hroot hev htor hlpos μ he
  obtain ⟨N₂, h₂⟩ := exists_forall_not_isZero_jetAverage ρ hH P
  let N := max N₁ N₂
  obtain ⟨M, W, hM, hoff, h0, hW, hWoff, iW⟩ := h₁ N (le_max_left _ _)
  obtain ⟨Q, hQ, hQ', v, hv, K, V, S, n, c, h⟩ := exists_averagedTower hH hE hloc hpull hLE hM hoff
    (h₂ N (le_max_right _ _) _ hM h0) hWoff iW
  exact ⟨.of k (JetAlgebra k H (2 * N)), JetAlgebra.smooth k H (2 * N), jetArc (AlgHom.id k _), Q,
    hQ, hQ', v, hv, W, K, V, S, n, c, hW, h⟩

end SatakeTheory.MainEquivalence

import Canon.Lemmas.MainEquivalence.Averaging.Proofs.AveragedCrystal
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ConstantKernel
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.GivenWeights
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.ValueHomology
import Canon.Lemmas.MainEquivalence.RaisedValues.SatakeSums
import Canon.Lemmas.MainEquivalence.TStructure.Pieces
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledPairings

/-!
# One representation raises the bound of what is killed

## Main results

* `SatakeTheory.MainEquivalence.exists_raises`: at a crystal that is killed at a point the values of
  one representation lie in higher degrees than those of all others.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement Limits
  LanglandsSpectral DerivedGeometry SSet LanglandsTheory MonoidalCategory
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (QCoh SheafClasses sheafClass pullbackClass)
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Tori
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

/-- **One representation raises the bound of what is killed.**  At a crystal that is killed at a
point with the character of `μ` the values of one representation, read on charts with a section on
the disc there, lie in higher degrees than those of all others. -/
theorem exists_raises {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)]
    (hHd : IsReductive k Hd) {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS.1 hG a) {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
    (ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t) (θ : CanonicalSquareRoot X.hom) {ι : Type u}
    [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
    (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hD : D.torus = P.torus) {β : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ β.IsPos i) (μ : Λ →+ ℤ) :
    ∃ O₀ : RepresentationSheaf X η,
      (∃ (V : FDComod.{u, u} k Hd) (c : SheafClasses BG), Nontrivial V ∧
        IsRepresentationClass η (degreeZero V) c ∧
          sheafClass O₀.1 = pullbackClass (entryValue X BG ⟨0⟩) c) ∧
      ∀ T, killedAt L ht D β (fun i => D.P.root' i μ) T → ∀ (w : FramedChart L (x ⟨0⟩)) c,
        vanishBelow (satakeAt η a x) (chartValues L w.1) c T → ∀ n ≤ c,
          IsZero ((chartValues L w.1).obj (((satakeAt η a x O₀).obj T)⟦n⟧)) := by
  have (Y : Over (Spec (CommRingCat.of k))) :
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) := .standard _
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  have := hHd.1
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  have : InnerFibration (automorphicFamily.proj k H X) :=
    (InfinityCat.isCoCartesianFibration_fullSubfamily hq (isPushforwardClosed_isHalfTwisted hH)).1
  have hL := (leftFibrations_chains (X := X) hH).1
  obtain ⟨𝒜⟩ := nonempty_halfFormAtlas θ
  obtain ⟨F⟩ := nonempty_adjointForm hH
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, hred⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨C⟩ := nonempty_constructedSatake hH 𝒜 F hL hHd hE hloc hpull hEc hE₀ hext hdual hη
  have hK := C.crystal_eq
  have := MatrixRealisation.isSemisimpleCategory_satakeCategory_of_level hH _ _ C.isSum
  obtain ⟨e, he⟩ := exists_isExponentialCrystal (k := k)
  obtain ⟨A, _, b, Q, _, _, v, _, W, K₁, V, R', N, d, hW, hK₁, hK₁', hκ, hR, hV₀, hRV⟩ :=
    exists_averagedCrystal hH hE hred hloc hpull hK R hroot hev hD hlpos μ he
  choose V' hV' i using exists_baseCrystal_iso hH hE hK C.isSelfDual hloc hpull
  have hsum i :=
    MatrixRealisation.isSumOfIntersectionCohomology_of_level hH _ _ C.isSum (V' (V i))
  obtain ⟨l, U, hl, hU, ⟨r⟩⟩ := (hsum 0).exists_retract fun h => hV₀ (hV' _ h)
  obtain ⟨O, hO, hO'⟩ := exists_representationSheaf_of_isDominant hH hHd hdual hη hS hl
  refine ⟨O, hO, fun T hT w c hc n hn => ?_⟩
  obtain ⟨G, _, hG', σ, Θ, hΘ, hΨ₀⟩ := exists_valueHomology hH hHd hη hS ha ht 𝒜 F hL
    (fun W μ hW hμ => ⟨_, C.isIntersectionCohomologySystem μ W hW hμ, C.isKernelUpToLine hHd hE₀ hE
      hloc hpull hext.takesExternalFunctors hη hS hW⟩) w T
  have := additive_baseCrystal (fun Y => (hE Y).isEquivalence) hK
  have hw : Algebra.Smooth k ((squareRootGerbe L).p.obj w.1.1) := w.1.2.1
  obtain ⟨Ψ, hΨ⟩ := exists_hasKernel (𝟙 _)
    (isUniversallyLeftAdjointable_prodSnd hH (sliceBase w.1.1))
    ((colourPullback (deRhamMap (prodFst _ _))).obj ((toSheafColours _).obj (R' 0)))
  have h₀ := isZero_average_of_killedAt hH 𝒜 F hG hL R hroot hev hD hlpos he (fun i j l h => by
      simp [RootPairing.root', h]) hW σ hΘ hT b v (Iso.refl _) hK₁ hK₁' hκ hΨ
  have hV (j : ℕ) (_ : j ≤ N) (n : ℤ) (hn : n < c) :
      IsZero (G.obj (((grassmannianCrystal C.crystals).obj (V j))⟦n⟧)) := by
    refine IsZero.of_iso ((hsum j).isZero_obj (baseCrystal C.crystals ⋙ shiftFunctor _ n ⋙ G)
      fun l U hl hU => ?_) ((shiftFunctor _ n ⋙ G).mapIso (i (V j)).some.symm)
    obtain ⟨O, -, hO⟩ := exists_representationSheaf_of_isDominant hH hHd hdual hη hS hl
    exact (hG' hl (fun hM => hO hM _) hU n).2 (hc O n hn)
  have h₁ := isZero_shift_of_graded_pieces (G := G) hR (fun i _ => hRV i) (hΨ₀ (R' 0) Ψ hΨ h₀) hV hn
  exact (hG' hl (fun hM => hO' hM _) hU n).1
    (.of_mono (r.map (baseCrystal C.crystals ⋙ shiftFunctor _ n ⋙ G)).i
      (h₁.of_iso ((shiftFunctor _ n ⋙ G).mapIso (i (V 0)).some)))

end SatakeTheory.MainEquivalence

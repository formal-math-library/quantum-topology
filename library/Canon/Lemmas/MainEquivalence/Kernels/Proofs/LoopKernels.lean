import Canon.Lemmas.MainEquivalence.Kernels.LoopPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BundleCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CanonicalArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ChangedArrows
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ConstantColours
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.MiddleRoot
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairKernels
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairLoops
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SecondStep
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.SatakeColours

/-!
# Hecke functors on loops

Changes of a bundle on a curve by loops at a point make crystals on bundles into crystals on loops.
The Hecke functor at the point of a representation becomes the functor with the kernel that the
geometric Satake equivalence gives, on pairs of loops.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pairKernel_iso`: the colour on the second of two changes.
* `SatakeTheory.MainEquivalence.exists_hasKernel_loopValue`: the Hecke functor on loops.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Simplicial
  LanglandsStatement LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
  InfinityCat SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre
  SatakeTheory.OneLabel SatakeTheory.OpenWindow SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct fiberProductFst fiberProductSnd
  elementsProj)
open DerivedGeometry.Prestack (QCoh)
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {hH : HopfAlgebra.IsReductive k H}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {F : AdjointForm k H} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  {b : (squareRootGerbe L).obj} {σ : DiscSection (x ⟨0⟩) ((squareRootGerbeProj L).obj b)}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}

/-- The crystals on loops that half-twisted crystals give, on the points with canonical roots. -/
theorem IsLoopValue.nonempty_iso {Θ} (hΘ : IsLoopValue hH 𝒜 F hG ht σ hL Θ) :
    Nonempty ((Θ ⋙ toSheafColours _) ⋙
        colourPullback (deRhamMap (timesMap (canonicalLoops hH 𝒜 F ht) (sliceBase b))) ≅
      (ofHalfTwisted L ⋙ toSheafColours _) ⋙ colourPullback (deRhamMap
        (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL))) := by
  obtain ⟨l⟩ := hΘ
  let I {U V : Prestack k} (φ : U ⟶ V) :
      toSheafColours V ⋙ colourPullback φ ≅ Prestack.sheafPullback φ ⋙ toSheafColours U :=
    Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback φ)
  exact ⟨Functor.isoWhiskerLeft Θ (I _) ≪≫ Functor.isoWhiskerRight l (toSheafColours _) ≪≫
    Functor.isoWhiskerLeft (ofHalfTwisted L) (I _).symm⟩

variable (hH 𝒜 F hG σ hL) in
/-- The last bundle of a change has the constant tuple of points. -/
def changeTuple : (changeChain hH 𝒜 F hG (e := id) σ hL).comp
      (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ⟶
    (modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL).comp
      (withConstant x (squareRootGerbe L)) :=
  invTransformation (BasedCategory.whiskerLeft ((modifiedChain hH 𝒜 F hG (e := id) σ hL).comp
    (elementsProj _ _)) (constantTupleAt x (rootFunctor L (finish _)) _))

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {V₀ : FDComod.{u, u} k Hd} {A : HoCrystals (loopPrestack k H (Fin 2))}
  (hA : IsKernelUpToLine hL η S V₀ ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj A))

include hA

/-- **The colour of a representation on the second of two changes** of a bundle is the crystal of
the pair of loops. -/
theorem nonempty_pairKernel_iso {v : (representationFamily X BG : SSet.{u + 1}) _⦋0⦌}
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V₀) v)
    {v₀ : partPoints (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (Limits.pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (Limits.pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀)
    (h₀ : (S.app _ v).1 = ⟨_, v₀, hv₀⟩)
    {V : ((grassmannianGerbeAt (H := H) (x ⟨0⟩)).prod
          ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase b))).toBasedCategory ⥤ᵇ
        (fiberProduct (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1)))
          ((changeChain hH 𝒜 F hG (e := id) σ hL).comp (lastTuple L id))).toBasedCategory}
    {W : ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod
      (sliceBase b))).toBasedCategory ⥤ᵇ
        (rootedCurveFibre L (twoSteps.{u} (id : Fin (0 + 1) → Fin (0 + 1)))).toBasedCategory}
    (ω : W.comp (rootedCurveTransport L (secondStep (id : Fin (0 + 1) → Fin (0 + 1)))) ⟶
      ((timesMap (canonicalFibreι hH 𝒜 F (x ⟨0⟩)) _).comp V).comp (fiberProductFst _ _))
    (i₀ : W.comp (firstChain (id : Fin (0 + 1) → Fin (0 + 1)) L) ⟶
      (firstPointOfPair _ _).comp (changeChain hH 𝒜 F hG (e := id) σ hL))
    (i₁ : W.comp (rootedCurveTransport L (joinedStep (id : Fin (0 + 1) → Fin (0 + 1)))) ⟶
      (fiberProductSnd _ _).comp (changeChain hH 𝒜 F hG (e := id) σ hL))
    {q : ∀ z, b ⟶ (rootFunctor L (GlobalCut.start _)).obj (W.obj z)}
    (hq₀ : ∀ z, (q z ≫ (firstStart L (id : Fin (0 + 1) → Fin (0 + 1))).toNatTrans.app (W.obj z)) ≫
      (rootFunctor L (GlobalCut.start _)).map (i₀.toNatTrans.app z) =
        ((modifiedChain hH 𝒜 F hG (e := id) σ hL).obj ((firstPointOfPair _ _).obj z)).2)
    (hq₁ : ∀ z, (q z ≫ (joinedStart L (id : Fin (0 + 1) → Fin (0 + 1))).toNatTrans.app (W.obj z)) ≫
      (rootFunctor L (GlobalCut.start _)).map (i₁.toNatTrans.app z) =
        ((modifiedChain hH 𝒜 F hG (e := id) σ hL).obj ((fiberProductSnd _ _).obj z)).2)
    {G : ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod
      (sliceBase b))).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory}
    (θ₀ : G.comp (framedRestrict k H ![(0 : Fin 2)]) ⟶
      (fiberProductFst _ _).comp (canonicalLoops hH 𝒜 F ht))
    (θ₁ : G.comp (framedRestrict k H ![(1 : Fin 2)]) ⟶
      ((fiberProductSnd _ _).comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht)) :
    Nonempty ((colourPullback (deRhamMap (((timesMap (canonicalFibreι hH 𝒜 F (x ⟨0⟩)) _).comp
        V).comp (fiberProductFst _ _)))).obj
          ((toSheafColours _).obj (hoObj (chainSheaf hG hv₀ (e := id)))) ≅
      (colourPullback (deRhamMap G)).obj
        ((colourPullback (deRhamMap (OneLabel.lastPair k H))).obj ((toSheafColours _).obj A))) := by
  let ι := timesMap (canonicalFibreι hH 𝒜 F (x ⟨0⟩))
    ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase b))
  let β := BasedCategory.whiskerRight ω (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ≫
    BasedCategory.whiskerLeft (ι.comp V) (pairTransformation _ _) ≫
      BasedCategory.whiskerLeft ((ι.comp V).comp (fiberProductSnd _ _))
        (changeTuple hH 𝒜 F hG σ hL)
  obtain ⟨j₀⟩ := nonempty_colourPullback_iso ω
  obtain ⟨j₁⟩ := nonempty_chainSheaf_iso hG hL hA hv hv₀ h₀
    (W.comp (rootedCurveTransport L (secondStep (id : Fin (0 + 1) → Fin (0 + 1)))))
    (y := ((ι.comp V).comp (fiberProductSnd _ _)).comp (modifiedRoot hH 𝒜 F hG (e := id) σ hL)) β
  obtain ⟨j₂⟩ := nonempty_rootedCrystals_secondStep_iso hH 𝒜 F hG (m := 0) (e := id) (x := x) σ hL
    ht W (p₀ := firstPointOfPair _ _) (p₁ := fiberProductSnd _ _) i₀ i₁ q hq₀ hq₁ G θ₀ θ₁
  exact ⟨j₀.symm.app _ ≪≫ j₁ ≪≫ (toSheafColours _).mapIso (j₂.app A) ≪≫
    (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback
      (deRhamMap (G.comp (OneLabel.lastPair k H))))).symm.app A ≪≫
        eqToIso (colourPullback_deRhamMap_comp_obj G (OneLabel.lastPair k H) _)⟩

/-- **The Hecke functor of a representation on loops** has the kernel of the representation. -/
theorem exists_hasKernel_loopValue
    {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S}
    {a : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
      (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
        halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ha : IsColourValue hS hG a)
    {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V₀)
      ((fromSpreadSheaves X BG 0).app _ O).1) {Θ} (hΘ : IsLoopValue hH 𝒜 F hG ht σ hL Θ) :
    ∃ Φ, HasKernel (deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) (sliceBase b)))
        (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) (sliceBase b)))
        ((colourPullback (deRhamMap (prodFst _ (sliceBase b)))).obj ((colourPullback
          (deRhamMap (OneLabel.lastPair k H))).obj ((toSheafColours _).obj A))) Φ ∧
      Nonempty (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
        (actionAtPoint a x O) ⋙ Θ ⋙ toSheafColours _ ≅ Θ ⋙ toSheafColours _ ⋙ Φ) := by
  obtain ⟨v₀, hv₀, h₀⟩ := exists_colourSection
    ((fibreMap S hS.choose _).app _ ((fromSpreadSheaves X BG 0).app _ O))
  obtain ⟨V, hV, ⟨ν⟩, W, ω, i₀, i₁, q, hq₀, hq₁⟩ := exists_modifiedSteps hH 𝒜 F hG (e := id) σ hL
  obtain ⟨η', hη'⟩ := exists_gluedArrow hH 𝒜 F hG σ hL ha O hv₀ h₀ hV ν
  obtain ⟨G, ⟨θ₀⟩, ⟨θ₁⟩⟩ := exists_framedPair
    (Z := (canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod ((canonicalFibre hH 𝒜 F (x ⟨0⟩)).prod (sliceBase b)))
    ((fiberProductFst _ _).comp (canonicalLoops hH 𝒜 F ht))
    (((fiberProductSnd _ _).comp (fiberProductFst _ _)).comp (canonicalLoops hH 𝒜 F ht))
  obtain ⟨e⟩ := nonempty_pairKernel_iso hA hO hv₀ h₀ ω i₀ i₁ hq₀ hq₁ θ₀ θ₁
  let ρ := modifiedRoot hH 𝒜 F hG (e := (id : Fin (0 + 1) → Fin (0 + 1))) σ hL
  let β : (V.comp (fiberProductFst _ _)).comp (lastTuple L (id : Fin (0 + 1) → Fin (0 + 1))) ⟶
      (fiberProductSnd _ _).comp ((changeChain hH 𝒜 F hG (e := id) σ hL).comp (lastTuple L id)) :=
    BasedCategory.whiskerLeft V (pairTransformation _ _) ≫ BasedCategory.whiskerRight ν
      ((changeChain hH 𝒜 F hG (e := id) σ hL).comp (lastTuple L id))
  let ω' : ((timesMap (canonicalFibreι hH 𝒜 F (x ⟨0⟩)) _).comp
      (V.comp (fiberProductFst _ _))).comp (startRoot L) ⟶ (firstPointOfPair _ _).comp ρ :=
    invTransformation (BasedCategory.whiskerRight ω (startRoot L)) ≫
      BasedCategory.whiskerLeft W (middleRoot L id) ≫
        BasedCategory.whiskerRight i₀ (rootFunctor L (finish _))
  obtain ⟨ζ, hζ⟩ := exists_canonicalArrow hH ha O hv₀ h₀ 𝒜 F β hη' ω' e
  obtain ⟨l⟩ := hΘ.nonempty_iso
  have := fun Y : Prestack k => Prestack.quasicategory_qcoh Y
  let s := Functor.isoWhiskerLeft (ofHalfTwisted L ⋙ toSheafColours _) (Functor.isoWhiskerRight
    (eqToIso (colourPullback_deRhamMap_comp (firstPointOfPair (canonicalFibre hH 𝒜 F (x ⟨0⟩))
      (sliceBase b)) ρ).symm) (tensorRight ((colourPullback (deRhamMap G)).obj
        ((colourPullback (deRhamMap (OneLabel.lastPair k H))).obj ((toSheafColours _).obj A)))))
  exact exists_hasKernel_of_pairs hH θ₀ θ₁
    (isEquivalence_colourPullback_deRhamMap
      (isEquivalence_dmodPullback_canonicalLoops hH 𝒜 F ht (sliceBase b)))
    (isEquivalence_colourPullback_deRhamMap
      (isEquivalence_dmodPullback_pairLoops hH 𝒜 F ht G θ₀ θ₁))
    (T := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted L)
      (actionAtPoint a x O)) l (η := s.hom ≫ ζ)
    fun M => (Functor.IsUniversalArrowTo.precomp_iff (s.hom.app M) _).2 (hζ M)

end SatakeTheory.MainEquivalence

end

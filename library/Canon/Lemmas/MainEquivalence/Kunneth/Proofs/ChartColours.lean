import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.BundleCoordinates
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CarriedColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RestrictedValues
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleSigns
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ChartTensors
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.CoordinateMaps
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.FactorEdges
import Canon.Lemmas.MainEquivalence.Kunneth.RatioRoots
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.VacuumCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vacuum.LinesOnAtlas

/-!
# Coefficients in one factor carry the colours of the other

Let a group be the product of two.  An invertible sheaf on an affine space of bundles of the second
factor, with roots of a line, gives a functor from half-twisted crystals for the product to those
for the first factor: the maps from the sheaf.  It carries the colours of the first factor.

## Main results

* `MainEquivalence.carriesColours_of_chart`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra DerivedGeometry SSet LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory SatakeTheory.Tori Simplicial Opposite Limits InfinityCat
  SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open scoped MonObj

noncomputable section

namespace MainEquivalence

open VacuumUnique (IsMapsAlong rootMap rootSpace isTensorWith_pullback_unit)

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ Hd Hd₁ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {φ : H →ₐc[k] H₁}
  (h₁ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₁ : H₁ →ₐ[k] H) = 𝟙 (hopfGroup k H₁))
  (h₂ : algHomEquivSpec (φ : H →ₐ[k] H₁) ≫ algHomEquivSpec (φ₂ : H₂ →ₐ[k] H) =
    (1 : hopfGroup k H₁ ⟶ hopfGroup k H₂))
  (h₂' : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
    (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂))
  (p : LieProduct φ₁ φ₂) {ρ : LieRetraction φ} (hρ : ρ.map = lieMap φ₁) (hH₁ : IsReductive k H₁)
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  -- the lines
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {L : StackLine (bunStack X (hopfGroup k H))} (hL₁ : IsDetLine L₁)
  {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory}
  (θ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
    (L.pullback F))
  (α : BasedFunctor.id _ ⟶
    (ClassicalPrestack.prodLift (bunHopfMap X φ₁) (bunHopfMap X φ₂)).comp F)
  -- the chart
  {a : SquareRootPoint L₂} (ha : HasTrivialLine a.point) {n : ℕ}
  (σ : CommAlgCat.of k (MvPolynomial (Fin n) k) ≅ (squareRootGerbe L₂).p.obj a)
  {x ε : (QCoh (rootSpace a).deRham : SSet.{u + 1}) _⦋0⦌}
  (hx : IsTensorWith x (SSet.const ε : Δ[0] ⟶ QCoh (rootSpace a).deRham)
    (SSet.const (structureSheaf (rootSpace a).deRham)))
  {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₁}
  (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) (rootSpace a)))
    ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L₁) (rootSpace a)))).app _ ε)
    ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot θ (rootMap a))))
    (κ ≫ (halfTwisted L₁).ι))
  -- the colours
  [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Q₁ : Pinning k H₁ Λ₁} {Q : Pinning k H Λ}
  {Qd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Qd : Pinning k Hd (Module.Dual ℤ Λ)} {f : Λ →+ Λ₁}
  {φd : Hd₁ →ₐc[k] Hd} (hφ : SplitsArcs φ X) (hk : KeepsPositions Q₁ Q φ f)
  (hi : IsIntegralHom (isogenyHom φ).left)
  (hw : KeepsHighestWeights Qd Qd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
  (hd₁ : IsReductive k Hd₁) (hd : IsReductive k Hd) (hdual : Q.IsDual Qd) {W W₁ : Prestack k}
  {η₁ : classifyingPoints k Hd₁ ⟶ W₁.obj} {η₀ : classifyingPoints k Hd ⟶ W.obj}
  (hη₁ : IsClassifyingStack k Hd₁ η₁) (hη₀ : IsClassifyingStack k Hd η₀) {r : W ⟶ W₁}
  (hr : IsInducedClassifyingMap φd η₀ η₁ r)
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap Q.toBorelTorus Qd.toBorelTorus η₀ S)
  {S₁ : representationFamily X W₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  (hS₁ : PreservesValuesAndColimits (representationFamily.proj X W₁)
    (automorphicFamily.proj k H₁ X) S₁)
  (h : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁
    (representationRestriction X r ≫ S ≫ isogenyPullback (ρ.detTransfer hH₁ hH) X))

include h₁ h₂ h₂' p hρ hL₁ α ha σ hx hκ hφ hk hi hw hd₁ hd hdual hη₁ hη₀ hr hS hS₁ h

/-- **Coefficients in one factor of a product carry the colours of the other factor.** -/
theorem carriesColours_of_chart : CarriesColours (representationRestriction X r ≫ S) S₁ κ := by
  intro χ hχ
  have : Module.Invertible ((bunStack X (hopfGroup k H₂)).p.obj a.point) a.root := a.invertible
  obtain ⟨s, hs⟩ := CoarseFunctor.exists_span_singleton_of_iso
    (A := (bunStack X (hopfGroup k H₂)).p.obj a.point) σ.symm a.root
  let d := p.detExtension hH₁ hH (BunPoint.torsor a.point)
  let e := CommAlgCat.algEquivOfIso σ
  have hχ₁ := d.isDetRatio_zeroRatio (rootExtension θ α hs) e hL₁ χ
  obtain ⟨w⟩ := d.nonempty_ratioRoot (rootExtension θ α hs) e hH₁ hχ₁ hχ fun _ _ _ => rfl
  obtain ⟨t, ht, hc, hu, hl, hn, _, _, _, _, hxy, hκ', hT, hm⟩ :=
    exists_chartTensor θ α hs e hχ₁ hχ w hH₁ hH hx hκ
  have hE := areNaturallyEquivalentOver_halfTwisted_bundleFunctor h₁ h₂ p hρ hH₁ hH ha e
    (representationRestriction X r ≫ S)
  obtain ⟨Ψ, hΨ, hΨe, hΨl, hΨc, hΨm⟩ := exists_plainMap_of_coordinates hH₁ hH hS₁
    (preservesValuesAndColimits_comp (preservesValuesAndColimits_representationRestriction X r)
      hS.1) (chartCoordinates e) ht (areNaturallyEquivalentOver_keepColours e hχ₁ hχ w hE hH₁ h hc)
    (fun z hz => hn z (isHalfTwistedDatum_heckeBundleFunctor e hχ₁ hχ w hz))
    (isCoCartesianEdge_plainPart_restriction e hχ₁ hχ w hE h₂' hφ hk hi hw hH₁ hH hd₁ hd hdual hη₁
      hη₀ hr hS ht hu) hl hxy hκ' hT hm
  have := (isCoCartesianFibration_representationFamily X W₁).1
  exact ⟨_, hχ₁, Ψ, hΨ, hΨe, hΨl, hΨc ▸ PointDModules.areNaturallyEquivalentOver_self _ _, hΨm⟩

end MainEquivalence

end

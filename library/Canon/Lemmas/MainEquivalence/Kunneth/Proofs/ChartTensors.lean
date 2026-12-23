import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CoordinateTensor
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleEdges
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ChartRoots
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PushedBundles

/-!
# Products with a chart and with a sheaf on it

Sheaves on the chains of Hecke actions of a product of groups pull back to the chains of the first
factor with a point of a chart for the second.  Here they are multiplied by an invertible sheaf on
the chart.  Over the module without labels this is the inverse image along the product of roots with
the chart, multiplied by this sheaf; so its direct image is known on half-twisted crystals on
bundles.

## Main results

* `MainEquivalence.exists_chartTensor`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  LanglandsStatement Simplicial
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open MonoidalCategory CartesianMonoidalCategory ClassicalLanglands HopfAlgebra InfinityCat
  LanglandsSpectral Limits SSet SatakeTheory SatakeTheory.MainEquivalence SatakeTheory.Tori LanglandsTheory
open SatakeTheory.CoarseFunctor.Frame (pointMorphism)
open DerivedGeometry.Prestack (underlyingPullback structureSheaf)
open MainEquivalence.VacuumUnique (IsMapsAlong isTensorWith_pullback_unit)

namespace MainEquivalence

variable {k H H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsMonHom (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))] [IsMonHom (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H))]
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {F : ((bunStack X (hopfGroup k H₁)).prod (bunStack X (hopfGroup k H₂))).toBasedCategory ⥤ᵇ
    (bunStack X (hopfGroup k H)).toBasedCategory}
  (θ : StackLine.Iso ((L₁.pullback (prodFst _ _)).tensor (L₂.pullback (prodSnd _ _)))
    (L.pullback F))
  (α : BasedFunctor.id _ ⟶ (prodLift (bunHopfMap X φ₁) (bunHopfMap X φ₂)).comp F)
  {r : (squareRootGerbe L₂).obj} {s : SquareRootPoint.root r}
  (hs : Submodule.span ((bunStack X (hopfGroup k H₂)).p.obj (SquareRootPoint.point r)) {s} = ⊤)
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] BunPoint.algebra (SquareRootPoint.point r))
  {χ₁ : RatioFamily.{u, u + 1} L₁} (hχ₁ : IsDetRatio χ₁) {χ : RatioFamily.{u, u + 1} L}
  (hχ : IsDetRatio χ)
  {d : DetExtension (hopfTransfer φ₁ φ₂ (BunPoint.torsor (SquareRootPoint.point r)))}
  (w : RatioRoot (rootExtension θ α hs) d χ₁ χ)
  (hH₁ : IsReductive k H₁) (hH : IsReductive k H)

include hH₁ hH in
/-- **Pullback to products with a chart, multiplied by an invertible sheaf on it**: on colours it is
the pullback, and it keeps universal edges, small colimits and half-twisted sheaves.  On
half-twisted crystals on bundles it is the inverse image along the product of roots with the chart,
multiplied by the sheaf. -/
theorem exists_chartTensor
    {x y : (Prestack.QCoh (schemePointsPrestack (pointSpec (X := squareRootGerbe L₂) r)).deRham :
      SSet.{u + 1}) _⦋0⦌}
    (hxy : IsTensorWith x (SSet.const y : Δ[0] ⟶ _) (SSet.const (structureSheaf _)))
    {κ : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted L₁}
    (hκ : IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) _))
      ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L₁) _))).app _ y)
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot θ (pointMorphism r))))
      (κ ≫ (halfTwisted L₁).ι)) :
    ∃ (t : globalHeckeSheaves χ hχ ⟶ coordinateFamily χ₁ hχ₁ n)
      (ht : t ≫ globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom =
        correspondenceFamily.proj (globalOperations χ hχ) (pullback.snd _ _) (moduleFamilyProj k)),
      t ≫ globalDatumSheaves.keepColours (keptCoordinates χ₁ hχ₁ n) (keptCoordinates_hom χ₁ hχ₁ n) =
        bundlePullback e hχ₁ hχ w ≫
          globalDatumSheaves.keepColours _ (keptCoordinates_hom χ₁ hχ₁ n) ∧
      (∀ a, IsUniversalEdge (globalDatumOperations _) (globalDatumAlgebras _) (moduleFamilyProj k)
          ((bundlePullback e hχ₁ hχ w).app _ a) →
        IsCoCartesianEdge (globalDatumSheaves.proj _) (t.app _ a)) ∧
      (∀ s, SSet.PreservesSmallColimits.{u} (fibreMap t ht s)) ∧
      (∀ z, IsHalfTwistedDatum (globalCoordinateSpace χ₁ hχ₁ n).hom
          ((bundlePullback e hχ₁ hχ w).app _ z) →
        IsHalfTwistedDatum (globalCoordinateSpace χ₁ hχ₁ n).hom (t.app _ z)) ∧
      ∃ (x' y' : (Prestack.QCoh ((squareRootGerbe L₁).prod (schemePointsPrestack
          (pointSpec (X := squareRootGerbe L₂) r))).deRham : SSet.{u + 1}) _⦋0⦌)
        (Q T : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh ((squareRootGerbe L₁).prod
          (schemePointsPrestack (pointSpec (X := squareRootGerbe L₂) r))).deRham),
        IsTensorWith x' (SSet.const y' : Δ[0] ⟶ _) (SSet.const (structureSheaf _)) ∧
        IsMapsAlong (deRhamMap (prodFst (squareRootGerbe L₁) _)) y' Q (κ ≫ (halfTwisted L₁).ι) ∧
        IsTensorWith x' Q T ∧
        AreNaturallyEquivalent ((halfTwisted L).ι ≫ bunSheaves χ hχ ≫ fibreMap t ht _)
          (T ≫ coordinateSheaves χ₁ hχ₁ (chartCoordinates e)) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨t, ht, hc, he, hm, hs', hn⟩ := exists_coordinateTensor hH₁ (chartCoordinates e) x
    (globalCoordinateMap (heckeBundleFunctor_toBase e hχ₁ hχ w)) (globalCoordinateMap_toAlgebras _)
    (globalCoordinateMap_operations _)
  have hW := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    ((squareRootGerbe L₁).prod (schemePointsPrestack
      (pointSpec (X := squareRootGerbe L₂) r))).deRham
  obtain ⟨T, hT⟩ := exists_isTensorWith hW ((dmodPullback (prodSnd (squareRootGerbe L₁) _)).app _ x)
    ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (timesRoot θ (pointMorphism r))))
  refine ⟨t, ht, hc, he, hs' (isCoCartesianFibration_globalHeckeSheaves hH χ hχ).1, hn, _, _, _, T,
    isTensorWith_pullback_unit hxy (deRhamMap (prodSnd (squareRootGerbe L₁) _)), hκ, hT, ?_⟩
  exact hm (P := globalHeckeSheaves.ofBunSheaves χ hχ) (areNaturallyEquivalent_timesRoot θ α hs e
    hχ₁ hχ w ((isAlgebraDatum_globalCoordinateSpace χ₁ hχ₁ n).isCoCartesianFibration hH₁).1) hT

end MainEquivalence

end

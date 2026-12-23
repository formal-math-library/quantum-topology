import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakeMap
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleEdges

/-!
# Representations of the dual of a factor on products of bundles

Let a group `G` be the product of two, and let a bundle of the second factor depend on a point of
affine space.  Let representations of the dual group of the first factor act on crystals on the
bundles of `G` by a Satake map of `G`.  The pullback to products of bundles of the first factor with
this bundle keeps the values of these actions, and its colours are those of the first factor.

## Main results

* `MainEquivalence.areNaturallyEquivalentOver_keepColours`: the colours.
* `MainEquivalence.isCoCartesianEdge_plainPart_restriction`: the values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra DerivedGeometry SSet LanglandsStatement LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke SatakeTheory SatakeTheory.Tori Simplicial Opposite Limits InfinityCat
  SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ Hd Hd₁ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  {φ₁ : H₁ →ₐc[k] H} {φ₂ : H₂ →ₐc[k] H}
  [IsIso (lift (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H)) (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {R : CommAlgCat.{u} k}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ testScheme R)}
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L : StackLine (bunStack X (hopfGroup k H))}
  {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {ℓ : LineExtension (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P) L₁ L}
  {d : DetExtension.{u, u + 1} (productTransfer (algHomEquivSpec (φ₁ : H₁ →ₐ[k] H))
    (algHomEquivSpec (φ₂ : H₂ →ₐ[k] H)) P)}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {χ : RatioFamily.{u, u + 1} L} (hχ₁ : IsDetRatio χ₁)
  (hχ : IsDetRatio χ) (s : RatioRoot ℓ d χ₁ χ) {φ : H →ₐc[k] H₁} {hφ : DetTransfer.{u, u + 1} φ}
  {W₁ W : Prestack k} {r : W ⟶ W₁}
  {S : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hE : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
    ((representationRestriction X r ≫ S) ≫ (automorphicFamily k H X).ι ≫ sheafFamily.pullback
      (coordinateMap (bundleFunctor_toBase e d)) (coordinateMap_toOperation _)
        (coordinateMap_toAlgebras _))
    (((representationRestriction X r ≫ S) ≫ isogenyPullback hφ X) ≫ (automorphicFamily k H₁ X).ι ≫
      datumSheaves.fromChains (coordinateSpace k H₁ X n).hom))
  {t : globalHeckeSheaves χ hχ ⟶ globalDatumSheaves (globalCoordinateSpace χ₁ hχ₁ n).hom}

include hE in
/-- **The colours of sheaves pulled back to products of bundles** are those of the factor. -/
theorem areNaturallyEquivalentOver_keepColours (hH₁ : IsReductive k H₁)
    {S₁ : representationFamily X W₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
    (hS₁ : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁
      (representationRestriction X r ≫ S ≫ isogenyPullback hφ X))
    (ht : t ≫ globalDatumSheaves.keepColours (keptCoordinates χ₁ hχ₁ n)
        (keptCoordinates_hom χ₁ hχ₁ n) =
      bundlePullback e hχ₁ hχ s ≫ globalDatumSheaves.keepColours _ (keptCoordinates_hom χ₁ hχ₁ n)) :
    AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      ((pullback.fst (globalAutomorphicFamily.keepColours χ hχ)
        (representationRestriction X r ≫ S) ≫ (globalAutomorphicFamily χ hχ).ι ≫ t) ≫
          globalDatumSheaves.keepColours (keptCoordinates χ₁ hχ₁ n) (keptCoordinates_hom χ₁ hχ₁ n))
      (((pullback.snd (globalAutomorphicFamily.keepColours χ hχ)
        (representationRestriction X r ≫ S) ≫ S₁) ≫ (automorphicFamily k H₁ X).ι) ≫
          datumSheaves.fromChains (coordinateSpace k H₁ X n).hom) := by
  have hq := (isChainDatum_coordinateSpace k H₁ X n).isCoCartesianFibration hH₁
  have := hq.1
  have e₁ : (pullback.fst (globalAutomorphicFamily.keepColours χ hχ)
      (representationRestriction X r ≫ S) ≫ (globalAutomorphicFamily χ hχ).ι ≫ t) ≫
        globalDatumSheaves.keepColours (keptCoordinates χ₁ hχ₁ n) (keptCoordinates_hom χ₁ hχ₁ n) =
      pullback.snd (globalAutomorphicFamily.keepColours χ hχ) (representationRestriction X r ≫ S) ≫
        (representationRestriction X r ≫ S) ≫ (automorphicFamily k H X).ι ≫
        sheafFamily.pullback (coordinateMap (bundleFunctor_toBase e d))
          (coordinateMap_toOperation _) (coordinateMap_toAlgebras _) := by
    rw [Category.assoc, Category.assoc, ht, ← keepColours_comp_coordinateMap
      (bundleFunctor_toBase e d) (colourBundleFunctor_toPoint e d) rfl
        (heckeBundleFunctor_toBase e hχ₁ hχ s) rfl]
    exact pullback.condition_assoc ((automorphicFamily k H X).ι ≫ sheafFamily.pullback
      (coordinateMap (bundleFunctor_toBase e d)) (coordinateMap_toOperation _)
        (coordinateMap_toAlgebras _))
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (pullback.snd
    (globalAutomorphicFamily.keepColours χ hχ) (representationRestriction X r ≫ S)) hE
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left (pullback.snd
    (globalAutomorphicFamily.keepColours χ hχ) (representationRestriction X r ≫ S))
      (CatTransfer.areNaturallyEquivalentOver_comp_right
        (r := datumSheaves.proj (coordinateSpace k H₁ X n).hom)
        ((automorphicFamily k H₁ X).ι ≫ datumSheaves.fromChains (coordinateSpace k H₁ X n).hom)
        ((Category.assoc _ _ _).trans (_ ≫= datumSheaves.fromChains_proj _)) hS₁)
  rw [e₁]
  exact CatTransfer.areNaturallyEquivalentOver_trans hq h₁
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₂)

variable [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] [ConnectedSpace (PrimeSpectrum H)] {Λ Λ₁ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Q₁ : Pinning k H₁ Λ₁} {Q : Pinning k H Λ}
  {Qd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Qd : Pinning k Hd (Module.Dual ℤ Λ)} {f : Λ →+ Λ₁}
  {φd : Hd₁ →ₐc[k] Hd} {η₁ : classifyingPoints k Hd₁ ⟶ W₁.obj} {η : classifyingPoints k Hd ⟶ W.obj}

include hE in
/-- **Pullback to products of bundles keeps the values of actions without scalars** of
representations of the dual group of the factor. -/
theorem isCoCartesianEdge_plainPart_restriction
    (h₂ : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
      (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂)) (hφ' : SplitsArcs φ X)
    (hk : KeepsPositions Q₁ Q φ f) (hi : IsIntegralHom (isogenyHom φ).left)
    (hw : KeepsHighestWeights Qd Qd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH : IsReductive k H) (hd₁ : IsReductive k Hd₁)
    (hd : IsReductive k Hd) (hdual : Q.IsDual Qd) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hη : IsClassifyingStack k Hd η) (hr : IsInducedClassifyingMap φd η η₁ r)
    (hS : IsSatakeMap Q.toBorelTorus Qd.toBorelTorus η S)
    (ht : t ≫ globalDatumSheaves.proj _ = correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k))
    (hu : ∀ a, IsUniversalEdge (globalDatumOperations _) (globalDatumAlgebras _)
      (moduleFamilyProj k) ((bundlePullback e hχ₁ hχ s).app _ a) →
        IsCoCartesianEdge (globalDatumSheaves.proj _) (t.app _ a))
    (a : plainPart (satakeFamily.proj hχ (representationRestriction X r ≫ S)) _⦋1⦌)
    (ha : IsCoCartesianEdge (plainProj (satakeFamily.proj hχ (representationRestriction X r ≫ S)))
      a) :
    IsCoCartesianEdge (globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom)
      ((pullback.fst _ _ ≫ pullback.fst _ (representationRestriction X r ≫ S) ≫
        (globalAutomorphicFamily χ hχ).ι ≫ t).app _ a) := by
  have : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)) := innerFibration_localProjection hH
  have hL₁ := (leftFibrations_chains (X := X) hH₁).1
  have hL := (leftFibrations_chains (X := X) hH).1
  have hT := preservesValuesAndColimits_comp
    (preservesValuesAndColimits_representationRestriction X r) hS.1
  have hp : ((representationRestriction X r ≫ S) ≫ (automorphicFamily k H X).ι) ≫
      sheafFamily.proj (automorphicPoints.toOperation k H X)
        (automorphicPoints.toAlgebras k H X) = representationFamily.proj X W₁ :=
    (Category.assoc _ _ _).trans hT.choose
  exact isCoCartesianEdge_plainPart_bundles e hχ₁ hχ s hH₁ hH h₂ hφ hL₁ hL hT
    (preservesValuesAndColimits_restriction hφ hφ' hk hi hw hH₁ hH hd₁ hd hdual hη₁ hη hr hS) hE hp
    (fun c v => isZeroAtFields_of_representations hφ hH hd₁ hη₁ hH₁ hL₁ hL hT (fun _ _ hF hM =>
      mem_zeroCrystals_pointsOff hφ hk hi hw hH₁ hH hd₁ hd hdual hη₁ hη hr hS hF hM) hp c v) ht hu a
        ha

end MainEquivalence

end

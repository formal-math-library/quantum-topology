import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.DatumEdges
import Canon.Lemmas.MainEquivalence.Isogeny.SingleActions
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleBases
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.BundleVanishing
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ColourPullbacks
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Values of Hecke actions on products of bundles

Let a group `G` be the product of two, and let a bundle of the second factor depend on a point of
affine space.  Sheaves on the chains of Hecke actions of `G` pull back to the chains of the first
factor with a point of affine space, along the products with this bundle.  This keeps the values of
the actions without scalars when the colours vanish at the chains on discs over fields that do not
come from the first factor.

## Main definitions

* `MainEquivalence.bundlePullback`: the pullback.

## Main results

* `MainEquivalence.isUniversalEdge_bundlePullback`: actions of at most one colour.
* `MainEquivalence.isCoCartesianEdge_plainPart_bundles`: all actions without scalars.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands
  HopfAlgebra DerivedGeometry SSet LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.ModuleOperation LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke
  SatakeTheory SatakeTheory.HeckeKernel SatakeTheory.Tori Simplicial Opposite Limits InfinityCat
open SatakeTheory.LocalHecke (colourIdentity colourCrystal)

noncomputable section

namespace MainEquivalence

section Pullback

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ : Type u} [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂]
  [Algebra.FiniteType k H₂] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {n : ℕ} (e : MvPolynomial (Fin n) k ≃ₐ[k] R)
  {𝓔 : TorsorTransfer (hopfGroup k H₁) (hopfGroup k H₂) (X ⊗ testScheme R)}
  {d : DetExtension.{u, u + 1} 𝓔} {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))} {ℓ : LineExtension.{u, u + 1} 𝓔 L₁ L₂}
  {χ₁ : RatioFamily.{u, u + 1} L₁} {χ₂ : RatioFamily.{u, u + 1} L₂} (hχ₁ : IsDetRatio χ₁)
  (hχ₂ : IsDetRatio χ₂) (s : RatioRoot ℓ d χ₁ χ₂)

/-- **Pullback of sheaves to the chains of the first group with a point of affine space.** -/
abbrev bundlePullback : globalHeckeSheaves χ₂ hχ₂ ⟶
    globalDatumSheaves (globalCoordinateSpace χ₁ hχ₁ n).hom :=
  correspondenceFamily.pullback (moduleFamilyProj k)
    (dgPointsOverMap (globalCoordinateMap (heckeBundleFunctor_toBase e hχ₁ hχ₂ s))
      (globalCoordinateMap_toAlgebras _)) (globalCoordinateMap_operations _)
    (pullback.lift_snd _ _ _)

end Pullback

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k H H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H₁] [HopfAlgebra k H₁]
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
  (hχ : IsDetRatio χ) (s : RatioRoot ℓ d χ₁ χ) (hH₁ : IsReductive k H₁) (hH : IsReductive k H)
  {φ : H →ₐc[k] H₁} (h₂ : (φ : H →ₐ[k] H₁).comp (φ₂ : H₂ →ₐ[k] H) =
    (Algebra.ofId k H₁).comp (Bialgebra.counitAlgHom k H₂)) (hφ : DetTransfer.{u, u + 1} φ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

include h₂ hL₁ hH₁ in
/-- **Edges with universal values pull back to products of bundles** when their colours do and at
most one colour acts, which vanishes at the chains on discs that do not come from the first
factor. -/
theorem isUniversalEdge_bundlePullback {Y Z : HeckeActionOperad.{u + 1}} {g : Y ⟶ Z}
    (hZ : Z.scalars.card = 0) (hρ : (actingInputs ⟨Y, Z, g⟩).Subsingleton)
    {a : (globalHeckeSheaves χ hχ) _⦋1⦌} (ha : IsUniversalGlobalEdge χ hχ a)
    (hg : a.1 = ComposableArrows.mk₁ g)
    (hC : IsCoCartesianEdge (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
      ((globalHeckeSheaves.keepColours χ hχ ≫ sheafFamily.pullback
        (coordinateMap (bundleFunctor_toBase e d)) (coordinateMap_toOperation _)
          (coordinateMap_toAlgebras _)).app _ a))
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y.points) : SSet.{u + 1}) _⦋0⦌}
    (hx : (globalHeckeSheaves.keepColours χ hχ).app _ ((globalHeckeSheaves χ hχ).δ 1 a) = x.1)
    (hV : ∀ c, IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL (colourIdentity Y.points c)))
      ((colourCrystal hL hH Y.points c).app _ x)) :
    IsUniversalEdge (globalDatumOperations (globalCoordinateSpace χ₁ hχ₁ n).hom)
      (globalDatumAlgebras _) (moduleFamilyProj k) ((bundlePullback e hχ₁ hχ s).app _ a) := by
  obtain ⟨σ, t, ht⟩ := a
  obtain rfl : σ = ComposableArrows.mk₁ g := hg
  refine isUniversalEdge_globalDatumSheaves hH₁ (isAlgebraDatum_globalCoordinateSpace χ₁ hχ₁ n)
    (isChainDatum_coordinateSpace k H₁ X n) (isPullback_keptCoordinates χ₁ hχ₁ n) hZ ?_ ?_
  · have h := isUniversalEdge_datumSheaves hH₁ (isChainDatum_coordinateSpace k H₁ X n) hC
    rw [keepColours_comp_coordinateMap _ (colourBundleFunctor_toPoint e d) rfl
      (heckeBundleFunctor_toBase e hχ₁ hχ s) rfl] at h
    exact h
  · exact isUniversalValue_bundles_module e hχ₁ hχ s hH h₂ hφ hL₁ hL ht hx hV hρ hH₁
      (ha (modulePosition Z))

variable {W : Prestack k}
  {T : representationFamily X W ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hT : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H X) T)
  (hT₁ : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₁ X)
    (T ≫ isogenyPullback hφ X))
  (hE : AreNaturallyEquivalentOver (datumSheaves.proj (coordinateSpace k H₁ X n).hom)
    (T ≫ (automorphicFamily k H X).ι ≫ sheafFamily.pullback
      (coordinateMap (bundleFunctor_toBase e d)) (coordinateMap_toOperation _)
        (coordinateMap_toAlgebras _))
    ((T ≫ isogenyPullback hφ X) ≫ (automorphicFamily k H₁ X).ι ≫
      datumSheaves.fromChains (coordinateSpace k H₁ X n).hom))
  (hp : (T ≫ (automorphicFamily k H X).ι) ≫ sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X) = representationFamily.proj X W)
  (hV : ∀ {Y : FactorisationOperad.{u + 1}} (c : Fin Y.index.card)
    (v : (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌),
    IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL (colourIdentity Y c)))
      ((colourCrystal hL hH Y c).app _ ((InfinityCat.fibreMap _ hp _).app _ v)))

include h₂ hL₁ hH₁ hT hT₁ hE hV

/-- Such edges with the sources of a Satake map as colours. -/
theorem isUniversalEdge_satakeFamily_bundles {Y Z : HeckeActionOperad.{u + 1}} (g : Y ⟶ Z)
    (hZ : Z.scalars.card = 0) (hρ : (actingInputs ⟨Y, Z, g⟩).Subsingleton)
    {a : (satakeFamily hχ T) _⦋1⦌} (ha : IsCoCartesianEdge (satakeFamily.proj hχ T) a)
    (hg : (satakeFamily.proj hχ T).app _ a = ComposableArrows.mk₁ g) :
    IsUniversalEdge (globalDatumOperations (globalCoordinateSpace χ₁ hχ₁ n).hom)
      (globalDatumAlgebras _) (moduleFamilyProj k)
        ((pullback.fst _ T ≫ (globalAutomorphicFamily χ hχ).ι ≫ bundlePullback e hχ₁ hχ s).app _
          a) := by
  have hG := (leftFibrations_chains hH).2 L χ hχ
  have hA := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hc := isCoCartesianEdge_satakeFamily_colours hχ hT hG hL hA a ha
  have hv : (representationFamily.proj X W).app _
      ((pullback.snd _ T).app _ ((satakeFamily hχ T).δ 1 a)) = nerveEquiv.symm Y.points := by
    rw [simplex_app_app (satakeFamily_colours_proj hχ hT), NatTrans.comp_app_apply,
      δ_naturality_apply, hg]
    exact ComposableArrows.ext₀ rfl
  refine isUniversalEdge_bundlePullback e hχ₁ hχ s hH₁ hH h₂ hφ hL₁ hL hZ hρ
    (isUniversalGlobalEdge_fst_of_reductive hH χ hχ hT ha).2 hg ?_
    (x := (InfinityCat.fibreMap _ hp _).app _ ⟨_, (vertex_mem_fibre_iff _ _ _).2 hv⟩) ?_
      fun c => hV c _
  · have hg₁ := isChainDatum_coordinateSpace k H₁ X n
    have hA₁ := isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH₁)
      (isPushforwardClosed_isHalfTwisted (X := X) hH₁)
    have hc₁ := isCoCartesianEdge_fromChains_ι hH₁ hg₁
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA₁ _).2 (hT₁.choose_spec.1 _
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
          (isCoCartesianFibration_representationFamily X W) _).1 hc)))
    have hc₂ := (hE.isCoCartesianEdge_app_iff (hg₁.isCoCartesianFibration hH₁) _).2 hc₁
    exact (congrArg (IsCoCartesianEdge _) (simplex_app_app (pullback.condition_assoc
      ((automorphicFamily k H X).ι ≫ sheafFamily.pullback
        (coordinateMap (bundleFunctor_toBase e d)) (coordinateMap_toOperation _)
          (coordinateMap_toAlgebras _))) a)).mpr hc₂
  · exact (congrArg (fun z => (globalAutomorphicFamily.keepColours χ hχ ≫
      (automorphicFamily k H X).ι).app _ z) (δ_naturality_apply (pullback.fst _ T) 1 a).symm).trans
        (simplex_app_app (pullback.condition_assoc _) ((satakeFamily hχ T).δ 1 a))

/-- **Pullback to products of bundles keeps the values of all actions without scalars** with the
sources of a Satake map as colours, when these vanish at the chains on discs that do not come from
the first factor.  So does every map of families that keeps the values of the pullback. -/
theorem isCoCartesianEdge_plainPart_bundles
    {t : globalHeckeSheaves χ hχ ⟶ globalDatumSheaves (globalCoordinateSpace χ₁ hχ₁ n).hom}
    (ht : t ≫ globalDatumSheaves.proj _ = correspondenceFamily.proj (globalOperations χ hχ)
      (pullback.snd _ _) (moduleFamilyProj k))
    (hu : ∀ a, IsUniversalEdge (globalDatumOperations _) (globalDatumAlgebras _)
      (moduleFamilyProj k) ((bundlePullback e hχ₁ hχ s).app _ a) →
        IsCoCartesianEdge (globalDatumSheaves.proj _) (t.app _ a))
    (a : plainPart (satakeFamily.proj hχ T) _⦋1⦌)
    (ha : IsCoCartesianEdge (plainProj (satakeFamily.proj hχ T)) a) :
    IsCoCartesianEdge (globalDatumSheaves.proj (globalCoordinateSpace χ₁ hχ₁ n).hom)
      ((pullback.fst _ _ ≫ pullback.fst _ T ≫ (globalAutomorphicFamily χ hχ).ι ≫ t).app _ a) := by
  have hF := isCoCartesianFibration_satakeFamily hχ hT ((leftFibrations_chains hH).2 L χ hχ) hL
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
  obtain ⟨Y, Z, g, hg⟩ :=
    ComposableArrows.mk₁_surjective ((plainProj (satakeFamily.proj hχ T)).app _ a)
  exact isCoCartesianEdge_app_of_single_acts hF
    ((isAlgebraDatum_globalCoordinateSpace χ₁ hχ₁ n).isCoCartesianFibration hH₁)
    (F := pullback.fst _ T ≫ (globalAutomorphicFamily χ hχ).ι ≫ t)
    ((Category.assoc _ _ _).trans (pullback.fst _ T ≫=
      ((Category.assoc _ _ _).trans ((globalAutomorphicFamily χ hχ).ι ≫= ht))))
    (fun g hZ hρ a ha hg => hu _ (isUniversalEdge_satakeFamily_bundles e hχ₁ hχ s hH₁ hH h₂ hφ hL₁
      hL hT hT₁ hE hp hV g hZ hρ ha hg)) (PlainOperator.toHecke.map g) rfl rfl
    (hF.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) ha)
    ((simplex_app_app pullback.condition a).trans
      ((congrArg (fun z => (nerveMap PlainOperator.toHecke).app _ z) hg).trans
        (CategoryTheory.nerveMap_app_mk₁ _ _)))

end MainEquivalence

end

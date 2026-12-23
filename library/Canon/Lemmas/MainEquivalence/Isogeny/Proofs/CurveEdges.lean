import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveVanishing
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.KeptValues
import Canon.Lemmas.MainEquivalence.Isogeny.SingleActions
import Canon.Lemmas.SatakeTheory.DisjointAction.Proofs.ReductiveValues
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Proofs.FamilyMap
import Canon.Lemmas.SatakeTheory.Tori.Proofs.PlainInstances

/-!
# Values of Hecke actions along an isogeny

Half-twisted crystals on the bundles of `G₂` pull back to those of `G₁` along an isogeny `G₁ ⟶ G₂`,
with colours that act on them.  This keeps the values of the actions when the colours vanish at the
chains on discs over fields that do not lift to `G₁`.

## Main results

* `MainEquivalence.isUniversalGlobalEdge_of_colours`: values at the colours and at the module.
* `MainEquivalence.isCoCartesianEdge_isogenyFamilyPullback`: actions of at most one colour.
* `MainEquivalence.isCoCartesianEdge_plainPart_isogeny`: all actions without scalars.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
  HopfAlgebra ClassicalLanglands LanglandsStatement LanglandsStatement.HeckeActionOperad
  LanglandsStatement.ModuleOperation LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke SatakeTheory
  SatakeTheory.Tori
open SatakeTheory.LocalHecke (colourCrystal colourIdentity)

noncomputable section

namespace MainEquivalence

section Edges

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

/-- **An edge without scalars has universal values** when its restriction to colours has them and
its value at the module is universal. -/
theorem isUniversalGlobalEdge_of_colours
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {e : (globalHeckeSheaves χ hχ) _⦋1⦌} (hZ : (e.1.obj 1).scalars.card = 0)
    (hC : IsUniversalLocalEdge k H X ((globalHeckeSheaves.keepColours χ hχ).app _ e))
    (hM : IsUniversalValue e.2.2 (LanglandsTheory.pushHom (π := toFinPtd) (σ := e.1)
      (modulePosition (e.1.obj 1))) (𝟙 _)) : IsUniversalGlobalEdge χ hχ e := by
  have := quasicategory_dgAlgebra k
  intro (c : Fin (e.1.obj 1).positions)
  induction c using Fin.addCases with
  | left a =>
    exact isUniversalValue_of_keep algebraEmbedding (keptColourDgPoints χ hχ)
      (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
      (isCoCartesianFamily_moduleFamilyProj k) (leftFibrations_globalOperations χ hχ hG)
      (leftFibrations_localOperations hL) (isIso_keptPointsAt_keptColourDgPoints χ hχ) (hC a)
  | right b =>
    induction b using Fin.lastCases with
    | last => exact hM
    | cast r => exact (Fin.cast hZ r).elim0

/-- An edge of half-twisted crystals with universal values is coCartesian. -/
theorem isCoCartesianEdge_of_isUniversalGlobalEdge [IsAlgClosed k]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌} (he : IsUniversalGlobalEdge χ hχ e.1) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e :=
  (isCoCartesianEdge_iff_isLocallyCoCartesianEdge
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) _).2
    (isLocallyCoCartesianEdge_of_fillsHornsOverEdge (fillsHornsOverEdge_fullSubcomplex
      (fillsHornsOverEdge_of_isUniversalEdge
        (leftFibrations_globalOperations χ hχ ((leftFibrations_chains hH).2 L χ hχ)) he)))

end Edges

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L₁ : StackLine (bunStack X (hopfGroup k H₁))}
  {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  (i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) (h : IsIsogeny P₁ P₂ φ f)
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hφ : DetTransfer.{u, u + 1} φ)
  {χ : RatioFamily.{u, u + 1} L₂} (hχ : IsDetRatio χ)
  (hL₁ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₁ X)))
  (hL₂ : leftFibrations (nerveMap (RootedChainPoint.toBase k H₂ X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X))]

include h hH₁ in
/-- **Pullback along an isogeny keeps the values of actions of at most one colour** when the colours
vanish at the chains on discs that do not lift. -/
theorem isCoCartesianEdge_isogenyFamilyPullback {Y Z : HeckeActionOperad.{u + 1}} {g : Y ⟶ Z}
    (hZ : Z.scalars.card = 0) (hρ : (actingInputs ⟨Y, Z, g⟩).Subsingleton)
    {e : (globalAutomorphicFamily χ hχ : SSet.{u + 1}) _⦋1⦌}
    (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e)
    (hg : (globalAutomorphicFamily.proj χ hχ).app _ e = ComposableArrows.mk₁ g)
    (hC : IsCoCartesianEdge (automorphicFamily.proj k H₁ X)
      ((globalAutomorphicFamily.keepColours χ hχ ≫ isogenyPullback hφ X).app _ e))
    {x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X)) (nerveEquiv.symm Y.points) : SSet.{u + 1}) _⦋0⦌}
    (hx : ((globalAutomorphicFamily.keepColours χ hχ ≫ (automorphicFamily k H₂ X).ι).app _
      ((globalAutomorphicFamily χ hχ : SSet.{u + 1}).δ 1 e)) = x.1)
    (hV : ∀ a, IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity Y.points a)))
      ((colourCrystal hL₂ hH₂ Y.points a).app _ x)) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj (ratioAlong hφ i χ)
      (isDetRatio_ratioAlong hφ i hχ)) ((isogenyFamilyPullback hφ i hχ).app _ e) := by
  have hG₁ := (leftFibrations_chains hH₁).2 L₁ (ratioAlong hφ i χ) (isDetRatio_ratioAlong hφ i hχ)
  have hG₂ := (leftFibrations_chains hH₂).2 L₂ χ hχ
  obtain ⟨⟨σ, s, hs⟩, hm⟩ := e
  obtain rfl : σ = ComposableArrows.mk₁ g := hg
  refine isCoCartesianEdge_of_isUniversalGlobalEdge hH₁
    (isUniversalGlobalEdge_of_colours hL₁ hG₁ hZ ?_ ?_)
  · have hc := isUniversalEdge_of_isLocallyCoCartesianEdge_of_reductive hH₁
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (isCoCartesianFibration_automorphicFamily_of_global _ _ hL₁
          (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH₁ _
            (isDetRatio_ratioAlong hφ i hχ))) _).1 hC)
    rw [← isogenyFamilyPullback_keepColours] at hc
    exact hc
  · exact isUniversalValue_pullback_module i h hH₁ hH₂ hφ hχ hG₂ hL₁ hL₂ hG₁ hs hx hV hρ
      (isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG₂
        (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH₂ χ hχ)
        (isUniversallyLeftAdjointable_push_of_reductive hH₂ χ hχ hG₂) he (modulePosition Z))

variable {W : Prestack k}
  {T : representationFamily X W ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  (hT : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₂ X)
    T)
  (hT' : PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₁ X)
    (T ≫ isogenyPullback hφ X))
  (hp : (T ≫ (automorphicFamily k H₂ X).ι) ≫ sheafFamily.proj
    (automorphicPoints.toOperation k H₂ X) (automorphicPoints.toAlgebras k H₂ X) =
      representationFamily.proj X W)
  (hV : ∀ {Y : FactorisationOperad.{u + 1}} (a : Fin Y.index.card)
    (v : (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌),
    IsZeroAtFields (pointsOff (localFibreMap hφ hL₁ hL₂ (colourIdentity Y a)))
      ((colourCrystal hL₂ hH₂ Y a).app _ ((InfinityCat.fibreMap _ hp _).app _ v)))

include h hH₁ hH₂ hL₁ hT hT' hV

/-- Such actions with the sources of a Satake map as colours. -/
theorem isCoCartesianEdge_satakeFamily_isogeny {Y Z : HeckeActionOperad.{u + 1}} (g : Y ⟶ Z)
    (hZ : Z.scalars.card = 0) (hρ : (actingInputs ⟨Y, Z, g⟩).Subsingleton)
    {e : (satakeFamily hχ T) _⦋1⦌} (he : IsCoCartesianEdge (satakeFamily.proj hχ T) e)
    (hg : (satakeFamily.proj hχ T).app _ e = ComposableArrows.mk₁ g) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj (ratioAlong hφ i χ)
      (isDetRatio_ratioAlong hφ i hχ))
        ((pullback.fst _ T ≫ isogenyFamilyPullback hφ i hχ).app _ e) := by
  have hG₂ := (leftFibrations_chains hH₂).2 L₂ χ hχ
  have hA₂ := isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH₂ χ hχ
  have hc := isCoCartesianEdge_satakeFamily_colours hχ hT hG₂ hL₂ hA₂ e he
  have hv : (representationFamily.proj X W).app _
      ((pullback.snd _ T).app _ ((satakeFamily hχ T).δ 1 e)) = nerveEquiv.symm Y.points := by
    rw [simplex_app_app (satakeFamily_colours_proj hχ hT), NatTrans.comp_app_apply,
      δ_naturality_apply, hg]
    exact ComposableArrows.ext₀ rfl
  refine isCoCartesianEdge_isogenyFamilyPullback i h hH₁ hH₂ hφ hχ hL₁ hL₂ hZ hρ
    (isUniversalGlobalEdge_fst_of_reductive hH₂ χ hχ hT he).1 hg ?_
    (x := (InfinityCat.fibreMap _ hp _).app _ ⟨_, (vertex_mem_fibre_iff _ _ _).2 hv⟩) ?_
      fun a => hV a _
  · have hA := isCoCartesianFibration_automorphicFamily_of_global _ _ hL₁
      (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH₁ _
        (isDetRatio_ratioAlong hφ i hχ))
    have hc' := (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 (hT'.choose_spec.1 _
      ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge
        (isCoCartesianFibration_representationFamily X W) _).1 hc))
    exact (congrArg _ (simplex_app_app (pullback.condition_assoc _) e)).mpr hc'
  · exact (congrArg (fun z => (globalAutomorphicFamily.keepColours χ hχ ≫
      (automorphicFamily k H₂ X).ι).app _ z) (δ_naturality_apply (pullback.fst _ T) 1 e).symm).trans
        (simplex_app_app (pullback.condition_assoc _) ((satakeFamily hχ T).δ 1 e))

/-- **Pullback along an isogeny keeps the values of all actions without scalars** with the sources
of a Satake map as colours, when these vanish at the chains on discs that do not lift. -/
theorem isCoCartesianEdge_plainPart_isogeny (e : plainPart (satakeFamily.proj hχ T) _⦋1⦌)
    (he : IsCoCartesianEdge (plainProj (satakeFamily.proj hχ T)) e) :
    IsCoCartesianEdge (globalAutomorphicFamily.proj (ratioAlong hφ i χ)
      (isDetRatio_ratioAlong hφ i hχ))
        ((pullback.fst _ _ ≫ pullback.fst _ T ≫ isogenyFamilyPullback hφ i hχ).app _ e) := by
  have hF₂ := isCoCartesianFibration_satakeFamily hχ hT ((leftFibrations_chains hH₂).2 L₂ χ hχ) hL₂
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH₂ χ hχ)
  obtain ⟨Y, Z, g, hg⟩ :=
    ComposableArrows.mk₁_surjective ((plainProj (satakeFamily.proj hχ T)).app _ e)
  exact isCoCartesianEdge_app_of_single_acts hF₂
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH₁ _
      (isDetRatio_ratioAlong hφ i hχ)) (F := pullback.fst _ T ≫ isogenyFamilyPullback hφ i hχ)
    ((Category.assoc _ _ _).trans (_ ≫= isogenyFamilyPullback_proj hφ i hχ))
    (fun g hZ hρ _ he hf => isCoCartesianEdge_satakeFamily_isogeny i h hH₁ hH₂ hφ hχ hL₁ hL₂ hT hT'
      hp hV g hZ hρ he hf) (PlainOperator.toHecke.map g) rfl rfl
    (hF₂.isCoCartesianEdge_app_of_isPullback (IsPullback.of_hasPullback _ _) he)
    ((simplex_app_app pullback.condition e).trans
      ((congrArg (fun z => (nerveMap PlainOperator.toHecke).app _ z) hg).trans
        (CategoryTheory.nerveMap_app_mk₁ _ _)))

end MainEquivalence

end

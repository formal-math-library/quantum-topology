import Canon.Lemmas.MainEquivalence.Isogeny.BundleSheaves
import Canon.Lemmas.MainEquivalence.Isogeny.LiftedLoops
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CarriedColours
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.CurveEdges
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.FamilyMaps
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PullbackColimits
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.RepresentationVanishing

/-!
# Half-twisted crystals on bundles along an isogeny

Let `G₁ ⟶ G₂` be an isogeny.  Representations of the dual group of `G₁` restrict to that of `G₂`, so
they act on half-twisted crystals on the bundles of both groups.  Pullback along the isogeny is
compatible with these actions.

## Main results

* `SatakeTheory.MainEquivalence.exists_plainMap_isogeny`
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory HopfAlgebra SatakeTheory.Tori
  LanglandsTheory.BunPicard SatakeTheory.CoarseFunctor _root_.MainEquivalence

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H₁ H₂ Hd₁ Hd₂ : Type u}
  [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)]
  [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {W₁ W₂ : Prestack k} {η₁ : classifyingPoints k Hd₁ ⟶ W₁.obj}
  {η₂ : classifyingPoints k Hd₂ ⟶ W₂.obj} {r : W₂ ⟶ W₁}
  {S₁ : representationFamily X W₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  {S₂ : representationFamily X W₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}

/-- **Pullback of half-twisted crystals along an isogeny** carries the colours of the second group,
for representations of the dual of the first, to those of the first group. -/
theorem exists_plainMap_isogeny (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
    (hd₁ : IsReductive k Hd₁) (hd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂)
    (h : IsIsogeny P₁ P₂ φ f)
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hη₁ : IsClassifyingStack k Hd₁ η₁) (hη₂ : IsClassifyingStack k Hd₂ η₂)
    (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS₁ : IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁ S₁)
    (hS₂ : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S₂) {hφ : DetTransfer.{u, u + 1} φ}
    (hS : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁
      (representationRestriction X r ≫ S₂ ≫ isogenyPullback hφ X))
    (e : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))) :
    CarriesColours (representationRestriction X r ≫ S₂) S₁
      (halfTwistedPullback (squareRootGerbeMap (bunHopfMap X φ) e)
        (squareRootGerbeMap_negHom _ e)) := by
  intro χ₂ hχ₂
  have : InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
    (automorphicPoints.toAlgebras k H₂ X)) := innerFibration_localProjection h₂
  have := (isCoCartesianFibration_representationFamily X W₁).1
  have := (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive h₁ _
    (isDetRatio_ratioAlong hφ e hχ₂)).1
  have := quasicategory_fibre (globalAutomorphicFamily.proj _ (isDetRatio_ratioAlong hφ e hχ₂))
    (nerveEquiv.symm (HeckeActionOperad.moduleObject 0))
  have hL₁ := (leftFibrations_chains (X := X) h₁).1
  have hL₂ := (leftFibrations_chains (X := X) h₂).1
  have hT := preservesValuesAndColimits_comp
    (preservesValuesAndColimits_representationRestriction X r) hS₂.1
  have hp : ((representationRestriction X r ≫ S₂) ≫ (automorphicFamily k H₂ X).ι) ≫
      sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
        (automorphicPoints.toAlgebras k H₂ X) = representationFamily.proj X W₁ :=
    (Category.assoc _ _ _).trans hT.choose
  have hk := h.keepsPositions h₁ h₂
  have hi := isIntegralHom_isogenyHom h₁ h₂ h
  have hw := hd.keepsHighestWeights hd₁ hd₂
  have hV := isCoCartesianEdge_plainPart_isogeny e h h₁ h₂ hφ hχ₂ hL₁ hL₂ hT
    (preservesValuesAndColimits_restriction hφ (splitsArcs_of_isIsogeny h h₁ h₂) hk hi hw h₁ h₂ hd₁
      hd₂ hdual₂ hη₁ hη₂ hr hS₂) hp
    fun a v => isZeroAtFields_of_representations hφ h₂ hd₁ hη₁ h₁ hL₁ hL₂ hT (fun _ _ hF hM =>
      mem_zeroCrystals_pointsOff hφ hk hi hw h₁ h₂ hd₁ hd₂ hdual₂ hη₁ hη₂ hr hS₂ hF hM) hp a v
  have hQ := (congrArg₂ (AreNaturallyEquivalentOver _) ((Category.assoc _ _ _).trans
    (_ ≫= Subcomplex.lift_ι _ _)) (Category.assoc _ _ _)).mp
      (areNaturallyEquivalent_isogenyFamilyPullback hφ e hχ₂).symm.comp_fibre_ι
  have hS' : AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁
    ((representationRestriction X r ≫ S₂) ≫ isogenyPullback hφ X) := hS
  obtain ⟨Ψ, hΨ, hc, hl, hk, hm⟩ := exists_plainMap_of_colours h₁ h₂ hS₁.1 hT hS'
    (isogenyFamilyPullback_proj hφ e hχ₂) (isogenyFamilyPullback_keepColours hφ e hχ₂) hV
      (preservesSmallColimits_isogenyFamilyPullback h₁ h₂ hφ e hχ₂) hQ
  exact ⟨_, _, Ψ, hΨ, hc, hl, hk ▸ CatTransfer.areNaturallyEquivalentOver_rfl _, hm⟩

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OffLifts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledTransports
import Canon.Lemmas.SatakeTheory.Tori.Proofs.MovedColours

/-!
# Values and colimits of colours along a map of groups

Let `G₁ → G₂` be an isogeny of reductive groups, or the inclusion of a factor of a product, and `S`
a Satake map of `G₂`.  Representations of the dual group of `G₁` restrict to that of `G₂`, and their
crystals pull back to the local Hecke spaces of `G₁`.  This family of functors preserves values and
colimits.

## Main results

* `MainEquivalence.preservesValuesAndColimits_comp_isogenyPullback`: for integral maps of groups
  that split arcs, and representations whose crystals vanish where chains do not lift.
* `MainEquivalence.preservesValuesAndColimits_restriction`
-/

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SSet Simplicial InfinityCat DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory SatakeTheory.Tori
open LanglandsTheory.Kashiwara (zeroCrystals)
open SatakeTheory.MainEquivalence (isogenyHom)

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)]
  {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hφ : DetTransfer.{u, u + 1} φ)

/-- **Pullback keeps the values and colimits of colours** from representations whose crystals vanish
at the points of the Grassmannian that do not lift. -/
theorem preservesValuesAndColimits_comp_isogenyPullback {Hd : Type u} [CommRing Hd]
    [HopfAlgebra k Hd] [ConnectedSpace (PrimeSpectrum Hd)]
    {W : Prestack k} {η : classifyingPoints k Hd ⟶ W.obj} (ha : SplitsArcs φ X)
    (hi : IsIntegralHom (isogenyHom φ).left) (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂)
    (hHd : IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    {T : representationFamily X W ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
    (hT : PreservesValuesAndColimits (representationFamily.proj X W)
      (automorphicFamily.proj k H₂ X) T)
    (hv : ∀ (V : FDComod.{u, u} k Hd) (F : (representationFamily X W : SSet.{u + 1}) _⦋0⦌),
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F → ∀ hM,
        grassmannianRestriction (n := 0) ((T ≫ (automorphicFamily k H₂ X).ι).app _ F) hM ∈
          zeroCrystals _ (pointsOff (grassmannianMap hφ 0 hH₂))) :
    PreservesValuesAndColimits (representationFamily.proj X W) (automorphicFamily.proj k H₁ X)
      (T ≫ isogenyPullback hφ X) := by
  have : Algebra.Smooth k Hd := hHd.1
  have := innerFibration_localProjection (X := X) hH₁
  have := innerFibration_localProjection (X := X) hH₂
  let Φ : representationFamily X W ⟶ localHeckeSheaves k H₂ X := T ≫ (automorphicFamily k H₂ X).ι
  have hΦ : Φ ≫ sheafFamily.proj (automorphicPoints.toOperation k H₂ X)
      (automorphicPoints.toAlgebras k H₂ X) = representationFamily.proj X W := hT.choose
  have hΦ' : (Φ ≫ localHeckePullback hφ X) ≫ sheafFamily.proj
      (automorphicPoints.toOperation k H₁ X) (automorphicPoints.toAlgebras k H₁ X) =
        representationFamily.proj X W := (Category.assoc _ _ _).trans hΦ
  have hc s : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s) :=
    preservesSmallColimits_fibreMap_comp hT.choose rfl hΦ (hT.choose_spec.2 s)
      (preservesSmallColimits_automorphicFamily_ι hH₂ s)
  have ht x : IsHalfTwisted (Φ.app _ x) := (vertex_mem_fullSubcomplex_iff _).1 (T.app _ x).2
  obtain ⟨S, hS, h⟩ := exists_map_automorphicFamily hH₁
    (isCoCartesianFibration_representationFamily X W) hΦ'
    (keepsTransports_comp_localHeckePullback hφ ha hi hH₁ hH₂ hHd hη hΦ
      (fun _ e _ he => isCoCartesianEdge_representation_ι hH₂ hT e he) hc hv)
    (fun s => preservesSmallColimits_fibreMap_comp hΦ rfl hΦ' (hc s)
      (preservesSmallColimits_fibreMap_pullback _ _ (Limits.pullback.lift_snd _ _ _) s))
    fun x => (NatTrans.comp_app_apply Φ (localHeckePullback hφ X) _ x).symm ▸
      isHalfTwisted_localHeckePullback hφ (ht x)
  obtain rfl : S = T ≫ isogenyPullback hφ X := (cancel_mono (automorphicFamily k H₁ X).ι).1 hS
  exact h

variable {Hd₁ Hd₂ : Type u} [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂} {BG₁ BG₂ : Prestack k}
  {η₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj} {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj} {r : BG₂ ⟶ BG₁}
  {S : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}

/-- **Restriction of representations, a Satake map and the pullback along a map of groups** preserve
values and colimits. -/
theorem preservesValuesAndColimits_restriction (ha : SplitsArcs φ X)
    (h : KeepsPositions P₁ P₂ φ f) (hi : IsIntegralHom (isogenyHom φ).left)
    (hd : KeepsHighestWeights Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
    (hHd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hη₂ : IsClassifyingStack k Hd₂ η₂) (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) :
    PreservesValuesAndColimits (representationFamily.proj X BG₁) (automorphicFamily.proj k H₁ X)
      (representationRestriction X r ≫ S ≫ isogenyPullback hφ X) :=
  preservesValuesAndColimits_comp_isogenyPullback hφ ha hi hH₁ hH₂ hHd₁ hη₁
    (preservesValuesAndColimits_comp (preservesValuesAndColimits_representationRestriction X r)
      hS.1) fun _ _ hF hM =>
        mem_zeroCrystals_pointsOff hφ h hi hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₁ hη₂ hr hS hF hM

end MainEquivalence

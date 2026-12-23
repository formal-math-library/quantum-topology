import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianPullback
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.OffLifts
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedPerverse

/-!
# Perverse values of a Satake functor, along an isogeny

Restriction of representations along the dual isogeny, a Satake functor of the quotient and pullback
of crystals along an isogeny take representations of the powers of the dual group to perverse
crystals on the Beilinson–Drinfeld Grassmannians, up to the usual shift.

## Main results

* `MainEquivalence.sendsRepresentationsToPerverse_restriction`: the values are perverse.
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  HopfAlgebra

namespace MainEquivalence

variable {k H₁ H₂ Hd₁ Hd₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [Algebra.FiniteType k Hd₂] [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁} {φd : Hd₁ →ₐc[k] Hd₂} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG₁ BG₂ : Prestack k}
  {η₁ : classifyingPoints k Hd₁ ⟶ BG₁.obj} {η₂ : classifyingPoints k Hd₂ ⟶ BG₂.obj} {r : BG₂ ⟶ BG₁}
  (hφ : DetTransfer.{u, u + 1} φ)
  {S : representationFamily X BG₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}

/-- **Representations go to perverse crystals**, up to the usual shift. -/
theorem sendsRepresentationsToPerverse_restriction (h : KeepsPositions P₁ P₂ φ f)
    (hi : IsIntegralHom (SatakeTheory.MainEquivalence.isogenyHom φ).left)
    (hd : KeepsHighestWeights Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
    (hHd₂ : IsReductive k Hd₂) (hdual₂ : P₂.IsDual Pd₂) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hη₂ : IsClassifyingStack k Hd₂ η₂) (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) :
    SendsRepresentationsToPerverse η₁ fun F => ((representationRestriction X r ≫ S ≫
      isogenyPullback hφ X) ≫ (automorphicFamily k H₁ X).ι).app _ F := by
  intro n V F hF hM
  have hM' : ((representationRestriction X r ≫ S ≫ (automorphicFamily k H₂ X).ι).app _ F).1 =
      ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour n)) := hM
  obtain ⟨N, hN, hN'⟩ := exists_isShift_isPerverse_pullback
    (bijective_grassmannianMap_map hφ hi hH₁ hH₂ n)
    (isUniversallyLeftAdjointable_grassmannianMap hφ hi hH₁ hH₂ n)
    (isSeenAtFields_grassmannianRoots hH₂ n) (liftsGenerically_grassmannianMap hφ hH₁ hH₂ n)
    (mem_zeroCrystals_pointsOff hφ h hi hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₁ hη₂ hr hS hF hM')
    (hS.2.2.1 n _ _ (isGivenByRepresentation_restriction hη₁ hr hF) hM')
  exact ⟨N, (grassmannianRestriction_localHeckePullback hφ hH₂ n
    ((S ≫ (automorphicFamily k H₂ X).ι).app _ ((representationRestriction X r).app _ F)) hM).symm ▸
      hN, hN'⟩

end MainEquivalence

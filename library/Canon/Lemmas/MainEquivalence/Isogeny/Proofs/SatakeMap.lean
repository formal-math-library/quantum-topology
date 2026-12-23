import Canon.Lemmas.LanglandsStatement.DualClassifyingStack
import Canon.Lemmas.MainEquivalence.Groups.IsogenyDuality
import Canon.Lemmas.MainEquivalence.Isogeny.LiftedLoops
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledValues
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakeDelta
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakePerverse
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakeTuples
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SimpleValues
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeValues

/-!
# Satake maps along a map of groups

Let `G₁ → G₂` be an isogeny of reductive groups, or the inclusion of a factor of a product, and `S`
a Satake map of `G₂`.  Restriction of representations along the dual map, followed by `S` and by the
pullback of crystals, is a Satake map of `G₁`.

## Main results

* `MainEquivalence.isSatakeMap_restriction`: for maps of groups that keep positions and weights.
* `MainEquivalence.isSatakeMap_isogeny`: for isogenies.
-/

universe u

open CategoryTheory SSet DerivedGeometry LanglandsStatement AlgebraicGeometry ClassicalLanglands
  HopfAlgebra
open SatakeTheory.MainEquivalence (isogenyHom isIntegralHom_isogenyHom)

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

/-- **Restriction of representations, a Satake map and the pullback along a map of groups** are a
Satake map. -/
theorem isSatakeMap_restriction (ha : SplitsArcs φ X) (h : KeepsPositions P₁ P₂ φ f)
    (hi : IsIntegralHom (isogenyHom φ).left)
    (hd : KeepsHighestWeights Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
    (hHd₂ : IsReductive k Hd₂) (hdual₁ : P₁.IsDual Pd₁) (hdual₂ : P₂.IsDual Pd₂)
    (hη₁ : IsClassifyingStack k Hd₁ η₁) (hη₂ : IsClassifyingStack k Hd₂ η₂)
    (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) :
    IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁
      (representationRestriction X r ≫ S ≫ isogenyPullback hφ X) :=
  SatakeTheory.isSatakeMap_of_hasSatakeValues
    ⟨preservesValuesAndColimits_restriction hφ ha h hi hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₁ hη₂ hr hS,
    isIdentityOnTuples_restriction hφ hS.2.1,
    sendsRepresentationsToPerverse_restriction hφ h hi hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₁ hη₂ hr hS,
    sendsIrreducibleToSimple_restriction hφ h hi hd hH₁ hH₂ hHd₁ hHd₂ hdual₂ hη₁ hη₂ hr hS,
    sendsTrivialToDelta_restriction hφ h hi hH₁ hH₂ hη₁ hr hS,
    hdual₁.isDualClassifyingStack hH₁ hHd₁ hη₁⟩

/-- **Restriction of representations, a Satake map and the pullback along an isogeny** are a Satake
map. -/
theorem isSatakeMap_isogeny (h : IsIsogeny P₁ P₂ φ f)
    (hd : IsIsogeny Pd₂ Pd₁ φd f.toIntLinearMap.dualMap.toAddMonoidHom) (hH₁ : IsReductive k H₁)
    (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁) (hHd₂ : IsReductive k Hd₂)
    (hdual₂ : P₂.IsDual Pd₂) (hη₁ : IsClassifyingStack k Hd₁ η₁)
    (hη₂ : IsClassifyingStack k Hd₂ η₂) (hr : IsInducedClassifyingMap φd η₂ η₁ r)
    (hS : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S) :
    IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁
      (representationRestriction X r ≫ S ≫ isogenyPullback hφ X) :=
  isSatakeMap_restriction hφ (splitsArcs_of_isIsogeny h hH₁ hH₂) (h.keepsPositions hH₁ hH₂)
    (isIntegralHom_isogenyHom hH₁ hH₂ h) (hd.keepsHighestWeights hHd₁ hHd₂) hH₁ hH₂ hHd₁ hHd₂
    (h.isDual hH₁ hH₂ hHd₁ hHd₂ hd hdual₂) hdual₂ hη₁ hη₂ hr hS

end MainEquivalence

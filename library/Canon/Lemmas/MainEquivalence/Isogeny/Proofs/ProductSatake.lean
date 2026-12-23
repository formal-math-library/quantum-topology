import Canon.Lemmas.MainEquivalence.Isogeny.ProductPositions
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.SatakeMap

/-!
# Satake maps of products of groups

A Satake map of a product of reductive groups restricts to Satake maps of the factors: a
representation of the dual group of a factor is one of the dual group of the product, and the
crystals that the map gives pull back to the local Hecke spaces of the factor.

## Main results

* `MainEquivalence.IsProduct.isSatakeMap_left`, `MainEquivalence.IsProduct.isSatakeMap_right`
-/

universe u

open CategoryTheory SSet DerivedGeometry LanglandsStatement AlgebraicGeometry ClassicalLanglands
  HopfAlgebra TensorProduct
open SatakeTheory.MainEquivalence (isogenyHom)
open FDComod (includeLeftBialgHom includeRightBialgHom)

namespace MainEquivalence

section Integral

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

/-- Inclusions of closed subgroups are integral. -/
theorem isIntegralHom_isogenyHom_of_surjective {φ : H₂ →ₐc[k] H₁} (hφ : Function.Surjective φ) :
    IsIntegralHom (isogenyHom φ).left :=
  IsIntegralHom.SpecMap_iff.2 (RingHom.isIntegral_of_surjective _ hφ)

/-- The inclusion of the first factor of a product of groups is integral. -/
theorem isIntegralHom_leftFactor : IsIntegralHom (isogenyHom (leftFactor k H₁ H₂)).left :=
  isIntegralHom_isogenyHom_of_surjective fun a => ⟨a ⊗ₜ 1, by simp [leftFactor_tmul]⟩

/-- The inclusion of the second factor of a product of groups is integral. -/
theorem isIntegralHom_rightFactor : IsIntegralHom (isogenyHom (rightFactor k H₁ H₂)).left :=
  isIntegralHom_isogenyHom_of_surjective fun a => ⟨1 ⊗ₜ a, by simp [rightFactor_tmul]⟩

end Integral

variable {k H₁ H₂ Hd₁ Hd₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₁]
  [HopfAlgebra k Hd₁] [ConnectedSpace (PrimeSpectrum Hd₁)] [CommRing Hd₂] [HopfAlgebra k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] [Algebra.FiniteType k (H₁ ⊗[k] H₂)]
  [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))] [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)]
  [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))] {Λ₁ Λ₂ : Type u}
  [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂}
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {P : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)} {Pd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}
  (h : IsProduct P₁ P₂ P (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hd : IsProduct Pd₁ Pd₂ Pd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)
  (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (hHd₁ : IsReductive k Hd₁)
  (hHd₂ : IsReductive k Hd₂) (hdual₁ : P₁.IsDual Pd₁) (hdual₂ : P₂.IsDual Pd₂)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG BG' : Prestack k}
  {η : classifyingPoints k (Hd₁ ⊗[k] Hd₂) ⟶ BG.obj} (hη : IsClassifyingStack k (Hd₁ ⊗[k] Hd₂) η)
  {r : BG ⟶ BG'} {S : representationFamily X BG ⟶
    (automorphicFamily k (H₁ ⊗[k] H₂) X : SSet.{u + 1})}
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)

include h hd hH₁ hH₂ hHd₁ hHd₂ hdual₁ hdual₂ hη hS

/-- **A Satake map of a product of groups restricts to one of the first factor.** -/
theorem IsProduct.isSatakeMap_left (t : DetTransfer.{u, u + 1} (leftFactor k H₁ H₂))
    {η' : classifyingPoints k Hd₁ ⟶ BG'.obj} (hη' : IsClassifyingStack k Hd₁ η')
    (hr : IsInducedClassifyingMap (includeLeftBialgHom k Hd₁ Hd₂) η η' r) :
    IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η'
      (representationRestriction X r ≫ S ≫ isogenyPullback t X) :=
  isSatakeMap_restriction t (splitsArcs_leftFactor X)
    (h.keepsPositions_left hH₁ hH₂ (f := .fst Λ₁ Λ₂) rfl rfl) isIntegralHom_leftFactor
    hd.keepsHighestWeights_left hH₁ (isReductive_tensorProduct hH₁ hH₂).1 hHd₁
    (isReductive_tensorProduct hHd₁ hHd₂).1 hdual₁
    (h.isDual hH₁ hH₂ hHd₁ hHd₂ hdual₁ hdual₂ hd) hη' hη hr hS

/-- **A Satake map of a product of groups restricts to one of the second factor.** -/
theorem IsProduct.isSatakeMap_right (t : DetTransfer.{u, u + 1} (rightFactor k H₁ H₂))
    {η' : classifyingPoints k Hd₂ ⟶ BG'.obj} (hη' : IsClassifyingStack k Hd₂ η')
    (hr : IsInducedClassifyingMap (includeRightBialgHom k Hd₁ Hd₂) η η' r) :
    IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η'
      (representationRestriction X r ≫ S ≫ isogenyPullback t X) :=
  isSatakeMap_restriction t (splitsArcs_rightFactor X)
    (h.keepsPositions_right hH₁ hH₂ (f := .snd Λ₁ Λ₂) rfl rfl) isIntegralHom_rightFactor
    hd.keepsHighestWeights_right hH₂ (isReductive_tensorProduct hH₁ hH₂).1 hHd₂
    (isReductive_tensorProduct hHd₁ hHd₂).1 hdual₂
    (h.isDual hH₁ hH₂ hHd₁ hHd₂ hdual₁ hdual₂ hd) hη' hη hr hS

end MainEquivalence

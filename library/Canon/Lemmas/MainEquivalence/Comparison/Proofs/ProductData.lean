import Canon.Lemmas.MainEquivalence.Comparison.Proofs.DatumExists
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.ProductFunctors
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.ProductSatake
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.ProductTwists

/-!
# Langlands functors of a product and of its factors

A Langlands functor of a product of two reductive groups has Langlands functors of the factors
beside it, and any two Langlands functors of the factors, for one square root of the canonical
bundle, are those of one of the product.

## Main results

* `SatakeTheory.MainEquivalence.exists_productCoefficients`
* `SatakeTheory.MainEquivalence.exists_productDatum`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral HopfAlgebra
  SatakeTheory.CoarseFunctor _root_.MainEquivalence TensorProduct
open FDComod (includeLeftBialgHom includeRightBialgHom)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing Hd₁] [HopfAlgebra k Hd₁] [Algebra.FiniteType k Hd₁]
  [ConnectedSpace (PrimeSpectrum Hd₁)] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂]
  [Module.Finite ℤ Λ₂] {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  (hG₁ : IsReductive k H₁) (hGd₁ : IsReductive k Hd₁) (h₁ : P₁.IsDual Pd₁)
  (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂) (h₂ : P₂.IsDual Pd₂)
  [Algebra.FiniteType k (H₁ ⊗[k] H₂)] [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))]
  [Algebra.FiniteType k (Hd₁ ⊗[k] Hd₂)] [ConnectedSpace (PrimeSpectrum (Hd₁ ⊗[k] Hd₂))]
  {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)}
  {Qd : Pinning k (Hd₁ ⊗[k] Hd₂) (Module.Dual ℤ (Λ₁ × Λ₂))}

/-- Half-twisted sheaves on the chains of modifications are an inner fibration. -/
theorem innerFibration_automorphicFamily (hG₁ : IsReductive k H₁) :
    InnerFibration (automorphicFamily.proj k H₁ X) :=
  (isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hG₁)
    (isPushforwardClosed_isHalfTwisted hG₁)).1

variable
  (hQ : _root_.MainEquivalence.IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
  (hQd : _root_.MainEquivalence.IsProduct Pd₁ Pd₂ Qd (LinearMap.fst ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom
    (LinearMap.snd ℤ Λ₁ Λ₂).dualMap.toAddMonoidHom)

include hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hQ hQd

/-- **Each Langlands functor of a product has Langlands functors of the two factors** beside it,
with the coefficients in the other factor in both orders. -/
theorem exists_productCoefficients (D : LanglandsDatum X Q Qd) :
    ∃ (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂)
      (C : ProductCoefficients D D₁ D₂)
      (E : LanglandsDatum.FactorFunctors (includeLeftBialgHom k Hd₁ Hd₂)
        (includeRightBialgHom k Hd₁ Hd₂) D D₁ D₂)
      (E' : LanglandsDatum.FactorFunctors (includeRightBialgHom k Hd₁ Hd₂)
        (includeLeftBialgHom k Hd₁ Hd₂) D D₂ D₁),
      D₁.θ = D.θ ∧ D₂.θ = D.θ ∧ E.κ₁ = StableHomotopy.map _ _ C.toLeft ∧
      E'.κ₁ = StableHomotopy.map _ _ C.toRight ∧
      E'.q₁ = E.q₂ ∧ E'.q₂ = E.q₁ ∧ E'.κ₁ = E.κ₂ ∧ E'.κ₂ = E.κ₁ ∧
      E.IsEquivariant (includeLeftBialgHom k H₁ H₂) (includeRightBialgHom k H₁ H₂) ∧
      E'.IsEquivariant (includeRightBialgHom k H₁ H₂) (includeLeftBialgHom k H₁ H₂) := by
  obtain ⟨hG, -⟩ := isReductive_tensorProduct hG₁ hG₂
  have := innerFibration_automorphicFamily (X := X) hG₁
  have := innerFibration_automorphicFamily (X := X) hG₂
  obtain ⟨W₁, η₁, -, hη₁, -⟩ := exists_classifyingStack_point k Hd₁ (isEquivalence_toAnimated k)
  obtain ⟨W₂, η₂, -, hη₂, -⟩ := exists_classifyingStack_point k Hd₂ (isEquivalence_toAnimated k)
  obtain ⟨r₁, i₁⟩ := exists_inducedMap D.isClassifyingStack hη₁ (includeLeftBialgHom k Hd₁ Hd₂)
  obtain ⟨r₂, i₂⟩ := exists_inducedMap D.isClassifyingStack hη₂ (includeRightBialgHom k Hd₁ Hd₂)
  obtain ⟨D₁, hD₁, q₁, j₁, u₁⟩ := exists_langlandsDatum_of_isSatakeMap hG₁ hGd₁
    D.isLocallyFreeOfRank D.nonempty_iso hη₁
    (hQ.isSatakeMap_left hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ D.isClassifyingStack D.isSatakeMap
      (leftTransfer hG₁ hG) hη₁ i₁)
    (C := fun BG η S => ∃ q : D.BG ⟶ BG,
      IsInducedClassifyingMap (includeLeftBialgHom k Hd₁ Hd₂) D.η η q ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S
        (representationRestriction X q ≫ D.S ≫ isogenyPullback (leftTransfer hG₁ hG) X))
    ⟨_, i₁, CatTransfer.areNaturallyEquivalentOver_rfl _⟩
  obtain ⟨D₂, hD₂, q₂, j₂, u₂⟩ := exists_langlandsDatum_of_isSatakeMap hG₂ hGd₂
    D.isLocallyFreeOfRank D.nonempty_iso hη₂
    (hQ.isSatakeMap_right hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ D.isClassifyingStack D.isSatakeMap
      (rightTransfer hG₂ hG) hη₂ i₂)
    (C := fun BG η S => ∃ q : D.BG ⟶ BG,
      IsInducedClassifyingMap (includeRightBialgHom k Hd₁ Hd₂) D.η η q ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₂ X) S
        (representationRestriction X q ≫ D.S ≫ isogenyPullback (rightTransfer hG₂ hG) X))
    ⟨_, i₂, CatTransfer.areNaturallyEquivalentOver_rfl _⟩
  obtain ⟨C, -, -, E, E', ⟨rfl, rfl, e₁, e₂⟩, ⟨t₁, t₂, e₃, e₄⟩, hE⟩ :=
    exists_factorFunctors_of_satake hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hG hQ hQd D D₁ D₂ hD₁ hD₂ j₁ j₂ u₁ u₂
  exact ⟨D₁, D₂, C, E, E', hD₁, hD₂, e₁, e₃, t₁, t₂, e₃.trans e₂.symm, e₄.trans e₁.symm, hE⟩

/-- **Two Langlands functors are the parts of one for the product** if they are for the same square
root of the canonical bundle. -/
theorem exists_productDatum (D₁ : LanglandsDatum X P₁ Pd₁) (D₂ : LanglandsDatum X P₂ Pd₂)
    (hθ : D₁.θ = D₂.θ) :
    ∃ (D : LanglandsDatum X Q Qd)
      (E : LanglandsDatum.FactorFunctors (includeLeftBialgHom k Hd₁ Hd₂)
        (includeRightBialgHom k Hd₁ Hd₂) D D₁ D₂)
      (E' : LanglandsDatum.FactorFunctors (includeRightBialgHom k Hd₁ Hd₂)
        (includeLeftBialgHom k Hd₁ Hd₂) D D₂ D₁),
      E'.q₁ = E.q₂ ∧ E'.q₂ = E.q₁ ∧ E'.κ₁ = E.κ₂ ∧ E'.κ₂ = E.κ₁ ∧
      E.IsEquivariant (includeLeftBialgHom k H₁ H₂) (includeRightBialgHom k H₁ H₂) ∧
      E'.IsEquivariant (includeRightBialgHom k H₁ H₂) (includeLeftBialgHom k H₁ H₂) := by
  have : Algebra.Smooth k H₁ := hG₁.1
  obtain ⟨hG, -⟩ := isReductive_tensorProduct hG₁ hG₂
  obtain ⟨hGd, -⟩ := isReductive_tensorProduct hGd₁ hGd₂
  let θ : CanonicalSquareRoot X.hom := ⟨⟨D₂.θ, StatementNotions.isInvertible_of_rank_one
    D₂.isLocallyFreeOfRank⟩, D₂.nonempty_iso.some⟩
  have hη := isClassifyingStack_productClassifyingMap D₁.isClassifyingStack D₂.isClassifyingStack
  have i₁ := isInducedClassifyingMap_fst (ηZ := D₂.η) D₁.isClassifyingStack
  have i₂ := isInducedClassifyingMap_snd (η := D₁.η) D₂.isClassifyingStack
  obtain ⟨S, hS⟩ := exists_isSatakeMap hG hGd θ (hQ.isDual hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ hQd) hη
  obtain ⟨S', hS', s₁, s₂⟩ := exists_isSatakeMap_of_factors θ hG hGd hG₁ hGd₁ hG₂ hGd₂ h₁ h₂ hη
    D₁.isClassifyingStack D₂.isClassifyingStack
    (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
    (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _)) hS
    (hQ.isSatakeMap_left hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ hη hS (leftTransfer hG₁ hG)
      D₁.isClassifyingStack i₁)
    (hQ.isSatakeMap_right hQd hG₁ hG₂ hGd₁ hGd₂ h₁ h₂ hη hS (rightTransfer hG₂ hG)
      D₂.isClassifyingStack i₂) D₁.isSatakeMap D₂.isSatakeMap
  obtain ⟨D, hD, q₁, q₂, j₁, j₂, u₁, u₂⟩ := exists_langlandsDatum_of_isSatakeMap hG hGd
    D₂.isLocallyFreeOfRank D₂.nonempty_iso hη hS'
    (C := fun BG η S => ∃ (q₁ : BG ⟶ D₁.BG) (q₂ : BG ⟶ D₂.BG),
      IsInducedClassifyingMap (includeLeftBialgHom k Hd₁ Hd₂) η D₁.η q₁ ∧
      IsInducedClassifyingMap (includeRightBialgHom k Hd₁ Hd₂) η D₂.η q₂ ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) D₁.S
        (representationRestriction X q₁ ≫ S ≫ isogenyPullback (leftTransfer hG₁ hG) X) ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₂ X) D₂.S
        (representationRestriction X q₂ ≫ S ≫ isogenyPullback (rightTransfer hG₂ hG) X))
    ⟨_, _, i₁, i₂, s₁, s₂⟩
  obtain ⟨C, -, -, E, E', ⟨rfl, rfl, e₁, e₂⟩, ⟨t₁, t₂, e₃, e₄⟩, hE⟩ :=
    exists_factorFunctors_of_satake hG₁ hGd₁ h₁ hG₂ hGd₂ h₂ hG hQ hQd D D₁ D₂ (hθ.trans hD.symm)
      hD.symm j₁ j₂ u₁ u₂
  exact ⟨D, E, E', t₁, t₂, e₃.trans e₂.symm, e₄.trans e₁.symm, hE⟩

end SatakeTheory.MainEquivalence

end

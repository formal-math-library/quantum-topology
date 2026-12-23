import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.SatakeTwist
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.Proofs.Uniqueness
import Canon.Lemmas.MainEquivalence.SatakeUniqueness.TwistRestriction

/-!
# Satake functors of products with given restrictions

Let a Satake functor of a product of two groups restrict to Satake functors of the two factors.  As
Satake functors of the factors are unique up to twists, and twists of both factors are restrictions
of one twist of the product, there is a Satake functor of the product with any given restrictions.

## Main results

* `MainEquivalence.exists_isSatakeMap_of_factors`
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory SSet HopfAlgebra TensorProduct FDComod
  SatakeTheory.MainEquivalence

noncomputable section

namespace MainEquivalence

variable {k H H₁ H₂ A₁ A₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H₁]
  [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [ConnectedSpace (PrimeSpectrum H₂)] [CommRing A₁]
  [HopfAlgebra k A₁] [ConnectedSpace (PrimeSpectrum A₁)] [CommRing A₂] [HopfAlgebra k A₂]
  [ConnectedSpace (PrimeSpectrum A₂)] [Algebra.FiniteType k (A₁ ⊗[k] A₂)]
  [ConnectedSpace (PrimeSpectrum (A₁ ⊗[k] A₂))] {Λ Λ₁ Λ₂ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {Q : BorelTorus k H Λ}
  {Qd : BorelTorus k (A₁ ⊗[k] A₂) (Module.Dual ℤ Λ)} {P₁ : Pinning k H₁ Λ₁}
  {Pd₁ : Pinning k A₁ (Module.Dual ℤ Λ₁)} {P₂ : Pinning k H₂ Λ₂}
  {Pd₂ : Pinning k A₂ (Module.Dual ℤ Λ₂)} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {W₁ W₂ : Prestack k} {η₁ : classifyingPoints k A₁ ⟶ W₁.obj}
  {η₂ : classifyingPoints k A₂ ⟶ W₂.obj}
  {η : classifyingPoints k (A₁ ⊗[k] A₂) ⟶ (prod W₁ W₂).obj}
  {S : representationFamily X (prod W₁ W₂) ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {S₁ : representationFamily X W₁ ⟶ (automorphicFamily k H₁ X : SSet.{u + 1})}
  {S₂ : representationFamily X W₂ ⟶ (automorphicFamily k H₂ X : SSet.{u + 1})}
  {ρ₁ : (automorphicFamily k H X : SSet.{u + 1}) ⟶ automorphicFamily k H₁ X}
  {ρ₂ : (automorphicFamily k H X : SSet.{u + 1}) ⟶ automorphicFamily k H₂ X}

/-- **Satake functors of products with given restrictions.**  If one Satake functor of a product
restricts to Satake functors of the factors, then any two Satake functors of the factors are the
restrictions of one of the product. -/
theorem exists_isSatakeMap_of_factors (θ : SatakeTheory.CanonicalSquareRoot X.hom)
    (hH : IsReductive k H) (hA : IsReductive k (A₁ ⊗[k] A₂)) (hH₁ : IsReductive k H₁)
    (hA₁ : IsReductive k A₁) (hH₂ : IsReductive k H₂) (hA₂ : IsReductive k A₂)
    (h₁ : P₁.IsDual Pd₁) (h₂ : P₂.IsDual Pd₂)
    (hη : IsClassifyingStack k (A₁ ⊗[k] A₂) η) (hη₁ : IsClassifyingStack k A₁ η₁)
    (hη₂ : IsClassifyingStack k A₂ η₂)
    (e₁ : η ≫ (prod.fst W₁ W₂).hom = classifyingPointsMap (includeLeftBialgHom k A₁ A₂) ≫ η₁)
    (e₂ : η ≫ (prod.snd W₁ W₂).hom = classifyingPointsMap (includeRightBialgHom k A₁ A₂) ≫ η₂)
    (hS : IsSatakeMap Q Qd η S)
    (hρ₁ : IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁
      (representationRestriction X (prod.fst W₁ W₂) ≫ S ≫ ρ₁))
    (hρ₂ : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂
      (representationRestriction X (prod.snd W₁ W₂) ≫ S ≫ ρ₂))
    (hS₁ : IsSatakeMap P₁.toBorelTorus Pd₁.toBorelTorus η₁ S₁)
    (hS₂ : IsSatakeMap P₂.toBorelTorus Pd₂.toBorelTorus η₂ S₂) :
    ∃ S' : representationFamily X (prod W₁ W₂) ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      IsSatakeMap Q Qd η S' ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₁ X) S₁
        (representationRestriction X (prod.fst W₁ W₂) ≫ S' ≫ ρ₁) ∧
      AreNaturallyEquivalentOver (automorphicFamily.proj k H₂ X) S₂
        (representationRestriction X (prod.snd W₁ W₂) ≫ S' ≫ ρ₂) := by
  obtain ⟨Z₁, _, _, i₁, hi₁, BZ₁, ηZ₁, hZ₁, m₁, hm₁, τ₁, t₁⟩ :=
    exists_twist_of_isSatakeMap hH₁ hA₁ θ h₁ hη₁ hρ₁ hS₁
  obtain ⟨Z₂, _, _, i₂, hi₂, BZ₂, ηZ₂, hZ₂, m₂, hm₂, τ₂, t₂⟩ :=
    exists_twist_of_isSatakeMap hH₂ hA₂ θ h₂ hη₂ hρ₂ hS₂
  let ηZ : classifyingPoints k (Z₁ ⊗[k] Z₂) ⟶ (prod BZ₁ BZ₂).obj :=
    baseProd.lift (classifyingPointsMap (includeLeftBialgHom k Z₁ Z₂) ≫ ηZ₁)
      (classifyingPointsMap (includeRightBialgHom k Z₁ Z₂) ≫ ηZ₂)
  have hZ : IsClassifyingStack k (Z₁ ⊗[k] Z₂) ηZ :=
    isClassifyingStack_lift hZ₁ hZ₂ (bijective_pointsPair_tensor Z₂)
  obtain ⟨m, hm, c₁, c₂⟩ := exists_isCentralAction_prod hm₁ hm₂ (isCentreInclusion_map hi₁ hi₂)
    hη hZ (BialgHom.ext fun a => by simp [includeLeftBialgHom])
    (BialgHom.ext fun a => by simp [includeRightBialgHom]) e₁ e₂
    (Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _))
    (Over.OverMorphism.ext (Limits.pullback.lift_snd _ _ _))
  refine ⟨representationFamily.twist X m (prod.lift τ₁ τ₂) ≫ S,
    isSatakeMap_twist hH hA hη hZ hm _ hS, ?_, ?_⟩
  · have := twist_comp_representationRestriction c₁ (prod.lift τ₁ τ₂)
    rw [prod.lift_fst] at this
    rwa [Category.assoc, ← Category.assoc, ← this, Category.assoc]
  · have := twist_comp_representationRestriction c₂ (prod.lift τ₁ τ₂)
    rw [prod.lift_snd] at this
    rwa [Category.assoc, ← Category.assoc, ← this, Category.assoc]

end MainEquivalence

end

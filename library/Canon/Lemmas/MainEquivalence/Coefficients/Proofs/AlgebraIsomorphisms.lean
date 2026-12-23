import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EtaleDirectImage
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.IsomorphismInverseImage

/-!
# Direct images along isomorphisms

## Main results

* `SatakeTheory.MainEquivalence.exists_directImage_algEquiv_iso`: restriction of scalars.
* `SatakeTheory.MainEquivalence.nonempty_directImage_iso_derivedPullback_symm`: the inverse image
  along the inverse.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {A B : Type u} [CommRing A]
  [Algebra k A] [Algebra.Smooth k A] [CommRing B] [Algebra k B] (e : A ≃ₐ[k] B)

/-- **The direct image along an isomorphism** is the restriction of scalars along the isomorphism of
the operators. -/
theorem exists_directImage_algEquiv_iso :
    ∃ ρ : differentialOperators k A →ₐ[k] differentialOperators k B,
      (∀ P a, (ρ P).1 (e a) = e (P.1 a)) ∧
        Nonempty (directImage e.toAlgHom ≅ (restrictAlong ρ).mapDerivedCategory) := by
  let := e.toRingHom.toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun r => (e.commutes r).symm
  have : Algebra.Etale A B := .of_equiv (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ => rfl :
    A ≃ₐ[A] B)
  exact ⟨extendOperatorHom k A B, CoarseFunctor.Spencer.extendOperator_algebraMap,
    nonempty_directImage_iso_of_etale fun _ => rfl⟩

/-- The direct image along an isomorphism is the inverse image along the inverse. -/
theorem nonempty_directImage_iso_derivedPullback_symm [Algebra.Smooth k B] :
    Nonempty (directImage e.toAlgHom ≅ derivedPullback e.symm.toAlgHom) := by
  have := isEquivalence_derivedPullback e
  have he : e.symm.toAlgHom.comp e.toAlgHom = AlgHom.id k A := AlgHom.ext e.symm_apply_apply
  obtain ⟨i⟩ := IsInverseImageAlong.nonempty_id_iso
    (isInverseImageAlong_derivedPullback (AlgHom.id k A))
  let j : derivedPullback e.toAlgHom ⋙ derivedPullback e.symm.toAlgHom ≅ 𝟭 _ :=
    derivedPullbackComp _ _ ≪≫ eqToIso (congrArg derivedPullback he) ≪≫ i
  exact ⟨Functor.isoWhiskerLeft (directImage e.toAlgHom) j.symm ≪≫ Functor.isoWhiskerRight
    (asIso (directImageAdjunction e.toAlgHom).counit) (derivedPullback e.symm.toAlgHom)⟩

end SatakeTheory.MainEquivalence

end

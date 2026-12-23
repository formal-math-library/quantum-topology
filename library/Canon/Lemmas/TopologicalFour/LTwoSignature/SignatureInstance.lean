/-
The L²-signature as a signature functional.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local
import Canon.Lemmas.TopologicalFour.LTwoSignature.Signature

/-!
# The L²-signature functional

The `L²`-signature is a signature functional on the group algebra with its conjugate-inverse
involution, natural in injective maps of groups; on the image of `ℂ` it is the ordinary signature,
as `TopologicalFour.LTwo.l2Signature_map_single` says.
-/

open Matrix

noncomputable section

namespace TopologicalFour.LTwo

variable (Γ : Type) [Group Γ]

attribute [local instance] groupStarRing

/-- The conjugate transpose for the involution of the group algebra. -/
theorem conjTranspose_eq_adjointMatrix {ι κ : Type*} (A : Matrix ι κ (MonoidAlgebra ℂ Γ)) :
    Aᴴ = adjointMatrix A := rfl

/-- A congruence by an invertible matrix keeps the signature. -/
theorem l2Signature_conjTranspose_mul_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    {A G : Matrix ι ι (MonoidAlgebra ℂ Γ)} (hA : A.IsHermitian) (hG : IsUnit G) :
    l2Signature (Gᴴ * A * G) = l2Signature A := by
  obtain ⟨u, rfl⟩ := hG
  have hA' : adjointMatrix A = A := (conjTranspose_eq_adjointMatrix Γ A).symm.trans hA.eq
  have hC : (u : Matrix ι ι (MonoidAlgebra ℂ Γ))ᴴ * (↑u⁻¹ : Matrix ι ι (MonoidAlgebra ℂ Γ))ᴴ =
      1 := by rw [← conjTranspose_mul, Units.inv_mul, conjTranspose_one]
  have h := (l2Signature_congr hA' hC).2
  rwa [← conjTranspose_eq_adjointMatrix, conjTranspose_conjTranspose] at h

/-- The `L²`-signature as a signature functional on `ℂ[Γ]`. -/
def l2Functional : SignatureFunctional (MonoidAlgebra ℂ Γ) where
  sig A := l2Signature A
  congr _ _ hA hG := l2Signature_conjTranspose_mul_mul Γ hA hG
  reindex e A hA :=
    l2Signature_reindex ((conjTranspose_eq_adjointMatrix Γ A).symm.trans hA.eq) e
  fromBlocks A D hA hD :=
    l2Signature_fromBlocks ((conjTranspose_eq_adjointMatrix Γ A).symm.trans hA.eq)
      ((conjTranspose_eq_adjointMatrix Γ D).symm.trans hD.eq)
  neg A hA := l2Signature_neg ((conjTranspose_eq_adjointMatrix Γ A).symm.trans hA.eq)

variable {Γ}

/-- An injective map of groups keeps the value of the functional. -/
theorem l2Functional_sig_map {Γ' : Type} [Group Γ'] (f : Γ →* Γ') (hf : Function.Injective f)
    {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι (MonoidAlgebra ℂ Γ)}
    (hA : A.IsHermitian) :
    (l2Functional Γ').sig (A.map (MonoidAlgebra.mapDomainRingHom ℂ f)) =
      (l2Functional Γ).sig A :=
  l2Signature_map f hf ((conjTranspose_eq_adjointMatrix Γ A).symm.trans hA.eq)

end TopologicalFour.LTwo

end

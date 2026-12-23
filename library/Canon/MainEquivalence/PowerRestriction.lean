import Canon.LanglandsStatement.SatakeFunctor.RepresentationSheaf
import Canon.Lemmas.Comodule.Tannaka.Corestriction

/-!
# Representations of powers along homomorphisms

A representation of the power of a group restricts along a homomorphism to that group, one factor at
a time.

## Main definitions

* `MainEquivalence.restrictPower φ V`: the restriction of `V` along `φ`.
-/

universe u

open LanglandsStatement
open scoped TensorProduct

noncomputable section

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {n : ℕ}

/-- One of the coactions of a representation of a power. -/
def factorComodule (V : PowerRepresentation k H₁ n) (i : Fin n) : FDComod.{u, u} k H₁ where
  carrier := V.carrier
  coact := V.coact i
  coassoc := V.coassoc i
  counit := V.counit i

/-- **A representation of a power of a group, restricted along a homomorphism** of groups that is
given on functions. -/
def restrictPower (φ : H₁ →ₐc[k] H₂) (V : PowerRepresentation k H₁ n) :
    PowerRepresentation k H₂ n where
  carrier := V.carrier
  coact i := φ.toCoalgHom.toLinearMap.lTensor V.carrier ∘ₗ V.coact i
  coassoc i := (FDComod.corestrictObj φ.toCoalgHom (factorComodule V i)).coassoc
  counit i := (FDComod.corestrictObj φ.toCoalgHom (factorComodule V i)).counit
  commute {i j} h := by
    have h₁ (a b : V.carrier →ₗ[k] V.carrier ⊗[k] H₁) :
        (φ.toCoalgHom.toLinearMap.lTensor V.carrier ∘ₗ a).rTensor H₂ ∘ₗ
            φ.toCoalgHom.toLinearMap.lTensor V.carrier ∘ₗ b =
          TensorProduct.map (φ.toCoalgHom.toLinearMap.lTensor V.carrier)
            φ.toCoalgHom.toLinearMap ∘ₗ a.rTensor H₁ ∘ₗ b := by
      rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc]
      refine congrArg (· ∘ₗ b) (TensorProduct.ext' fun m x => ?_)
      simp
    have h₂ : TensorProduct.map (φ.toCoalgHom.toLinearMap.lTensor V.carrier)
          φ.toCoalgHom.toLinearMap ∘ₗ (TensorProduct.rightComm k V.carrier H₁ H₁).toLinearMap =
        (TensorProduct.rightComm k V.carrier H₂ H₂).toLinearMap ∘ₗ
          TensorProduct.map (φ.toCoalgHom.toLinearMap.lTensor V.carrier)
            φ.toCoalgHom.toLinearMap := by
      refine TensorProduct.ext_threefold fun m x y => ?_
      simp
    rw [h₁, h₁, V.commute h, ← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc]

end MainEquivalence

end

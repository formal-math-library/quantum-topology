import Canon.ClassicalLanglands.Pinning

/-!
# Products of pinned groups

The product of two pinned groups has the products of the tori and of the Borel subgroups and the
pinning vectors of both groups. Its lattice of characters is the sum of the two lattices.

## Main definitions

* `MainEquivalence.IsProduct`: products of pinned groups.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁]
  [CommRing H₂] [HopfAlgebra k H₂] {X₁ X₂ X : Type u} [AddCommGroup X₁] [Module.Free ℤ X₁]
  [Module.Finite ℤ X₁] [AddCommGroup X₂] [Module.Free ℤ X₂] [Module.Finite ℤ X₂] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X]

/-- The pinned group `P` on `G₁ × G₂` is the product of the pinned groups `P₁` and `P₂`, and the
lattice `X` of its characters is the sum of the lattices `X₁` and `X₂` by the maps `j₁` and `j₂`. -/
structure IsProduct (P₁ : Pinning k H₁ X₁) (P₂ : Pinning k H₂ X₂) (P : Pinning k (H₁ ⊗[k] H₂) X)
    (j₁ : X₁ →+ X) (j₂ : X₂ →+ X) : Prop where
  bijective : Function.Bijective (j₁.coprod j₂)
  torus_tmul : ∀ a b, P.torus (a ⊗ₜ b) = AddMonoidAlgebra.mapDomainBialgHom k j₁ (P₁.torus a) *
    AddMonoidAlgebra.mapDomainBialgHom k j₂ (P₂.torus b)
  borel_eq : P.borel = P₁.borel.map (algebraMap H₁ (H₁ ⊗[k] H₂)) ⊔
    P₂.borel.map (Algebra.TensorProduct.includeRight : H₂ →ₐ[k] H₁ ⊗[k] H₂)
  rootVector_left : ∀ α a b, PointDerivation.toForm k _ (P.rootVector (j₁ α)) (a ⊗ₜ b) =
    PointDerivation.toForm k H₁ (P₁.rootVector α) a * counit (R := k) b
  rootVector_right : ∀ α a b, PointDerivation.toForm k _ (P.rootVector (j₂ α)) (a ⊗ₜ b) =
    counit (R := k) a * PointDerivation.toForm k H₂ (P₂.rootVector α) b

end MainEquivalence

end

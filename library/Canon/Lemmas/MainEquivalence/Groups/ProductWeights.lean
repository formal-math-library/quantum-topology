import Canon.Lemmas.Comodule.ExternalTensor
import Canon.Lemmas.MainEquivalence.Groups.IsogenyRepresentations
import Canon.MainEquivalence.Product

/-!
# Representations of one factor of a product

An irreducible representation of one factor of a product of pinned groups is an irreducible
representation of the product, and its highest weight is the same character of the torus of the
factor.

## Main results

* `MainEquivalence.IsProduct.simple_corestrict_left`
* `MainEquivalence.IsProduct.simple_corestrict_right`
-/

universe u

open CategoryTheory HopfAlgebra
open FDComod (includeLeftBialgHom includeRightBialgHom)
open scoped TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {Λ₁ Λ₂ Λ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁]
  [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {P : Pinning k (H₁ ⊗[k] H₂) Λ}
  {j₁ : Λ₁ →+ Λ} {j₂ : Λ₂ →+ Λ} (h : IsProduct P₁ P₂ P j₁ j₂)

include h

/-- **Representations of the first factor** stay irreducible on the product. -/
theorem IsProduct.simple_corestrict_left {V : FDComod.{u, u} k H₁} (hV : Simple V) {μ : Λ₁}
    (hμ : P₁.toBorelTorus.IsHighestWeight V μ) :
    Simple ((FDComod.corestrict (includeLeftBialgHom k H₁ H₂).toCoalgHom).obj V) ∧
      P.toBorelTorus.IsHighestWeight
        ((FDComod.corestrict (includeLeftBialgHom k H₁ H₂).toCoalgHom).obj V) (j₁ μ) := by
  have : Nontrivial H₂ := (Bialgebra.counitAlgHom k H₂).toRingHom.domain_nontrivial
  refine simple_corestrict_of_injective (Algebra.TensorProduct.includeLeft_injective (S := k)
    (FaithfulSMul.algebraMap_injective k H₂)) (fun a ha => ?_) (fun a => ?_) hV hμ
  · rw [h.borel_eq]
    exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha)
  · exact (h.torus_tmul a 1).trans (by rw [map_one, map_one, mul_one])

/-- **Representations of the second factor** stay irreducible on the product. -/
theorem IsProduct.simple_corestrict_right {V : FDComod.{u, u} k H₂} (hV : Simple V) {μ : Λ₂}
    (hμ : P₂.toBorelTorus.IsHighestWeight V μ) :
    Simple ((FDComod.corestrict (includeRightBialgHom k H₁ H₂).toCoalgHom).obj V) ∧
      P.toBorelTorus.IsHighestWeight
        ((FDComod.corestrict (includeRightBialgHom k H₁ H₂).toCoalgHom).obj V) (j₂ μ) := by
  have : Nontrivial H₁ := (Bialgebra.counitAlgHom k H₁).toRingHom.domain_nontrivial
  refine simple_corestrict_of_injective (Algebra.TensorProduct.includeRight_injective
    (FaithfulSMul.algebraMap_injective k H₁)) (fun b hb => ?_) (fun b => ?_) hV hμ
  · rw [h.borel_eq]
    exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb)
  · exact (h.torus_tmul 1 b).trans (by rw [map_one, map_one, one_mul])

end MainEquivalence

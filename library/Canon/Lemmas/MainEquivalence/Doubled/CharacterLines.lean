import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.Tannaka.Corestriction

/-!
# Representations on which a group acts through a character

The characters of two such representations multiply in the tensor product, and restrict to
subgroups.

## Main results

* `FDComod.coact_tensor_of_coact`: tensor products.
* `FDComod.coact_corestrict_of_coact`: restrictions.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace FDComod

variable {k H P : Type u} [Field k] [CommRing H] [Bialgebra k H] [CommRing P] [Bialgebra k P]
  {M N : FDComod.{u, u} k H} {y y' : H}

/-- Isomorphic representations have the same character. -/
theorem coact_of_iso (e : M ≅ N) (h : ∀ n : N, N.coact n = n ⊗ₜ y) (m : M) :
    M.coact m = m ⊗ₜ y := by
  have h₁ : Hom.toLinearMap e.inv (Hom.toLinearMap e.hom m) = m :=
    LinearMap.congr_fun (congrArg Hom.toLinearMap e.hom_inv_id) m
  have h₂ := Hom.comm_apply e.inv (Hom.toLinearMap e.hom m)
  rwa [h, LinearMap.rTensor_tmul, h₁] at h₂

/-- The characters of two representations multiply. -/
theorem coact_tensor_of_coact (h : ∀ m : M, M.coact m = m ⊗ₜ y) (h' : ∀ n : N, N.coact n = n ⊗ₜ y')
    (x : (M ⊗ N : FDComod k H)) : (M ⊗ N : FDComod k H).coact x = x ⊗ₜ (y * y') := by
  refine LinearMap.congr_fun (f := (M ⊗ N : FDComod k H).coact)
    (g := (TensorProduct.mk k (M ⊗[k] N) H).flip (y * y')) (TensorProduct.ext' fun m n => ?_) x
  refine (tensorCoact_tmul M N m n).trans ?_
  rw [h, h', mulTensor_tmul]
  rfl

/-- The character of a restriction. -/
theorem coact_corestrict_of_coact (π : H →ₐc[k] P) (h : ∀ m : M, M.coact m = m ⊗ₜ y)
    (m : (corestrict π.toCoalgHom).obj M) : ((corestrict π.toCoalgHom).obj M).coact m = m ⊗ₜ π y :=
  congrArg (π.toCoalgHom.toLinearMap.lTensor M) (h m)

end FDComod

end

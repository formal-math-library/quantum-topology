/-
Morita contexts of the structure equivalences of the Morita bicategory.
-/
import Canon.Lemmas.Morita.TensorContext
import Canon.Morita.StructureCells

/-!
# Morita contexts of the structure equivalences

The associator, the unitors and the braiding of the Morita bicategory are bimodules of isomorphisms
of algebras. These isomorphisms respect the tensor products of forms, so their Morita contexts are
compatible with them, if the forms are symmetric.

## Main results

* `Morita.Context.isCompatible_assocEquiv`, `Morita.Context.isCompatible_assocEquiv_symm`
* `Morita.Context.isCompatible_leftEquiv`, `Morita.Context.isCompatible_leftEquiv_symm`
* `Morita.Context.isCompatible_rightEquiv`, `Morita.Context.isCompatible_rightEquiv_symm`
* `Morita.Context.isCompatible_braidEquiv`, `Morita.Context.isCompatible_braidEquiv_symm`
-/

universe u

open CategoryTheory Frobenius

namespace Morita.Context

open Alg2

variable {k : Type u} [CommRing k] {A B C : Alg2.{u} k} {lA : A.carrier →ₗ[k] k}
  {lB : B.carrier →ₗ[k] k} {lC : C.carrier →ₗ[k] k}

/-- The Morita context of the inverse of an isomorphism of algebras that respects the forms. -/
theorem isCompatible_ofAlgEquiv_symm {e : A.carrier ≃ₐ[k] B.carrier}
    (hA : ∀ x y, lA (x * y) = lA (y * x)) (h : ∀ a, lB (e a) = lA a) :
    (ofAlgEquiv e.symm).IsCompatible lB lA :=
  isCompatible_ofAlgEquiv hA fun b => by rw [← h, e.apply_symm_apply]

section

variable (hA : ∀ x y, lA (x * y) = lA (y * x))

include hA

/-- The left unitor respects the forms. -/
theorem isCompatible_leftEquiv : (ofAlgEquiv (leftEquiv A)).IsCompatible
    (LinearMap.mul' k k ∘ₗ TensorProduct.map LinearMap.id lA) lA :=
  isCompatible_ofAlgEquiv hA (tensor_form_lid lA)

/-- The inverse of the left unitor respects the forms. -/
theorem isCompatible_leftEquiv_symm : (ofAlgEquiv (leftEquiv A).symm).IsCompatible lA
    (LinearMap.mul' k k ∘ₗ TensorProduct.map LinearMap.id lA) :=
  isCompatible_ofAlgEquiv_symm (tensor_form_mul_comm (fun x y : k => mul_comm x y) hA)
    (tensor_form_lid lA)

/-- The right unitor respects the forms. -/
theorem isCompatible_rightEquiv : (ofAlgEquiv (rightEquiv A)).IsCompatible
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lA LinearMap.id) lA :=
  isCompatible_ofAlgEquiv hA (tensor_form_rid lA)

/-- The inverse of the right unitor respects the forms. -/
theorem isCompatible_rightEquiv_symm : (ofAlgEquiv (rightEquiv A).symm).IsCompatible lA
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lA LinearMap.id) :=
  isCompatible_ofAlgEquiv_symm (tensor_form_mul_comm hA fun x y : k => mul_comm x y)
    (tensor_form_rid lA)

variable (hB : ∀ x y, lB (x * y) = lB (y * x))

include hB

/-- The braiding respects the forms. -/
theorem isCompatible_braidEquiv : (ofAlgEquiv (braidEquiv A B)).IsCompatible
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lA lB)
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lB lA) :=
  isCompatible_ofAlgEquiv (tensor_form_mul_comm hB hA) (tensor_form_comm lA lB)

/-- The inverse of the braiding respects the forms. -/
theorem isCompatible_braidEquiv_symm : (ofAlgEquiv (braidEquiv A B).symm).IsCompatible
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lB lA)
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lA lB) :=
  isCompatible_ofAlgEquiv_symm (tensor_form_mul_comm hA hB) (tensor_form_comm lA lB)

variable (hC : ∀ x y, lC (x * y) = lC (y * x))

include hC

/-- The associator respects the forms. -/
theorem isCompatible_assocEquiv : (ofAlgEquiv (assocEquiv A B C)).IsCompatible
    (LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.mul' k k ∘ₗ TensorProduct.map lA lB) lC)
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lA (LinearMap.mul' k k ∘ₗ TensorProduct.map lB lC)) :=
  isCompatible_ofAlgEquiv (tensor_form_mul_comm hA (tensor_form_mul_comm hB hC))
    (tensor_form_assoc lA lB lC)

/-- The inverse of the associator respects the forms. -/
theorem isCompatible_assocEquiv_symm : (ofAlgEquiv (assocEquiv A B C).symm).IsCompatible
    (LinearMap.mul' k k ∘ₗ TensorProduct.map lA (LinearMap.mul' k k ∘ₗ TensorProduct.map lB lC))
    (LinearMap.mul' k k ∘ₗ
      TensorProduct.map (LinearMap.mul' k k ∘ₗ TensorProduct.map lA lB) lC) :=
  isCompatible_ofAlgEquiv_symm (tensor_form_mul_comm (tensor_form_mul_comm hA hB) hC)
    (tensor_form_assoc lA lB lC)

end

end Morita.Context

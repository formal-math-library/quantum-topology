/-
Tensor products in which some factors are traded and the others kept.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.Tensor
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# Trading some factors of a tensor product

Two finite index types with a common part give a map between tensor products over them: the
factors of the common part are moved by linear maps, the other factors of the source are paired
with functionals and those of the target are given vectors.

## Main definitions

* `TuraevViro.Excision.tensorSwap`: this map.

## Main results

* `TuraevViro.Excision.tensorSwap_tprod`: its value on pure tensors.
-/

open scoped TensorProduct
open ShortProofs.TuraevViro

noncomputable section

namespace TuraevViro.Excision

variable {k : Type*} [CommSemiring k] {G A A' F F' : Type*} {eG : G → F} {eA : A → F}
  {eG' : G → F'} {eA' : A' → F'} (hg : Function.Bijective (Sum.elim eG eA))
  (hg' : Function.Bijective (Sum.elim eG' eA'))
  {N : F → Type*} [∀ f, AddCommMonoid (N f)] [∀ f, Module k (N f)]
  {N' : F' → Type*} [∀ f, AddCommMonoid (N' f)] [∀ f, Module k (N' f)]
  [Fintype A] (T : ∀ g, N (eG g) →ₗ[k] N' (eG' g)) (α : ∀ a, N (eA a) →ₗ[k] k)
  (β : ∀ a, N' (eA' a))

/-- The factors of the common part moved by `T`, the others of the source paired with `α`, the
others of the target given by `β`. -/
def tensorSwap : (⨂[k] f, N f) →ₗ[k] ⨂[k] f, N' f :=
  tensorUnion hg' T (fun _ => LinearMap.id) ∘ₗ
    (TensorProduct.mk k _ _).flip (PiTensorProduct.tprod k β) ∘ₗ
    (TensorProduct.rid k _).toLinearMap ∘ₗ
    LinearMap.lTensor (⨂[k] g, N (eG g))
      (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k A k).compLinearMap α)) ∘ₗ
    (LinearEquiv.ofBijective (tensorUnion hg (fun _ => LinearMap.id) fun _ => LinearMap.id)
      (bijective_tensorUnion hg _ _ (fun _ => Function.bijective_id)
        fun _ => Function.bijective_id)).symm.toLinearMap

/-- The value on a pure tensor. -/
theorem tensorSwap_tprod (x : ∀ f, N f) (x' : ∀ f, N' f)
    (hG : ∀ g, x' (eG' g) = T g (x (eG g))) (hA : ∀ a, x' (eA' a) = β a) :
    tensorSwap hg hg' T α β (PiTensorProduct.tprod k x) =
      (∏ a, α a (x (eA a))) • PiTensorProduct.tprod k x' := by
  have h₀ : tensorUnion hg (fun _ => LinearMap.id) (fun _ => LinearMap.id)
      (PiTensorProduct.tprod k (fun g => x (eG g)) ⊗ₜ PiTensorProduct.tprod k fun a => x (eA a)) =
      PiTensorProduct.tprod k x :=
    tensorUnion_tprod hg _ _ _ _ x (fun _ => rfl) fun _ => rfl
  simp only [tensorSwap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [(LinearEquiv.symm_apply_eq _).2 h₀.symm, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    map_smul, map_smul, LinearMap.flip_apply, TensorProduct.mk_apply,
    tensorUnion_tprod hg' T _ _ β x' hG hA, PiTensorProduct.lift.tprod,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply]

include hg' in
/-- A target family with given factors exists. -/
theorem exists_swap_family (x : ∀ f, N f) :
    ∃ x' : ∀ f, N' f, (∀ g, x' (eG' g) = T g (x (eG g))) ∧ ∀ a, x' (eA' a) = β a :=
  exists_eq_of_bijective_elim hg' _ β

end TuraevViro.Excision

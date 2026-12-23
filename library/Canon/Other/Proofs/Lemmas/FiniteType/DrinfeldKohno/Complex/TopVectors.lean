import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum

/-!
# Pure tensors of weight vectors

A pure tensor of highest vectors is highest for every block, of the sum of their weights, and the
product of functionals of given weights has the sum of the weights.

## Main definitions

* `Canon.FiniteType.KZ.placeProduct`: the product of functionals on the places.

## Main results

* `Canon.FiniteType.KZ.blockLie_tprod_of_eigen`
* `Canon.FiniteType.KZ.placeProduct_comp_blockLie`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

open SerreAlgebra

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {Y : Type} [AddCommGroup Y] [Module ℂ Y]
  [LieRingModule (D.lieAlgebra ℂ) Y] [LieModule ℂ (D.lieAlgebra ℂ) Y] {m : ℕ}

/-- A block acts on a pure tensor of eigenvectors by the sum of their eigenvalues. -/
theorem blockLie_tprod_of_eigen (S : Finset (Fin m)) (x : D.lieAlgebra ℂ) {v : Fin m → Y}
    {c : Fin m → ℂ} (h : ∀ a ∈ S, ⁅x, v a⁆ = c a • v a) :
    blockLie D Y S x (PiTensorProduct.tprod ℂ v) =
      (∑ a ∈ S, c a) • PiTensorProduct.tprod ℂ v := by
  rw [blockLie_apply, LinearMap.sum_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [placeLie_apply, placeEnd_tprod, LieModule.toEnd_apply_apply, h a ha,
    MultilinearMap.map_update_smul, update_eq_self]

/-- The product of functionals on the places. -/
def placeProduct (ξ : Fin m → Module.Dual ℂ Y) : Module.Dual ℂ (⨂[ℂ] _ : Fin m, Y) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℂ (Fin m) ℂ).compLinearMap ξ)

/-- The product of functionals on a pure tensor. -/
theorem placeProduct_tprod (ξ : Fin m → Module.Dual ℂ Y) (v : Fin m → Y) :
    placeProduct ξ (PiTensorProduct.tprod ℂ v) = ∏ a, ξ a (v a) := by
  simp [placeProduct]

/-- A product of eigen-functionals is one of the sum of their eigenvalues. -/
theorem placeProduct_comp_blockLie (x : D.lieAlgebra ℂ) {ξ : Fin m → Module.Dual ℂ Y}
    {c : Fin m → ℂ} (h : ∀ a y, ξ a ⁅x, y⁆ = c a * ξ a y) :
    placeProduct ξ ∘ₗ blockLie D Y Finset.univ x = (∑ a, c a) • placeProduct ξ := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, blockLie_apply,
    LinearMap.sum_apply, map_sum, placeLie_apply, placeEnd_tprod, placeProduct_tprod,
    LinearMap.smul_apply, Finset.sum_smul, smul_eq_mul, LieModule.toEnd_apply_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun j => ξ j (v j)) (Finset.mem_univ a), update_self, h, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

end Canon.FiniteType.KZ

end

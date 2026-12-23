import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

namespace CrossProductTrivalent

open scoped TensorProduct

/-- The dot product `ℚ³ ⊗ ℚ³ → ℚ`. -/
def evMap : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
  TensorProduct.lift (dotProductBilin ℚ ℚ)

/-- The copairing `1 ↦ ∑ᵢ eᵢ ⊗ eᵢ`. -/
def coevMap : ℚ →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  LinearMap.toSpanSingleton ℚ _ (∑ i : Fin 3, Pi.single i 1 ⊗ₜ[ℚ] Pi.single i 1)

/-- The cross product `ℚ³ ⊗ ℚ³ → ℚ³`. -/
def mulMap : (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  TensorProduct.lift crossProduct

/-- The dual of the cross product, `v ↦ ∑ⱼ eⱼ ⊗ (v × eⱼ)`. -/
def comulMap : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ⊗[ℚ] (Fin 3 → ℚ) :=
  ∑ j : Fin 3, (TensorProduct.mk ℚ _ _ (Pi.single j 1)).comp (crossProduct.flip (Pi.single j 1))

/-- The loop value: the dot product of the copairing is `3`, the dimension of `ℚ³`. -/
theorem evMap_coevMap : evMap (coevMap 1) = 3 := by
  simp [evMap, coevMap, Fin.sum_univ_three, dotProduct]
  norm_num

/-- The cross product of the first two basis vectors is the third one. -/
theorem mulMap_single :
    mulMap (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 1 1) = (Pi.single 2 1 : Fin 3 → ℚ) := by
  change crossProduct _ _ = _
  ext i
  fin_cases i <;> simp [cross_apply]

/-- The bigon value: the cross product after its dual is `2` times the identity,
`∑ⱼ eⱼ × (v × eⱼ) = 3v - v`. -/
theorem mulMap_comulMap (v : Fin 3 → ℚ) : mulMap (comulMap v) = (2 : ℚ) • v := by
  ext i
  fin_cases i <;>
    simp [mulMap, comulMap, Fin.sum_univ_three, cross_apply] <;> ring

/-- The lollipop value: the cross product of the copairing is zero, `∑ᵢ eᵢ × eᵢ = 0`. -/
theorem mulMap_coevMap : mulMap (coevMap 1) = 0 := by
  simp [mulMap, coevMap, Fin.sum_univ_three, cross_self]

/-- The first zigzag: `v ↦ 1 ⊗ v ↦ ∑ᵢ eᵢ ⊗ eᵢ ⊗ v ↦ ∑ᵢ (eᵢ ⬝ v) eᵢ` is the identity. -/
theorem zigzag_left (v : Fin 3 → ℚ) :
    TensorProduct.rid ℚ _ (LinearMap.lTensor _ evMap (TensorProduct.assoc ℚ _ _ _
      (LinearMap.rTensor _ coevMap ((TensorProduct.lid ℚ (Fin 3 → ℚ)).symm v)))) = v := by
  simp only [TensorProduct.lid_symm_apply, LinearMap.rTensor_tmul, coevMap,
    LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.add_tmul, map_add,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, evMap,
    TensorProduct.lift.tmul, dotProductBilin_apply_apply, Fin.sum_univ_three]
  ext j
  fin_cases j <;> simp [dotProduct, Pi.single_apply]

/-- The second zigzag: `v ↦ v ⊗ 1 ↦ ∑ᵢ v ⊗ eᵢ ⊗ eᵢ ↦ ∑ᵢ (v ⬝ eᵢ) eᵢ` is the identity. -/
theorem zigzag_right (v : Fin 3 → ℚ) :
    TensorProduct.lid ℚ _ (LinearMap.rTensor _ evMap ((TensorProduct.assoc ℚ _ _ _).symm
      (LinearMap.lTensor _ coevMap ((TensorProduct.rid ℚ (Fin 3 → ℚ)).symm v)))) = v := by
  simp only [TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul, coevMap,
    LinearMap.toSpanSingleton_apply, one_smul, TensorProduct.tmul_add, map_add,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, evMap,
    TensorProduct.lift.tmul, dotProductBilin_apply_apply, Fin.sum_univ_three]
  ext j
  fin_cases j <;> simp [dotProduct, Pi.single_apply]

end CrossProductTrivalent

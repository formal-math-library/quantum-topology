/-
The module `V_1` of the unrolled quantum group of `sl(2)` at `r = 2` as an algebra with unit.
-/
import Canon.QuantumGroup.UnrolledBraiding
import Canon.QuantumGroup.UnrolledSimple
import Canon.Lemmas.QuantumGroup.UnrolledUniversal

/-!
# The module `V_1` at `r = 2`

At `r = 2` the module `V_1 = typicalModule 2 1` of the unrolled quantum group has the basis
`v_0`, `v_1` of weights `2` and `0`, with `F v_0 = v_1`, `F v_1 = 0`, `K v_0 = -v_0`,
`K v_1 = v_1` and `E = 0`: the vector `v_1` is invariant, and spans a copy of the unit object
that is not a direct summand. The module is an algebra in the category of weight modules, the
algebra `ℂ[x] / (x²)` with `x = v_0` and `1 = v_1`.

## Main definitions and results

* `QuantumGroup.UnrolledSl2.WeightModuleB.atypicalUnit`: the morphism `𝟙 ⟶ V_1`, `c ↦ c v_1`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.atypicalMul`: the multiplication `V_1 ⊗ V_1 ⟶ V_1`.
* `QuantumGroup.UnrolledSl2.WeightModuleB.whiskerLeft_atypicalUnit_comp_atypicalMul`: `v_1` is a
  right unit.
* `QuantumGroup.UnrolledSl2.WeightModuleB.comp_atypicalUnit_ne_id`: the morphism `𝟙 ⟶ V_1` is not
  a split epimorphism.
-/

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

/-- The linear map `c ↦ c v_1` from `ℂ` to `ℂ²`. -/
noncomputable def atypicalUnitMap : ℂ →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.toSpanSingleton ℂ (Fin 2 → ℂ) (Pi.single 1 1)

/-- The multiplication of `ℂ² = ℂ[x] / (x²)`, with `v_0 = x` and `v_1 = 1`:
`v ⊗ w ↦ (v_0 w_1 + v_1 w_0, v_1 w_1)`. -/
noncomputable def atypicalMulMap : (Fin 2 → ℂ) ⊗[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearMap.pi ![
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 0) (LinearMap.proj 1) +
      LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 0),
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (LinearMap.proj 1) (LinearMap.proj 1)]

/-- The coordinate of the product along `v_0`. -/
theorem atypicalMulMap_tmul_zero (v w : Fin 2 → ℂ) :
    atypicalMulMap (v ⊗ₜ[ℂ] w) 0 = v 0 * w 1 + v 1 * w 0 := by
  simp [atypicalMulMap]

/-- The coordinate of the product along `v_1`. -/
theorem atypicalMulMap_tmul_one (v w : Fin 2 → ℂ) :
    atypicalMulMap (v ⊗ₜ[ℂ] w) 1 = v 1 * w 1 := by
  simp [atypicalMulMap]

/-- The highest weight `α + r - 1` of `V_1` at `r = 2` is `2`. -/
theorem atypical_lam : (1 : ℂ) + ((2 : ℕ) : ℂ) - 1 = ((2 : ℕ) : ℂ) := by ring

/-- `E` acts by zero on `V_1` at `r = 2`, because `{2} = 0`. -/
theorem atypical_E_apply (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ E w = 0 := by
  funext i
  rw [highestWeightRep_E_apply]
  split_ifs with h
  · have hc : hwCoeff 2 ((1 : ℂ) + ((2 : ℕ) : ℂ) - 1) ((i : ℕ) + 1) = 0 := by
      have hi : (i : ℕ) = 0 := by omega
      rw [hi, hwCoeff, atypical_lam]
      have h2 : ((2 : ℕ) : ℂ) + 1 - ((0 + 1 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by push_cast; ring
      rw [h2, CGP.qBrace_cast_self (by norm_num), mul_zero, zero_div]
    rw [hc, zero_mul]
    rfl
  · rfl

/-- `F w` has no component along `v_0`. -/
theorem atypical_F_apply_zero (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ F w 0 = 0 := by
  rw [highestWeightRep_F_apply, if_neg (by simp)]

/-- The component of `F w` along `v_1` is the component of `w` along `v_0`. -/
theorem atypical_F_apply_one (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ F w 1 = w 0 := by
  rw [highestWeightRep_F_apply, if_pos (by simp)]
  rfl

/-- `K v_0 = -v_0`. -/
theorem atypical_K_apply_zero (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ K w 0 = -w 0 := by
  rw [highestWeightRep_K_apply, atypical_lam]
  have h : ((2 : ℕ) : ℂ) - 2 * (((0 : Fin 2) : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by simp
  rw [h, CGP.qPow_cast_self (by norm_num), neg_one_mul]

/-- `K v_1 = v_1`. -/
theorem atypical_K_apply_one (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ K w 1 = w 1 := by
  rw [highestWeightRep_K_apply, atypical_lam]
  have h : ((2 : ℕ) : ℂ) - 2 * (((1 : Fin 2) : ℕ) : ℂ) = 0 := by simp
  rw [h, CGP.qPow_zero_eq_one, one_mul]

/-- `K⁻¹ v_0 = -v_0`. -/
theorem atypical_Kinv_apply_zero (w : Fin 2 → ℂ) :
    (typicalModule 2 1).obj.ρ Kinv w 0 = -w 0 := by
  rw [highestWeightRep_Kinv_apply, atypical_lam]
  have h : ((2 : ℕ) : ℂ) - 2 * (((0 : Fin 2) : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by simp
  rw [h, CGP.qPow_neg_eq_inv, CGP.qPow_cast_self (by norm_num)]
  norm_num

/-- `K⁻¹ v_1 = v_1`. -/
theorem atypical_Kinv_apply_one (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ Kinv w 1 = w 1 := by
  rw [highestWeightRep_Kinv_apply, atypical_lam]
  have h : -(((2 : ℕ) : ℂ) - 2 * (((1 : Fin 2) : ℕ) : ℂ)) = 0 := by simp
  rw [h, CGP.qPow_zero_eq_one, one_mul]

/-- `H v_0 = 2 v_0`. -/
theorem atypical_H_apply_zero (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ H w 0 = 2 * w 0 := by
  rw [highestWeightRep_H_apply, atypical_lam]
  simp

/-- `H v_1 = 0`. -/
theorem atypical_H_apply_one (w : Fin 2 → ℂ) : (typicalModule 2 1).obj.ρ H w 1 = 0 := by
  rw [highestWeightRep_H_apply, atypical_lam]
  simp

/-- The multiplication is a homomorphism of representations `V_1 ⊗ V_1 → V_1`. -/
theorem isRepHom_atypicalMulMap :
    Hopf.IsRepHom (Hopf.tensorRep (typicalModule 2 1).obj.ρ (typicalModule 2 1).obj.ρ)
      (typicalModule 2 1).obj.ρ atypicalMulMap := by
  refine isRepHom_of_generators_of_K ?_ ?_ ?_ ?_
  · rw [tensorRep_E]
    refine TensorProduct.ext' fun v w => ?_
    show atypicalMulMap (v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ E w +
        (typicalModule 2 1).obj.ρ E v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ K w) =
      (typicalModule 2 1).obj.ρ E (atypicalMulMap (v ⊗ₜ[ℂ] w))
    rw [atypical_E_apply, atypical_E_apply, atypical_E_apply, TensorProduct.tmul_zero,
      TensorProduct.zero_tmul, add_zero, map_zero]
  · rw [tensorRep_F]
    refine TensorProduct.ext' fun v w => funext fun i => ?_
    fin_cases i
    · show atypicalMulMap ((typicalModule 2 1).obj.ρ Kinv v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ F w +
          (typicalModule 2 1).obj.ρ F v ⊗ₜ[ℂ] w) 0 =
        (typicalModule 2 1).obj.ρ F (atypicalMulMap (v ⊗ₜ[ℂ] w)) 0
      rw [map_add, Pi.add_apply, atypicalMulMap_tmul_zero, atypicalMulMap_tmul_zero,
        atypical_F_apply_zero, atypical_F_apply_zero, atypical_F_apply_zero,
        atypical_F_apply_one, atypical_F_apply_one, atypical_Kinv_apply_zero]
      ring
    · show atypicalMulMap ((typicalModule 2 1).obj.ρ Kinv v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ F w +
          (typicalModule 2 1).obj.ρ F v ⊗ₜ[ℂ] w) 1 =
        (typicalModule 2 1).obj.ρ F (atypicalMulMap (v ⊗ₜ[ℂ] w)) 1
      rw [map_add, Pi.add_apply, atypicalMulMap_tmul_one, atypicalMulMap_tmul_one,
        atypical_F_apply_one, atypical_F_apply_one, atypical_F_apply_one,
        atypical_Kinv_apply_one, atypicalMulMap_tmul_zero]
      ring
  · rw [tensorRep_K]
    refine TensorProduct.ext' fun v w => funext fun i => ?_
    fin_cases i
    · show atypicalMulMap ((typicalModule 2 1).obj.ρ K v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ K w) 0 =
        (typicalModule 2 1).obj.ρ K (atypicalMulMap (v ⊗ₜ[ℂ] w)) 0
      rw [atypicalMulMap_tmul_zero, atypical_K_apply_zero, atypical_K_apply_zero,
        atypical_K_apply_zero, atypical_K_apply_one, atypical_K_apply_one,
        atypicalMulMap_tmul_zero]
      ring
    · show atypicalMulMap ((typicalModule 2 1).obj.ρ K v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ K w) 1 =
        (typicalModule 2 1).obj.ρ K (atypicalMulMap (v ⊗ₜ[ℂ] w)) 1
      rw [atypicalMulMap_tmul_one, atypical_K_apply_one, atypical_K_apply_one,
        atypical_K_apply_one, atypicalMulMap_tmul_one]
  · rw [tensorRep_H]
    refine TensorProduct.ext' fun v w => funext fun i => ?_
    fin_cases i
    · show atypicalMulMap ((typicalModule 2 1).obj.ρ H v ⊗ₜ[ℂ] w +
          v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ H w) 0 =
        (typicalModule 2 1).obj.ρ H (atypicalMulMap (v ⊗ₜ[ℂ] w)) 0
      rw [map_add, Pi.add_apply, atypicalMulMap_tmul_zero, atypicalMulMap_tmul_zero,
        atypical_H_apply_zero, atypical_H_apply_zero, atypical_H_apply_zero,
        atypical_H_apply_one, atypical_H_apply_one, atypicalMulMap_tmul_zero]
      ring
    · show atypicalMulMap ((typicalModule 2 1).obj.ρ H v ⊗ₜ[ℂ] w +
          v ⊗ₜ[ℂ] (typicalModule 2 1).obj.ρ H w) 1 =
        (typicalModule 2 1).obj.ρ H (atypicalMulMap (v ⊗ₜ[ℂ] w)) 1
      rw [map_add, Pi.add_apply, atypicalMulMap_tmul_one, atypicalMulMap_tmul_one,
        atypical_H_apply_one, atypical_H_apply_one, atypical_H_apply_one]
      ring

/-- The unit map sends `c` to `c v_1`. -/
theorem atypicalUnitMap_apply (c : ℂ) : atypicalUnitMap c = c • (Pi.single 1 1 : Fin 2 → ℂ) :=
  rfl

/-- The map `c ↦ c v_1` is a homomorphism from the trivial representation to `V_1`. -/
theorem isRepHom_atypicalUnitMap :
    Hopf.IsRepHom (Hopf.trivialRep ℂ (UnrolledSl2 ℂ (rootQ 2))) (typicalModule 2 1).obj.ρ
      atypicalUnitMap := by
  refine isRepHom_of_generators_of_K ?_ ?_ ?_ ?_ <;>
    refine LinearMap.ext_ring (funext fun i => ?_) <;>
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
  · rw [atypical_E_apply]
    simp [Hopf.trivialRep_apply]
  · fin_cases i
    · show atypicalUnitMap _ 0 = (typicalModule 2 1).obj.ρ F (atypicalUnitMap 1) 0
      rw [atypical_F_apply_zero]
      simp [Hopf.trivialRep_apply]
    · show atypicalUnitMap _ 1 = (typicalModule 2 1).obj.ρ F (atypicalUnitMap 1) 1
      rw [atypical_F_apply_one]
      simp [Hopf.trivialRep_apply, atypicalUnitMap_apply]
  · fin_cases i
    · show atypicalUnitMap _ 0 = (typicalModule 2 1).obj.ρ K (atypicalUnitMap 1) 0
      rw [atypical_K_apply_zero]
      simp [Hopf.trivialRep_apply, atypicalUnitMap_apply]
    · show atypicalUnitMap _ 1 = (typicalModule 2 1).obj.ρ K (atypicalUnitMap 1) 1
      rw [atypical_K_apply_one]
      simp [Hopf.trivialRep_apply]
  · fin_cases i
    · show atypicalUnitMap _ 0 = (typicalModule 2 1).obj.ρ H (atypicalUnitMap 1) 0
      rw [atypical_H_apply_zero]
      simp [Hopf.trivialRep_apply, atypicalUnitMap_apply]
    · show atypicalUnitMap _ 1 = (typicalModule 2 1).obj.ρ H (atypicalUnitMap 1) 1
      rw [atypical_H_apply_one]
      simp [Hopf.trivialRep_apply]

/-- The invariant vector `v_1` of the module `V_1` at `r = 2`, as a morphism from the unit
object. -/
noncomputable def atypicalUnit : 𝟙_ (WeightModuleB 2) ⟶ typicalModule 2 1 :=
  ObjectProperty.homMk ⟨atypicalUnitMap, isRepHom_atypicalUnitMap⟩

/-- The multiplication `V_1 ⊗ V_1 ⟶ V_1` of the module `V_1` at `r = 2`, for which `v_1` is a
unit and `v_0` has square zero. -/
noncomputable def atypicalMul : typicalModule 2 1 ⊗ typicalModule 2 1 ⟶ typicalModule 2 1 :=
  ObjectProperty.homMk ⟨atypicalMulMap, isRepHom_atypicalMulMap⟩

/-- The vector `v_1` is a right unit of the multiplication of `V_1`. -/
theorem whiskerLeft_atypicalUnit_comp_atypicalMul :
    typicalModule 2 1 ◁ atypicalUnit ≫ atypicalMul = (ρ_ (typicalModule 2 1)).hom := by
  ext1
  refine Hopf.FDRep.hom_ext (TensorProduct.ext' fun v c => funext fun i => ?_)
  fin_cases i
  · show atypicalMulMap (v ⊗ₜ[ℂ] atypicalUnitMap c) 0 = (c • v) 0
    rw [atypicalMulMap_tmul_zero, atypicalUnitMap_apply]
    simp [mul_comm]
  · show atypicalMulMap (v ⊗ₜ[ℂ] atypicalUnitMap c) 1 = (c • v) 1
    rw [atypicalMulMap_tmul_one, atypicalUnitMap_apply]
    simp [mul_comm]

/-- The morphism `𝟙 ⟶ V_1` given by `v_1` is not a split epimorphism. -/
theorem comp_atypicalUnit_ne_id (ψ : typicalModule 2 1 ⟶ 𝟙_ (WeightModuleB 2)) :
    ψ ≫ atypicalUnit ≠ 𝟙 (typicalModule 2 1) := by
  intro h
  have h1 : atypicalUnitMap (ψ.hom.1 (Pi.single 0 1 : Fin 2 → ℂ)) 0 =
      (Pi.single 0 1 : Fin 2 → ℂ) 0 :=
    congrArg (fun f : typicalModule 2 1 ⟶ typicalModule 2 1 =>
      f.hom.1 (Pi.single 0 1 : Fin 2 → ℂ) 0) h
  rw [atypicalUnitMap_apply] at h1
  simp at h1

end WeightModuleB

end UnrolledSl2

end QuantumGroup

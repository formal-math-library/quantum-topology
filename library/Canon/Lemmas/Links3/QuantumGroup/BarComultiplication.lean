/-
The values of the bar map and of the conjugate comultiplication of a quantum group.
-/
import Canon.Published3.QuantumGroup.BarComultiplication

/-!
# Values of the bar map and of the conjugate comultiplication

## Main results

* `Published3.QuantumGroup.barEquiv_E` and its companions: the bar map on the generators.
* `Published3.QuantumGroup.barComul_E`, `barComul_F`, `barComul_K`: the conjugate comultiplication.
* `Published3.QuantumGroup.comulOp_mul_eq_mul_barComul`: in rank one, `1 - (q_i - q_i⁻¹) F ⊗ E`
  carries one comultiplication to the other in representations with `E² = F² = 0`.
-/

namespace Published3.QuantumGroup

open _root_.QuantumGroup Uq
open scoped TensorProduct

variable {k : Type*} [Field k] {q : kˣ} {I : Type*} {Λ : Type*} [AddCommGroup Λ]
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The bar map fixes `E_i`. -/
@[simp]
theorem barEquiv_E (i : I) : barEquiv k q R (E k q R i) = E k q⁻¹ R i :=
  barHom_E _ i

/-- The bar map fixes `F_i`. -/
@[simp]
theorem barEquiv_F (i : I) : barEquiv k q R (F k q R i) = F k q⁻¹ R i :=
  barHom_F _ i

/-- The bar map inverts `K_μ`. -/
@[simp]
theorem barEquiv_K (μ : Λ) : barEquiv k q R (K k q R μ) = K k q⁻¹ R (-μ) :=
  barHom_K _ μ

/-- The inverse of the bar map fixes `E_i`. -/
@[simp]
theorem barEquiv_symm_E (i : I) : (barEquiv k q R).symm (E k q⁻¹ R i) = E k q R i :=
  barHom_E _ i

/-- The inverse of the bar map fixes `F_i`. -/
@[simp]
theorem barEquiv_symm_F (i : I) : (barEquiv k q R).symm (F k q⁻¹ R i) = F k q R i :=
  barHom_F _ i

/-- The inverse of the bar map inverts `K_μ`. -/
@[simp]
theorem barEquiv_symm_K (μ : Λ) : (barEquiv k q R).symm (K k q⁻¹ R μ) = K k q R (-μ) :=
  barHom_K _ μ

/-- The conjugate comultiplication at `x` is the conjugate of the comultiplication at the image of
`x` under the bar map. -/
theorem barComul_apply (x : Uq k q R) :
    barComul k q R x = Algebra.TensorProduct.map
      ((barEquiv k q R).symm : Uq k q⁻¹ R →ₐ[k] Uq k q R)
      ((barEquiv k q R).symm : Uq k q⁻¹ R →ₐ[k] Uq k q R)
      (comulOp k q⁻¹ R (barEquiv k q R x)) :=
  rfl

/-- `Δ̄ E_i = E_i ⊗ 1 + K_i⁻¹ ⊗ E_i`. -/
@[simp]
theorem barComul_E (i : I) : barComul k q R (E k q R i) =
    E k q R i ⊗ₜ[k] 1 + K k q R (-R.root i) ⊗ₜ[k] E k q R i := by
  simp [barComul_apply, comulOp_E]

/-- `Δ̄ F_i = F_i ⊗ K_i + 1 ⊗ F_i`. -/
@[simp]
theorem barComul_F (i : I) : barComul k q R (F k q R i) =
    F k q R i ⊗ₜ[k] K k q R (R.root i) + 1 ⊗ₜ[k] F k q R i := by
  simp [barComul_apply, comulOp_F]

/-- `Δ̄ K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem barComul_K (μ : Λ) :
    barComul k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ := by
  simp [barComul_apply, comulOp_K]

/-- For a representation `ρ` of a quantum group of rank one in which `E` and `F` have square zero
the element `Θ = 1 - (q_i - q_i⁻¹) F ⊗ E` satisfies `Δ(u) Θ = Θ Δ̄(u)`. -/
theorem comulOp_mul_eq_mul_barComul {B : Type*} [Ring B] [Algebra k B] [Subsingleton I] (i : I)
    (ρ : Uq k q R →ₐ[k] B) (hE : ρ (E k q R i) * ρ (E k q R i) = 0)
    (hF : ρ (F k q R i) * ρ (F k q R i) = 0)
    (hq : ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ) ≠ 0) {Θ : B ⊗[k] B}
    (hΘ : Θ = 1 - (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ)) •
      (ρ (F k q R i) ⊗ₜ[k] ρ (E k q R i))) (u : Uq k q R) :
    Algebra.TensorProduct.map ρ ρ (comulOp k q R u) * Θ =
      Θ * Algebra.TensorProduct.map ρ ρ (barComul k q R u) := by
  set c := ((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ)
  have hEF : c • (ρ (E k q R i) * ρ (F k q R i)) - c • (ρ (F k q R i) * ρ (E k q R i)) =
      ρ (K k q R (R.root i)) - ρ (K k q R (-R.root i)) := by
    rw [← smul_sub, ← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_smul, smul_smul,
      mul_inv_cancel₀ hq, one_smul, map_sub]
  induction u using Uq.induction_on with
  | algebraMap r => simp only [AlgHom.commutes, Algebra.commutes]
  | E j =>
    obtain rfl := Subsingleton.elim i j
    have h := congrArg (· ⊗ₜ[k] ρ (E k q R i)) hEF
    simp only [TensorProduct.sub_tmul, ← TensorProduct.smul_tmul'] at h
    rw [barComul_E, comulOp_E, hΘ]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, mul_sub, sub_mul, add_mul, mul_add,
      mul_one, one_mul, mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hE,
      TensorProduct.tmul_zero, smul_zero, add_zero]
    linear_combination (norm := module) -h
  | F j =>
    obtain rfl := Subsingleton.elim i j
    have h := congrArg (ρ (F k q R i) ⊗ₜ[k] ·) hEF
    simp only [TensorProduct.tmul_sub, TensorProduct.tmul_smul] at h
    rw [barComul_F, comulOp_F, hΘ]
    simp only [map_add, Algebra.TensorProduct.map_tmul, map_one, mul_sub, sub_mul, add_mul, mul_add,
      mul_one, one_mul, mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, hF,
      TensorProduct.zero_tmul, smul_zero, zero_add]
    linear_combination (norm := module) h
  | K μ =>
    rw [barComul_K, comulOp_K, hΘ, Algebra.TensorProduct.map_tmul, mul_sub, sub_mul, one_mul,
      mul_one, mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, ← map_mul, K_mul_E, K_mul_F, map_smul,
      map_smul, map_mul, map_mul, TensorProduct.smul_tmul_smul, zpow_neg, Units.inv_mul, one_smul]
  | add x y hx hy => rw [map_add, map_add, add_mul, hx, hy, map_add, map_add, mul_add]
  | mul x y hx hy =>
    rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc, map_mul, map_mul]

end Published3.QuantumGroup

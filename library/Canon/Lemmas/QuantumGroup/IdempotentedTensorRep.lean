/-
The representation of the idempotented quantum group on the tensor square of Lusztig's algebra.
-/
import Canon.Lemmas.QuantumGroup.LusztigOperators
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# The action of `U̇ 1_ζ` on `f ⊗ f`

For a weight `ζ`, the generators `E_i` and `F_i` of the idempotented quantum group act on the
tensor square `f ⊗ f` of Lusztig's algebra by

* `E_i = L_i ⊗ 1 + a_i τ_i ⊗ (_i r τ_i⁻¹)` with `a_i = q_i^(-1 - ⟨h_i, ζ⟩) / (1 - q_i²)`,
* `F_i = 1 ⊗ L_i + b_i (_i r τ_i⁻¹) ⊗ τ_i` with `b_i = q_i^(-1 + ⟨h_i, ζ⟩) / (1 - q_i²)`,

where `L_i` is left multiplication by `θ_i`.  This is the limit of the tensor product of a lowest
weight and a highest weight Verma module whose weights go to infinity with difference `ζ`.  The
operator `T_i = τ_i ⊗ τ_i⁻¹` acts on the vectors of weight `μ` by `q_i^(-⟨h_i, μ - ζ⟩)`.

## Main results

* `QuantumGroup.Udot.TensorRep.eOp_mul_fOp_sub`: the commutator of `E_i` and `F_j`.
* `QuantumGroup.Udot.TensorRep.qSerre_eOp`, `qSerre_fOp`: the quantum Serre relations.
* `QuantumGroup.Udot.TensorRep.form_eOp`, `form_fOp`: `E_i` and `F_i` are adjoint, up to `T_i` and
  a power of `q_i`, for the product of the forms of the two factors.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Udot

namespace TensorRep

open LusztigAlgebraB

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (h : I → X →+ ℤ)

/-- The coefficient `a_i = q_i^(-1 - ⟨h_i, ζ⟩) / (1 - q_i²)` of the operator `E_i`. -/
noncomputable def coeffE (ζ : X) (i : I) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) *
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹

/-- The coefficient `b_i = q_i^(-1 + ⟨h_i, ζ⟩) / (1 - q_i²)` of the operator `F_i`. -/
noncomputable def coeffF (ζ : X) (i : I) : RatFunc ℚ :=
  (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) *
    (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹

/-- The operator `E_i = L_i ⊗ 1 + a_i τ_i ⊗ (_i r τ_i⁻¹)` on `f ⊗ f`. -/
noncomputable def eOp (ζ : X) (i : I) :
    Module.End (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  TensorProduct.map (mulTheta C i) 1 +
    coeffE C h ζ i • TensorProduct.map (twistEnd C i) (derTw C i)

/-- The operator `F_i = 1 ⊗ L_i + b_i (_i r τ_i⁻¹) ⊗ τ_i` on `f ⊗ f`. -/
noncomputable def fOp (ζ : X) (i : I) :
    Module.End (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  TensorProduct.map 1 (mulTheta C i) +
    coeffF C h ζ i • TensorProduct.map (derTw C i) (twistEnd C i)

/-- The operator `T_i = τ_i ⊗ τ_i⁻¹` on `f ⊗ f`. -/
noncomputable def tOp (i : I) :
    Module.End (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  TensorProduct.map (twistEnd C i) (twistInvEnd C i)

/-- The operator `T_i⁻¹ = τ_i⁻¹ ⊗ τ_i` on `f ⊗ f`. -/
noncomputable def tInvOp (i : I) :
    Module.End (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  TensorProduct.map (twistInvEnd C i) (twistEnd C i)

theorem tInvOp_mul_tOp (i : I) : tInvOp C i * tOp C i = 1 := by
  rw [tOp, tInvOp, ← TensorProduct.map_mul, twistEnd_mul_twistInvEnd, twistInvEnd_mul_twistEnd,
    TensorProduct.map_one]

/-- `T_k E_i = q^(-k·i) E_i T_k`. -/
theorem tOp_mul_eOp (ζ : X) (k i : I) :
    tOp C k * eOp C h ζ i =
      ((RatFunc.X : RatFunc ℚ) ^ (-C.pairing k i)) • (eOp C h ζ i * tOp C k) := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k i)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have h1 : derTw C i * twistInvEnd C k =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k i)) • (twistInvEnd C k * derTw C i) := by
    rw [twistInvEnd_mul_derTw, smul_smul, zpow_neg, mul_inv_cancel₀ hX, one_smul]
  rw [tOp, eOp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
    ← TensorProduct.map_mul, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    twistEnd_mul_mulTheta, mul_one, one_mul, twistEnd_comm C k i, h1, TensorProduct.map_smul_left,
    TensorProduct.map_smul_right, twistInvEnd_mul_derTw, TensorProduct.map_smul_right, smul_add,
    smul_smul, smul_smul, smul_smul, zpow_neg]
  congr 1
  rw [smul_smul]
  congr 1
  field_simp

/-- `T_k F_i = q^(k·i) F_i T_k`. -/
theorem tOp_mul_fOp (ζ : X) (k i : I) :
    tOp C k * fOp C h ζ i =
      ((RatFunc.X : RatFunc ℚ) ^ (C.pairing k i)) • (fOp C h ζ i * tOp C k) := by
  rw [tOp, fOp, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
    ← TensorProduct.map_mul, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    twistInvEnd_mul_mulTheta, mul_one, one_mul, twistEnd_mul_derTw,
    ← twistEnd_twistInvEnd_comm C i k, TensorProduct.map_smul_right,
    TensorProduct.map_smul_left, smul_add, smul_comm (coeffF C h ζ i)]

open Classical in
/-- The commutator of `E_i` and `F_j` on `f ⊗ f`:
`E_i F_j - F_j E_i = δ_ij q_i² (a_i T_i - b_i T_i⁻¹)`. -/
theorem eOp_mul_fOp_sub (ζ : X) (i j : I) :
    eOp C h ζ i * fOp C h ζ j - fOp C h ζ j * eOp C h ζ i =
      if i = j then ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) •
        (coeffE C h ζ i • tOp C i - coeffF C h ζ i • tInvOp C i) else 0 := by
  have h1 : TensorProduct.map (mulTheta C i) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) *
      TensorProduct.map 1 (mulTheta C j) = TensorProduct.map (mulTheta C i) (mulTheta C j) := by
    rw [← TensorProduct.map_mul, mul_one, one_mul]
  have h1' : TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (mulTheta C j) *
      TensorProduct.map (mulTheta C i) 1 = TensorProduct.map (mulTheta C i) (mulTheta C j) := by
    rw [← TensorProduct.map_mul, mul_one, one_mul]
  have h2 : TensorProduct.map (mulTheta C i) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) *
      TensorProduct.map (derTw C j) (twistEnd C j) =
      TensorProduct.map (mulTheta C i * derTw C j) (twistEnd C j) := by
    rw [← TensorProduct.map_mul, one_mul]
  have h2' : TensorProduct.map (derTw C j) (twistEnd C j) *
      TensorProduct.map (mulTheta C i) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) =
      TensorProduct.map (mulTheta C i * derTw C j) (twistEnd C j) +
        (if i = j then ((RatFunc.X : RatFunc ℚ) ^ (C.pairing j j)) • tInvOp C j else 0) := by
    rw [← TensorProduct.map_mul, mul_one, derTw_mul_mulTheta, TensorProduct.map_add_left]
    congr 1
    split_ifs
    · rw [TensorProduct.map_smul_left, tInvOp]
    · rw [TensorProduct.map_zero_left]
  have h3 : TensorProduct.map (twistEnd C i) (derTw C i) *
      TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (mulTheta C j) =
      TensorProduct.map (twistEnd C i) (mulTheta C j * derTw C i) +
        (if j = i then ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) • tOp C i else 0) := by
    rw [← TensorProduct.map_mul, mul_one, derTw_mul_mulTheta, TensorProduct.map_add_right]
    congr 1
    split_ifs
    · rw [TensorProduct.map_smul_right, tOp]
    · rw [TensorProduct.map_zero_right]
  have h3' : TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (mulTheta C j) *
      TensorProduct.map (twistEnd C i) (derTw C i) =
      TensorProduct.map (twistEnd C i) (mulTheta C j * derTw C i) := by
    rw [← TensorProduct.map_mul, one_mul]
  have h4 : TensorProduct.map (twistEnd C i) (derTw C i) *
      TensorProduct.map (derTw C j) (twistEnd C j) =
      TensorProduct.map (derTw C j) (twistEnd C j) *
        TensorProduct.map (twistEnd C i) (derTw C i) := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, twistEnd_mul_derTw C i j,
      twistEnd_mul_derTw C j i, TensorProduct.map_smul_left, TensorProduct.map_smul_right,
      C.pairing_symm j i]
  rw [eOp, fOp]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h1, h1', h2, h2', h3, h3', h4]
  by_cases hij : i = j
  · subst hij
    simp only [if_true, smul_add, smul_sub, smul_smul, mul_comm (coeffF C h ζ i)]
    rw [mul_comm (coeffE C h ζ i) ((RatFunc.X : RatFunc ℚ) ^ C.pairing i i)]
    abel
  · have hji : ¬ j = i := fun e => hij e.symm
    simp only [if_neg hij, if_neg hji, smul_add, smul_smul, add_zero,
      mul_comm (coeffF C h ζ j)]
    abel

/-- The exponent of the quantum Serre relation is `m + 1` with `m = -a_ij`. -/
theorem exists_serreExp_eq {i j : I} (hij : i ≠ j) :
    ∃ m : ℕ, C.serreExp i j = m + 1 ∧ (m : ℤ) = -C.cartan i j := by
  have hcart : (C.serreExp i j : ℤ) = 1 - C.cartan i j :=
    Int.toNat_of_nonneg (by linarith [C.cartan_nonpos i j hij])
  obtain ⟨m, hm⟩ : ∃ m, C.serreExp i j = m + 1 :=
    Nat.exists_eq_succ_of_ne_zero (by
      intro h0
      rw [h0, Nat.cast_zero] at hcart
      linarith [C.cartan_nonpos i j hij])
  refine ⟨m, hm, ?_⟩
  rw [hm] at hcart
  push_cast at hcart
  linarith

/-- The quantum Serre relations for the operators `L_i ⊗ 1`. -/
theorem qSerre_map_mulTheta_one {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (TensorProduct.map (mulTheta C i) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)))
      (TensorProduct.map (mulTheta C j) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))) = 0 := by
  have h1 := map_qSerre
    (Module.End.rTensorAlgHom (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (mulTheta C i) (mulTheta C j)
  rw [qSerre_mulTheta C hij, map_zero] at h1
  exact h1.symm

/-- The quantum Serre relations for the operators `1 ⊗ L_i`. -/
theorem qSerre_map_one_mulTheta {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (mulTheta C i))
      (TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (mulTheta C j)) = 0 := by
  have h1 := map_qSerre
    (Module.End.lTensorAlgHom (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (mulTheta C i) (mulTheta C j)
  rw [qSerre_mulTheta C hij, map_zero] at h1
  exact h1.symm

/-- The quantum Serre relations for the operators `c_i τ_i ⊗ (_i r τ_i⁻¹)`. -/
theorem qSerre_map_twistEnd_derTw (c : I → RatFunc ℚ) {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (c i • TensorProduct.map (twistEnd C i) (derTw C i))
      (c j • TensorProduct.map (twistEnd C j) (derTw C j)) = 0 := by
  have h1 := map_qSerre
    (Module.End.lTensorAlgHom (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (derTw C i) (derTw C j)
  rw [qSerre_derTw C hij, map_zero] at h1
  have e : ∀ k, c k • TensorProduct.map (twistEnd C k) (derTw C k) =
      TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (derTw C k) *
        (c k • TensorProduct.map (twistEnd C k)
          (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))) := by
    intro k
    rw [mul_smul_comm, ← TensorProduct.map_mul, one_mul, mul_one]
  have e' : ∀ k l, (c k • TensorProduct.map (twistEnd C k)
        (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))) *
      TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) (derTw C l) =
      (1 : RatFunc ℚ) • (TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
        (derTw C l) * (c k • TensorProduct.map (twistEnd C k)
          (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)))) := by
    intro k l
    rw [one_smul, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, one_mul, mul_one, one_mul, mul_one]
  rw [e i, e j]
  refine qSerre_mul_right_eq_zero _ _ (e' i i) (e' i j) (e' j i) ?_ h1.symm
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    twistEnd_comm, mul_comm]

/-- The quantum Serre relations for the operators `c_i (_i r τ_i⁻¹) ⊗ τ_i`. -/
theorem qSerre_map_derTw_twistEnd (c : I → RatFunc ℚ) {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (c i • TensorProduct.map (derTw C i) (twistEnd C i))
      (c j • TensorProduct.map (derTw C j) (twistEnd C j)) = 0 := by
  have h1 := map_qSerre
    (Module.End.rTensorAlgHom (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j) (derTw C i) (derTw C j)
  rw [qSerre_derTw C hij, map_zero] at h1
  have e : ∀ k, c k • TensorProduct.map (derTw C k) (twistEnd C k) =
      TensorProduct.map (derTw C k) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) *
        (c k • TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
          (twistEnd C k)) := by
    intro k
    rw [mul_smul_comm, ← TensorProduct.map_mul, one_mul, mul_one]
  have e' : ∀ k l, (c k • TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
        (twistEnd C k)) *
      TensorProduct.map (derTw C l) (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) =
      (1 : RatFunc ℚ) • (TensorProduct.map (derTw C l)
        (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C)) *
          (c k • TensorProduct.map (1 : Module.End (RatFunc ℚ) (LusztigAlgebraB C))
            (twistEnd C k))) := by
    intro k l
    rw [one_smul, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, one_mul, mul_one, one_mul, mul_one]
  rw [e i, e j]
  refine qSerre_mul_right_eq_zero _ _ (e' i i) (e' i j) (e' j i) ?_ h1.symm
  rw [smul_mul_smul_comm, smul_mul_smul_comm, ← TensorProduct.map_mul, ← TensorProduct.map_mul,
    twistEnd_comm, mul_comm]

/-- The operators `E_i` on `f ⊗ f` satisfy the quantum Serre relations. -/
theorem qSerre_eOp (ζ : X) {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (eOp C h ζ i) (eOp C h ζ j) = 0 := by
  obtain ⟨m, hm, hmc⟩ := exists_serreExp_eq C hij
  have h0 := qSerre_map_mulTheta_one C hij
  have h0' := qSerre_map_twistEnd_derTw C (coeffE C h ζ) hij
  have hii : C.pairing i i = (C.d i : ℤ) * 2 := by rw [CartanDatum.pairing, C.cartan_diag]
  have hij' : C.pairing i j = (C.d i : ℤ) * (-(m : ℤ)) := by rw [CartanDatum.pairing, hmc, neg_neg]
  rw [hm] at h0 h0' ⊢
  rw [eOp, eOp, qSerre_add_add _ m ?hxy ?hxw ?hyz, h0, h0', add_zero]
  case hxy =>
    rw [val_mk0_X_pow_zpow, ← hii, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, twistEnd_mul_mulTheta, TensorProduct.map_smul_left, one_mul,
      mul_one, smul_smul, smul_smul]
    congr 1
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    rw [zpow_neg]
    field_simp
  case hxw =>
    rw [val_mk0_X_pow_zpow, ← hij', mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, twistEnd_mul_mulTheta, TensorProduct.map_smul_left, one_mul,
      mul_one, smul_smul, smul_smul, C.pairing_symm j i]
    congr 1
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    rw [zpow_neg]
    field_simp
  case hyz =>
    have e : (C.d i : ℤ) * (m : ℤ) = -C.pairing i j := by rw [hij']; ring
    rw [val_mk0_X_pow_zpow, e, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, twistEnd_mul_mulTheta, TensorProduct.map_smul_left, one_mul,
      mul_one, smul_smul, smul_smul, mul_comm]

/-- The operators `F_i` on `f ⊗ f` satisfy the quantum Serre relations. -/
theorem qSerre_fOp (ζ : X) {i j : I} (hij : i ≠ j) :
    qSerre (RatFunc ℚ) (Units.mk0 RatFunc.X RatFunc.X_ne_zero ^ C.d i) (C.serreExp i j)
      (fOp C h ζ i) (fOp C h ζ j) = 0 := by
  obtain ⟨m, hm, hmc⟩ := exists_serreExp_eq C hij
  have h0 := qSerre_map_one_mulTheta C hij
  have h0' := qSerre_map_derTw_twistEnd C (coeffF C h ζ) hij
  have hii : C.pairing i i = (C.d i : ℤ) * 2 := by rw [CartanDatum.pairing, C.cartan_diag]
  have hij' : C.pairing i j = (C.d i : ℤ) * (-(m : ℤ)) := by rw [CartanDatum.pairing, hmc, neg_neg]
  rw [hm] at h0 h0' ⊢
  rw [fOp, fOp, qSerre_add_add _ m ?hxy ?hxw ?hyz, h0, h0', add_zero]
  case hxy =>
    rw [val_mk0_X_pow_zpow, ← hii, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, twistEnd_mul_mulTheta, TensorProduct.map_smul_right, one_mul,
      mul_one, smul_smul, smul_smul]
    congr 1
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    rw [zpow_neg]
    field_simp
  case hxw =>
    rw [val_mk0_X_pow_zpow, ← hij', mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, twistEnd_mul_mulTheta, TensorProduct.map_smul_right, one_mul,
      mul_one, smul_smul, smul_smul, C.pairing_symm j i]
    congr 1
    have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i j)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
    rw [zpow_neg]
    field_simp
  case hyz =>
    have e : (C.d i : ℤ) * (m : ℤ) = -C.pairing i j := by rw [hij']; ring
    rw [val_mk0_X_pow_zpow, e, mul_smul_comm, smul_mul_assoc, ← TensorProduct.map_mul,
      ← TensorProduct.map_mul, twistEnd_mul_mulTheta, TensorProduct.map_smul_right, one_mul,
      mul_one, smul_smul, smul_smul, mul_comm]

theorem eOp_tmul (ζ : X) (i : I) (x y : LusztigAlgebraB C) :
    eOp C h ζ i (x ⊗ₜ[RatFunc ℚ] y) = (theta C i * x) ⊗ₜ[RatFunc ℚ] y +
      coeffE C h ζ i • (twist C i x ⊗ₜ[RatFunc ℚ] derTw C i y) :=
  rfl

theorem fOp_tmul (ζ : X) (i : I) (x y : LusztigAlgebraB C) :
    fOp C h ζ i (x ⊗ₜ[RatFunc ℚ] y) = x ⊗ₜ[RatFunc ℚ] (theta C i * y) +
      coeffF C h ζ i • (derTw C i x ⊗ₜ[RatFunc ℚ] twist C i y) :=
  rfl

theorem tOp_tmul (i : I) (x y : LusztigAlgebraB C) :
    tOp C i (x ⊗ₜ[RatFunc ℚ] y) = twist C i x ⊗ₜ[RatFunc ℚ] twistInv C i y :=
  rfl

theorem tInvOp_tmul (i : I) (x y : LusztigAlgebraB C) :
    tInvOp C i (x ⊗ₜ[RatFunc ℚ] y) = twistInv C i x ⊗ₜ[RatFunc ℚ] twist C i y :=
  rfl

/-- The product of the forms of the two factors, a symmetric bilinear form on `f ⊗ f`. -/
noncomputable def tensorForm :
    LinearMap.BilinForm (RatFunc ℚ) (LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :=
  LinearMap.BilinForm.tmul (form C) (form C)

theorem tensorForm_tmul (x y x' y' : LusztigAlgebraB C) :
    tensorForm C (x ⊗ₜ[RatFunc ℚ] y) (x' ⊗ₜ[RatFunc ℚ] y') = form C x x' * form C y y' := by
  rw [tensorForm, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- The form on `f ⊗ f` is symmetric. -/
theorem tensorForm_symm (m m' : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    tensorForm C m m' = tensorForm C m' m := by
  induction m using TensorProduct.induction_on with
  | zero => rw [map_zero, LinearMap.zero_apply, map_zero]
  | tmul x y =>
    induction m' using TensorProduct.induction_on with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | tmul x' y' =>
      rw [tensorForm_tmul, tensorForm_tmul, LusztigAlgebraB.form_symm C x,
        LusztigAlgebraB.form_symm C y]
    | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb]
  | add a b ha hb => rw [map_add, map_add, LinearMap.add_apply, ha, hb]

/-- `τ_i (_i r τ_i⁻¹) = q^(i·i) _i r`. -/
theorem twist_derTw (i : I) (x : LusztigAlgebraB C) :
    twist C i (derTw C i x) = ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) • der C i x := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ (C.pairing i i)) ≠ 0 := zpow_ne_zero _ RatFunc.X_ne_zero
  have h1 := der_twist C i i (twistInv C i x)
  rw [twist_twistInv] at h1
  rw [derTw_apply, h1, smul_smul, zpow_neg, mul_inv_cancel₀ hX, one_smul]

/-- The adjoint of `_i r τ_i⁻¹`, on elements. -/
theorem form_derTw_apply (i : I) (x y : LusztigAlgebraB C) :
    form C (derTw C i x) y =
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) * form C x (twistInv C i (theta C i * y)) := by
  rw [form_derTw, LinearMap.smul_apply, Module.End.mul_apply, twistInvEnd_apply, mulTheta_apply,
    map_smul, smul_eq_mul]

/-- The product of the three powers of `q_i` in the adjunction of `E_i` and `F_i` is `1`. -/
theorem zpow_mul_zpow_mul_zpow (ζ : X) (i : I) :
    (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) *
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) *
        (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) = 1 := by
  rw [← zpow_add₀ RatFunc.X_ne_zero, ← zpow_add₀ RatFunc.X_ne_zero, CartanDatum.pairing,
    C.cartan_diag]
  have e : -(C.d i : ℤ) * (1 + h i ζ) + -(C.d i : ℤ) * (1 - h i ζ) + (C.d i : ℤ) * 2 = 0 := by
    ring
  rw [e, zpow_zero]

/-- `E_i` and `F_i` are adjoint for the form on `f ⊗ f`, up to `T_i` and a power of `q_i`:
`(E_i m, m') = q_i^(-1 - ⟨h_i, ζ⟩) (T_i m, F_i m')`. -/
theorem form_eOp (ζ : X) (i : I) (m m' : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    tensorForm C (eOp C h ζ i m) m' =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) *
        tensorForm C (tOp C i m) (fOp C h ζ i m') := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | tmul x y =>
    induction m' using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul x' y' =>
      have hne := LusztigFree.one_sub_sq_ne_zero C i
      have hz := zpow_mul_zpow_mul_zpow C h ζ i
      rw [eOp_tmul, fOp_tmul, tOp_tmul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, map_add, map_smul, tensorForm_tmul, tensorForm_tmul,
        tensorForm_tmul, tensorForm_tmul, form_theta_mul, form_derTw_apply,
        form_twistInv C i y (theta C i * y'), form_twistInv C i y (twist C i y'),
        twistInv_twist, form_twist C i x (derTw C i x'), twist_derTw, map_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, coeffE, coeffF]
      generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) = pE at hz ⊢
      generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) = pF at hz ⊢
      generalize (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) = pI at hz ⊢
      field_simp
      linear_combination (-(form C x (der C i x') * form C y y')) * hz
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]

/-- `F_i` and `E_i` are adjoint for the form on `f ⊗ f`, up to `T_i⁻¹` and a power of `q_i`:
`(F_i m, m') = q_i^(-1 + ⟨h_i, ζ⟩) (T_i⁻¹ m, E_i m')`. -/
theorem form_fOp (ζ : X) (i : I) (m m' : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    tensorForm C (fOp C h ζ i m) m' =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) *
        tensorForm C (tInvOp C i m) (eOp C h ζ i m') := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply, mul_zero]
  | tmul x y =>
    induction m' using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul x' y' =>
      have hne := LusztigFree.one_sub_sq_ne_zero C i
      have hz := zpow_mul_zpow_mul_zpow C h ζ i
      rw [eOp_tmul, fOp_tmul, tInvOp_tmul, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, map_add, map_smul, tensorForm_tmul, tensorForm_tmul,
        tensorForm_tmul, tensorForm_tmul, form_theta_mul, form_derTw_apply,
        form_twistInv C i x (theta C i * x'), form_twistInv C i x (twist C i x'),
        twistInv_twist, form_twist C i y (derTw C i y'), twist_derTw, map_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, coeffE, coeffF]
      generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + h i ζ)) = pE at hz ⊢
      generalize (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 - h i ζ)) = pF at hz ⊢
      generalize (RatFunc.X : RatFunc ℚ) ^ (C.pairing i i) = pI at hz ⊢
      field_simp
      linear_combination (-(form C x x' * form C y (der C i y'))) * hz
    | add a b ha hb => simp only [map_add, mul_add, ha, hb]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, mul_add, ha, hb]

/-- `E_i (x ⊗ 1) = θ_i x ⊗ 1`. -/
theorem eOp_tmul_one (ζ : X) (i : I) (x : LusztigAlgebraB C) :
    eOp C h ζ i (x ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C)) =
      (theta C i * x) ⊗ₜ[RatFunc ℚ] (1 : LusztigAlgebraB C) := by
  rw [eOp_tmul, derTw_apply, map_one, der_one, TensorProduct.tmul_zero, smul_zero, add_zero]

/-- `F_i (1 ⊗ y) = 1 ⊗ θ_i y`. -/
theorem fOp_one_tmul (ζ : X) (i : I) (y : LusztigAlgebraB C) :
    fOp C h ζ i ((1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] y) =
      (1 : LusztigAlgebraB C) ⊗ₜ[RatFunc ℚ] (theta C i * y) := by
  rw [fOp_tmul, derTw_apply, map_one, der_one, TensorProduct.zero_tmul, smul_zero, add_zero]

end TensorRep

end Udot

end QuantumGroup

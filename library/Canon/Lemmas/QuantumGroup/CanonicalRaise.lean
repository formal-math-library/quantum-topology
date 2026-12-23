/-
Commutators of the operators `∑ b⁻ (b*)⁺` with `E_i` on the first factors.
-/
import Canon.Lemmas.QuantumGroup.CanonicalCommutator
import Canon.Lemmas.QuantumGroup.TensorRaise

/-!
# Commutators of the canonical operators with `E_i` on the first factors

Let `A_ν = ∑ b⁻ (b*)⁺` be the operator of weight `ν` between the first `m` factors and the
factor `m` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)`, and let `E_i` act on the first `m` factors through the
coproduct.  Then `A_ν` commutes with `E_i` when `α_i` does not occur in `ν`, and

`A_(ν+i) E_i - E_i A_(ν+i) = -q_i (K_i⁻¹ E_i^(m) A_ν - A_ν K_i E_i^(m))`,

where `K_i^{±1}` act on the first `m` factors and `E_i^(m)` on the factor `m`
(`canonicalAction_mul_raiseGen_sub`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- Left multiplication by `θ_i` in the second tensor factor composes the operator with `E_i`
on the factor `m`, on the left. -/
theorem lowerRaise_map_id_mulLeft (m : Fin l) (i : I)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    lowerRaise C lam m (TensorProduct.map LinearMap.id
        (LinearMap.mulLeft (RatFunc ℚ) (LusztigAlgebraB.theta C i)) t) =
      factorEnd C lam m (opE C (lam m) i) * lowerRaise C lam m t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, lowerRaise_tmul, lowerRaise_tmul, LinearMap.mulLeft_apply,
      LinearMap.id_apply, raiseAt_mul, raiseAt_theta, ← mul_assoc, ← mul_assoc,
      (lowerUpTo_commute C lam m a m le_rfl _).eq]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add]

/-- Right multiplication by `θ_i` in the second tensor factor composes the operator with `E_i`
on the factor `m`, on the right. -/
theorem lowerRaise_map_id_mulRight (m : Fin l) (i : I)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    lowerRaise C lam m (TensorProduct.map LinearMap.id
        (LinearMap.mulRight (RatFunc ℚ) (LusztigAlgebraB.theta C i)) t) =
      lowerRaise C lam m t * factorEnd C lam m (opE C (lam m) i) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, lowerRaise_tmul, lowerRaise_tmul, LinearMap.mulRight_apply,
      LinearMap.id_apply, raiseAt_mul, raiseAt_theta, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

/-- The commutator with `E_i` on the first `m` factors of the operator of a tensor whose first
factor has weight `μ`: the twisted derivations of the first factor, with `K_i^{±1}` on the
first `m` factors. -/
theorem lowerRaise_mul_raiseGen_sub (m : Fin l) (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    lowerRaise C lam m t * raiseGen C lam m i - raiseGen C lam m i * lowerRaise C lam m t =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((μ.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (lowerRaise C lam m (TensorProduct.map (LusztigAlgebraB.der C i) LinearMap.id t) *
            torusInvUpTo C lam m i -
          torusUpTo C lam m i *
            lowerRaise C lam m
              (TensorProduct.map (LusztigAlgebraB.derRight C i) LinearMap.id t)) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hR := raiseGen_commute C lam m i m le_rfl (raiseHom C (lam m) (b : LusztigAlgebraB C))
    have hT := torusInvUpTo_commute C lam m i m le_rfl
      (raiseHom C (lam m) (b : LusztigAlgebraB C))
    have ha := lowerUpTo_mul_raiseGen_sub C lam i m.is_le' a.2
    have hb : raiseAt C lam m (b : LusztigAlgebraB C) =
        factorEnd C lam m (raiseHom C (lam m) (b : LusztigAlgebraB C)) := rfl
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
      lowerRaise_tmul]
    rw [hb, mul_assoc, ← hR.eq, ← mul_assoc, ← mul_assoc, ← sub_mul, ha, smul_mul_assoc]
    congr 1
    rw [sub_mul, mul_assoc _ (torusInvUpTo C lam m i), hT.eq]
    simp only [mul_assoc]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [add_sub_add_comm, hs, ht, ← smul_add]
    congr 1
    abel

/-- `K_i⁻¹` on the first `m` factors passes the operator of a tensor whose first factor has
weight `μ` with the factor `q^(i·μ)`. -/
theorem torusInvUpTo_mul_lowerRaise (m : Fin l) (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    torusInvUpTo C lam m i * lowerRaise C lam m t =
      ((RatFunc.X : RatFunc ℚ) ^ (μ.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (lowerRaise C lam m t * torusInvUpTo C lam m i) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hT := torusInvUpTo_commute C lam m i m le_rfl
      (raiseHom C (lam m) (b : LusztigAlgebraB C))
    have ha := torusInvUpTo_mul_lowerUpTo C lam i m a.2
    have hb : raiseAt C lam m (b : LusztigAlgebraB C) =
        factorEnd C lam m (raiseHom C (lam m) (b : LusztigAlgebraB C)) := rfl
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, lowerRaise_tmul]
    rw [hb, ← mul_assoc, ha, smul_mul_assoc, mul_assoc, hT.eq, ← mul_assoc]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- The operator of a tensor whose first factor has weight `μ` passes `K_i` on the first `m`
factors with the factor `q^(i·μ)`. -/
theorem lowerRaise_mul_torusUpTo (m : Fin l) (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    lowerRaise C lam m t * torusUpTo C lam m i =
      ((RatFunc.X : RatFunc ℚ) ^ (μ.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (torusUpTo C lam m i * lowerRaise C lam m t) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hT := torusUpTo_commute C lam m i m le_rfl
      (raiseHom C (lam m) (b : LusztigAlgebraB C))
    have ha := lowerUpTo_mul_torusUpTo C lam i m a.2
    have hb : raiseAt C lam m (b : LusztigAlgebraB C) =
        factorEnd C lam m (raiseHom C (lam m) (b : LusztigAlgebraB C)) := rfl
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, lowerRaise_tmul]
    rw [hb, mul_assoc, ← hT.eq, ← mul_assoc, ha, smul_mul_assoc, mul_assoc]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- The operator `∑ b⁻ (b*)⁺` of a weight `ν` in which `α_i` does not occur commutes with `E_i`
on the first `m` factors. -/
theorem canonicalAction_mul_raiseGen_of_eq_zero (m : Fin l) (i : I) {ν : I →₀ ℕ}
    (hν : ν i = 0) :
    canonicalAction C lam m ν * raiseGen C lam m i =
      raiseGen C lam m i * canonicalAction C lam m ν := by
  rw [← sub_eq_zero, canonicalAction_eq_lowerRaise, lowerRaise_mul_raiseGen_sub C lam m i
    (LusztigAlgebraB.canonicalElement_mem_range C ν),
    LusztigAlgebraB.map_der_id_canonicalElement_of_eq_zero C i hν,
    LusztigAlgebraB.map_derRight_id_canonicalElement_of_eq_zero C i hν, map_zero, zero_mul,
    mul_zero, sub_self, smul_zero]

/-- The commutator of the operator `∑ b⁻ (b*)⁺` of weight `ν + α_i` with `E_i` on the first `m`
factors:
`A_(ν+i) E_i^(<m) - E_i^(<m) A_(ν+i) = -q_i ((K_i^(<m))⁻¹ E_i^(m) A_ν - A_ν K_i^(<m) E_i^(m))`. -/
theorem canonicalAction_mul_raiseGen_sub (m : Fin l) (i : I) (ν : I →₀ ℕ) :
    canonicalAction C lam m (ν + Finsupp.single i 1) * raiseGen C lam m i -
        raiseGen C lam m i * canonicalAction C lam m (ν + Finsupp.single i 1) =
      (-(RatFunc.X : RatFunc ℚ) ^ C.d i) •
        (torusInvUpTo C lam m i * factorEnd C lam m (opE C (lam m) i) *
            canonicalAction C lam m ν -
          canonicalAction C lam m ν *
            (torusUpTo C lam m i * factorEnd C lam m (opE C (lam m) i))) := by
  have hT1 := torusInvUpTo_mul_lowerRaise C lam m i
    (LusztigAlgebraB.canonicalElement_mem_range C ν)
  have hT2 := lowerRaise_mul_torusUpTo C lam m i
    (LusztigAlgebraB.canonicalElement_mem_range C ν)
  have hc := torusInvUpTo_commute C lam m i m le_rfl (opE C (lam m) i)
  rw [canonicalAction_eq_lowerRaise, canonicalAction_eq_lowerRaise,
    lowerRaise_mul_raiseGen_sub C lam m i
      (LusztigAlgebraB.canonicalElement_mem_range C (ν + Finsupp.single i 1)),
    LusztigAlgebraB.map_der_id_canonicalElement, LusztigAlgebraB.map_derRight_id_canonicalElement,
    map_smul, map_smul, lowerRaise_map_id_mulLeft, lowerRaise_map_id_mulRight,
    LusztigAlgebraB.sum_pairing_add_single', add_sub_cancel_right, hc.eq,
    mul_assoc (factorEnd C lam m (opE C (lam m) i)), hT1,
    ← mul_assoc (lowerRaise C lam m (LusztigAlgebraB.canonicalElement C ν)), hT2]
  have hs : ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) =
      -(RatFunc.X : RatFunc ℚ) ^ C.d i *
        (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l) := by
    rw [mul_left_comm, inv_X_pow_sub_inv_mul_one_sub_sq, mul_comm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc, hs]

end IntegrableModule.RootForm

end QuantumGroup

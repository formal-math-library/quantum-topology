/-
The operators `∑ b⁻ (b*)⁺` on a tensor product of integrable modules and the generators.
-/
import Canon.Lemmas.QuantumGroup.CanonicalAction
import Canon.Lemmas.QuantumGroup.CanonicalDer
import Canon.Lemmas.QuantumGroup.RaiseCommutator

/-!
# Commutators of the operators `∑ b⁻ (b*)⁺` with the generators

Let `A_ν = ∑ b⁻ (b*)⁺` be the operator of weight `ν` between the first `m` factors and the
factor `m` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` (`QuantumGroup.IntegrableModule.RootForm.canonicalAction`).  With
`F_i` and `K_i^{±1}` on the factor `m` and `F_i` on the first `m` factors (through the
coproduct), this file proves

`A_(ν+i) F_i^(m) - F_i^(m) A_(ν+i) = -q_i (F_i^(<m) K_i^(m) A_ν - A_ν F_i^(<m) (K_i^(m))⁻¹)`

(`canonicalAction_mul_factorEnd_opF_sub`), that `A_ν` commutes with `F_i^(m)` when `α_i` does
not occur in `ν`, and the resulting identity for the sums `∑_ν c_ν A_ν` whose coefficients
satisfy `c_(ν+i) = -q_i⁻¹ c_ν` (`canonicalSum_mul_sub_mul_canonicalSum` in general).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) {l : ℕ} (lam : Fin l → I → ℕ)

/-- The operator `a⁻ b⁺` of `V(λ₁) ⊗ ⋯ ⊗ V(λ_ℓ)` attached to a tensor `a ⊗ b` of `f ⊗ f`: the
first factor acts through the `F_i` on the first `m` factors, the second through the `E_i` on
the factor `m`. -/
noncomputable def lowerRaise (m : Fin l) :
    LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C →ₗ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :=
  TensorProduct.lift
    ((LinearMap.mul (RatFunc ℚ) (Module.End (RatFunc ℚ)
        (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)))).compl₁₂
      (lowerUpTo C lam m).toLinearMap (raiseAt C lam m))

/-- The operator of a pure tensor `a ⊗ b` is `a⁻ b⁺`. -/
theorem lowerRaise_tmul (m : Fin l) (a b : LusztigAlgebraB C) :
    lowerRaise C lam m (a ⊗ₜ[RatFunc ℚ] b) = lowerUpTo C lam m a * raiseAt C lam m b := by
  rw [lowerRaise, TensorProduct.lift.tmul]
  rfl

/-- The operator `∑ b⁻ (b*)⁺` of weight `ν` is the operator of the canonical element. -/
theorem canonicalAction_eq_lowerRaise (m : Fin l) (ν : I →₀ ℕ) :
    canonicalAction C lam m ν = lowerRaise C lam m (LusztigAlgebraB.canonicalElement C ν) :=
  rfl

/-- The action of `f` on the first `r` factors commutes with the operators on a later
factor. -/
theorem lowerUpTo_commute (r : ℕ) (a : LusztigAlgebraB C) (m : Fin l) (hm : r ≤ m)
    (g : Module.End (RatFunc ℚ) (IntegrableModule.RootForm C (lam m))) :
    Commute (lowerUpTo C lam r a) (factorEnd C lam m g) := by
  induction a using LusztigAlgebraB.induction_on with
  | h P =>
    rw [lowerUpTo_mk]
    induction P using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
    | grade1 i => rw [FreeAlgebra.lift_ι_apply]; exact lowerGen_commute C lam r i m hm g
    | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
    | add x y hx hy => rw [map_add]; exact hx.add_left hy

/-- The action of `f` on the factor `m` through the `E_i` is multiplicative. -/
theorem raiseAt_mul (m : Fin l) (a b : LusztigAlgebraB C) :
    raiseAt C lam m (a * b) = raiseAt C lam m a * raiseAt C lam m b := by
  rw [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, factorEnd_mul]
  rfl

/-- Left multiplication by `θ_i` in the first tensor factor composes the operator with `F_i` on
the first factors, on the left. -/
theorem lowerRaise_map_mulLeft (m : Fin l) (i : I)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    lowerRaise C lam m (TensorProduct.map
        (LinearMap.mulLeft (RatFunc ℚ) (LusztigAlgebraB.theta C i)) LinearMap.id t) =
      lowerGen C lam m i * lowerRaise C lam m t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, lowerRaise_tmul, lowerRaise_tmul, LinearMap.mulLeft_apply,
      map_mul, lowerUpTo_theta, LinearMap.id_apply, mul_assoc]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add]

/-- Right multiplication by `θ_i` in the first tensor factor composes the operator with `F_i` on
the first factors, on the right. -/
theorem lowerRaise_map_mulRight (m : Fin l) (i : I)
    (t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C) :
    lowerRaise C lam m (TensorProduct.map
        (LinearMap.mulRight (RatFunc ℚ) (LusztigAlgebraB.theta C i)) LinearMap.id t) =
      lowerRaise C lam m t * lowerGen C lam m i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.map_tmul, lowerRaise_tmul, lowerRaise_tmul, LinearMap.mulRight_apply,
      map_mul, lowerUpTo_theta, LinearMap.id_apply, mul_assoc, mul_assoc]
    congr 1
    rw [raiseAt, LinearMap.comp_apply]
    exact lowerGen_commute C lam m i m le_rfl _
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

/-- The commutator with `F_i` on the factor `m` of the operator of a tensor whose second factor
has weight `ν`: the twisted derivations of the second factor, with `K_i^{±1}` on the factor
`m`. -/
theorem lowerRaise_mul_factorEnd_opF_sub (m : Fin l) (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    lowerRaise C lam m t * factorEnd C lam m (opF C (lam m) i) -
        factorEnd C lam m (opF C (lam m) i) * lowerRaise C lam m t =
      (((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
          (RatFunc.X : RatFunc ℚ) ^
            ((ν.sum fun l k => (k : ℤ) * C.pairing i l) - C.pairing i i)) •
        (lowerRaise C lam m (TensorProduct.map LinearMap.id (LusztigAlgebraB.der C i) t) *
            factorEnd C lam m (opK C (lam m) i) -
          factorEnd C lam m (opKInv C (lam m) i) *
            lowerRaise C lam m
              (TensorProduct.map LinearMap.id (LusztigAlgebraB.derRight C i) t)) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hc1 := lowerUpTo_commute C lam m (a : LusztigAlgebraB C) m le_rfl (opF C (lam m) i)
    have hc2 := lowerUpTo_commute C lam m (a : LusztigAlgebraB C) m le_rfl (opKInv C (lam m) i)
    have hb := raiseHom_mul_opF_sub C (lam m) i b.2
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, LinearMap.id_apply,
      lowerRaise_tmul]
    rw [mul_assoc, ← mul_assoc (factorEnd C lam m (opF C (lam m) i)), ← hc1.eq, mul_assoc,
      ← mul_sub, ← mul_assoc (factorEnd C lam m (opKInv C (lam m) i)), ← hc2.eq, mul_assoc,
      mul_assoc, ← mul_sub, ← mul_smul_comm]
    congr 1
    simp only [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← factorEnd_mul, ← factorEnd_mul, ← factorEnd_mul, ← factorEnd_mul, ← map_sub,
      ← map_sub, hb, map_smul]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [add_sub_add_comm, hs, ht, ← smul_add]
    congr 1
    abel

/-- The operator of a tensor whose second factor has weight `ν` passes `K_i` on the factor `m`
with the factor `q^(i·ν)`. -/
theorem factorEnd_opK_mul_lowerRaise (m : Fin l) (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    factorEnd C lam m (opK C (lam m) i) * lowerRaise C lam m t =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (lowerRaise C lam m t * factorEnd C lam m (opK C (lam m) i)) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hc := lowerUpTo_commute C lam m (a : LusztigAlgebraB C) m le_rfl (opK C (lam m) i)
    have hb := opK_mul_raiseHom C (lam m) i b.2
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, lowerRaise_tmul]
    rw [← mul_assoc, ← hc.eq, mul_assoc, mul_assoc, ← mul_smul_comm]
    congr 1
    simp only [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← factorEnd_mul, ← factorEnd_mul, hb, map_smul]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- The operator of a tensor whose second factor has weight `ν` passes `K_i⁻¹` on the factor
`m` with the factor `q^(i·ν)`. -/
theorem lowerRaise_mul_factorEnd_opKInv (m : Fin l) (i : I) {μ ν : I →₀ ℕ}
    {t : LusztigAlgebraB C ⊗[RatFunc ℚ] LusztigAlgebraB C}
    (ht : t ∈ LinearMap.range (TensorProduct.map (LusztigAlgebraB.weightSpace C μ).subtype
      (LusztigAlgebraB.weightSpace C ν).subtype)) :
    lowerRaise C lam m t * factorEnd C lam m (opKInv C (lam m) i) =
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l)) •
        (factorEnd C lam m (opKInv C (lam m) i) * lowerRaise C lam m t) := by
  obtain ⟨s, rfl⟩ := ht
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    have hc := lowerUpTo_commute C lam m (a : LusztigAlgebraB C) m le_rfl (opKInv C (lam m) i)
    have hb := raiseHom_mul_opKInv C (lam m) i b.2
    simp only [TensorProduct.map_tmul, Submodule.subtype_apply, lowerRaise_tmul]
    rw [← mul_assoc (factorEnd C lam m (opKInv C (lam m) i)), ← hc.eq, mul_assoc, mul_assoc,
      ← mul_smul_comm]
    congr 1
    simp only [raiseAt, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [← factorEnd_mul, ← factorEnd_mul, hb, map_smul]
  | add s t hs ht =>
    simp only [map_add, add_mul, mul_add] at hs ht ⊢
    rw [hs, ht, smul_add]

/-- `(q_i - q_i⁻¹)⁻¹ (1 - q_i²) = -q_i`. -/
theorem inv_X_pow_sub_inv_mul_one_sub_sq (i : I) :
    ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2) = -(RatFunc.X : RatFunc ℚ) ^ C.d i := by
  have hq : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h2 := LusztigFree.one_sub_sq_ne_zero C i
  have h3 : (RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ =
      -(((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ * (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) := by
    field_simp
    ring
  rw [h3, inv_neg, mul_inv, inv_inv, neg_mul, mul_assoc, inv_mul_cancel₀ h2, mul_one]

/-- The operator `∑ b⁻ (b*)⁺` of a weight `ν` in which `α_i` does not occur commutes with `F_i`
on the factor `m`. -/
theorem canonicalAction_mul_factorEnd_opF_of_eq_zero (m : Fin l) (i : I) {ν : I →₀ ℕ}
    (hν : ν i = 0) :
    canonicalAction C lam m ν * factorEnd C lam m (opF C (lam m) i) =
      factorEnd C lam m (opF C (lam m) i) * canonicalAction C lam m ν := by
  rw [← sub_eq_zero, canonicalAction_eq_lowerRaise, lowerRaise_mul_factorEnd_opF_sub C lam m i
    (LusztigAlgebraB.canonicalElement_mem_range C ν),
    LusztigAlgebraB.map_id_der_canonicalElement_of_eq_zero C i hν,
    LusztigAlgebraB.map_id_derRight_canonicalElement_of_eq_zero C i hν, map_zero, zero_mul,
    mul_zero, sub_self, smul_zero]

/-- The commutator of the operator `∑ b⁻ (b*)⁺` of weight `ν + α_i` with `F_i` on the factor
`m`:
`A_(ν+i) F_i^(m) - F_i^(m) A_(ν+i) = -q_i (F_i^(<m) K_i^(m) A_ν - A_ν F_i^(<m) (K_i^(m))⁻¹)`. -/
theorem canonicalAction_mul_factorEnd_opF_sub (m : Fin l) (i : I) (ν : I →₀ ℕ) :
    canonicalAction C lam m (ν + Finsupp.single i 1) * factorEnd C lam m (opF C (lam m) i) -
        factorEnd C lam m (opF C (lam m) i) * canonicalAction C lam m (ν + Finsupp.single i 1) =
      (-(RatFunc.X : RatFunc ℚ) ^ C.d i) •
        (lowerGen C lam m i * factorEnd C lam m (opK C (lam m) i) * canonicalAction C lam m ν -
          canonicalAction C lam m ν *
            (lowerGen C lam m i * factorEnd C lam m (opKInv C (lam m) i))) := by
  have hK1 := factorEnd_opK_mul_lowerRaise C lam m i
    (LusztigAlgebraB.canonicalElement_mem_range C ν)
  have hK2 := lowerRaise_mul_factorEnd_opKInv C lam m i
    (LusztigAlgebraB.canonicalElement_mem_range C ν)
  have hc := lowerGen_commute C lam m i m le_rfl (opKInv C (lam m) i)
  rw [canonicalAction_eq_lowerRaise, canonicalAction_eq_lowerRaise,
    lowerRaise_mul_factorEnd_opF_sub C lam m i
      (LusztigAlgebraB.canonicalElement_mem_range C (ν + Finsupp.single i 1)),
    LusztigAlgebraB.map_id_der_canonicalElement, LusztigAlgebraB.map_id_derRight_canonicalElement,
    map_smul, map_smul, lowerRaise_map_mulLeft, lowerRaise_map_mulRight,
    LusztigAlgebraB.sum_pairing_add_single', add_sub_cancel_right, mul_assoc (lowerGen C lam m i),
    hK1, hc.eq, ← mul_assoc (lowerRaise C lam m (LusztigAlgebraB.canonicalElement C ν)), hK2]
  have hs : ((RatFunc.X : RatFunc ℚ) ^ C.d i - ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹)⁻¹ *
      ((RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l) *
        (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) =
      -(RatFunc.X : RatFunc ℚ) ^ C.d i *
        (RatFunc.X : RatFunc ℚ) ^ (ν.sum fun l k => (k : ℤ) * C.pairing i l) := by
    rw [mul_left_comm, inv_X_pow_sub_inv_mul_one_sub_sq, mul_comm]
  simp only [smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, mul_assoc, hs]

/-- The operator `∑_ν c_ν ∑ b⁻ (b*)⁺` on a vector is the sum of its terms. -/
theorem canonicalSum_apply (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ)
    (w : ⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)) :
    canonicalSum C lam m c w = ∑ᶠ ν : I →₀ ℕ, c ν • canonicalAction C lam m ν w :=
  rfl

/-- Summation of commutators.  Let `A_ν` be the operators `∑ b⁻ (b*)⁺` between the first
factors and the factor `m`, and let `X`, `Z`, `W` be operators with `A_ν X = X A_ν` when `α_i`
does not occur in `ν` and `A_(ν+i) X - X A_(ν+i) = d (Z A_ν - A_ν W)`.  If the coefficients
satisfy `c_(ν+i) d = c_ν`, the sum `S = ∑_ν c_ν A_ν` satisfies `S X - X S = Z S - S W`. -/
theorem canonicalSum_mul_sub_mul_canonicalSum (m : Fin l) (c : (I →₀ ℕ) → RatFunc ℚ) (i : I)
    (d : RatFunc ℚ)
    (X Z W : Module.End (RatFunc ℚ) (⨂[RatFunc ℚ] m : Fin l, IntegrableModule.RootForm C (lam m)))
    (h0 : ∀ ν : I →₀ ℕ, ν i = 0 →
      canonicalAction C lam m ν * X = X * canonicalAction C lam m ν)
    (h1 : ∀ ν : I →₀ ℕ, canonicalAction C lam m (ν + Finsupp.single i 1) * X -
        X * canonicalAction C lam m (ν + Finsupp.single i 1) =
      d • (Z * canonicalAction C lam m ν - canonicalAction C lam m ν * W))
    (hc : ∀ ν : I →₀ ℕ, c (ν + Finsupp.single i 1) * d = c ν) :
    canonicalSum C lam m c * X - X * canonicalSum C lam m c =
      Z * canonicalSum C lam m c - canonicalSum C lam m c * W := by
  refine LinearMap.ext fun w => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, canonicalSum_apply]
  have hf1 := finite_support_smul_canonicalAction C lam m c (X w)
  have hf2 := finite_support_smul_canonicalAction C lam m c w
  have hf3 := finite_support_smul_canonicalAction C lam m c (W w)
  have hfX : (Function.support fun ν : I →₀ ℕ =>
      X (c ν • canonicalAction C lam m ν w)).Finite := by
    refine hf2.subset fun ν hν hzero => hν ?_
    have hzero' : c ν • canonicalAction C lam m ν w = 0 := hzero
    change X (c ν • canonicalAction C lam m ν w) = 0
    rw [hzero', map_zero]
  have hfZ : (Function.support fun ν : I →₀ ℕ =>
      Z (c ν • canonicalAction C lam m ν w)).Finite := by
    refine hf2.subset fun ν hν hzero => hν ?_
    have hzero' : c ν • canonicalAction C lam m ν w = 0 := hzero
    change Z (c ν • canonicalAction C lam m ν w) = 0
    rw [hzero', map_zero]
  rw [map_finsum X hf2, map_finsum Z hf2, ← finsum_sub_distrib hf1 hfX,
    ← finsum_sub_distrib hfZ hf3]
  have hg0 : ∀ ν : I →₀ ℕ, ν i = 0 →
      c ν • canonicalAction C lam m ν (X w) - X (c ν • canonicalAction C lam m ν w) = 0 := by
    intro ν hν
    have h := LinearMap.congr_fun (h0 ν hν) w
    rw [Module.End.mul_apply, Module.End.mul_apply] at h
    rw [map_smul, h, sub_self]
  have hg1 : ∀ ν : I →₀ ℕ,
      c (ν + Finsupp.single i 1) • canonicalAction C lam m (ν + Finsupp.single i 1) (X w) -
          X (c (ν + Finsupp.single i 1) •
            canonicalAction C lam m (ν + Finsupp.single i 1) w) =
        Z (c ν • canonicalAction C lam m ν w) - c ν • canonicalAction C lam m ν (W w) := by
    intro ν
    have h := LinearMap.congr_fun (h1 ν) w
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply] at h
    rw [map_smul, ← smul_sub, h, smul_smul, hc, map_smul, smul_sub]
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ
    (Set.range fun ν : I →₀ ℕ => ν + Finsupp.single i 1) ?_,
    finsum_mem_range (add_left_injective (Finsupp.single i 1))]
  · exact finsum_congr hg1
  · intro ν hν
    refine ⟨fun _ => ?_, fun _ => Set.mem_univ _⟩
    by_cases hνi : ν i = 0
    · exact (hν (hg0 ν hνi)).elim
    · exact ⟨ν - Finsupp.single i 1, (LusztigAlgebraB.eq_tsub_add_single hνi).symm⟩

end IntegrableModule.RootForm

end QuantumGroup

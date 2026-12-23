import Canon.Models.QuantumSl2H.RibbonABMain


noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace RibbonAB

attribute [local instance] isAdicComplete_UU

structure ComulGen (𝓗 : TopologicalHopfAlgebra ℚ UU) : Prop where
  H : 𝓗.comul H = ιc _ (prim H)
  E : 𝓗.comul E = ιc _ (E ⊗ₜ 1 + K ⊗ₜ E)
  Fq : 𝓗.comul Fq = ιc _ (Fq ⊗ₜ Kinv + 1 ⊗ₜ Fq)

theorem sl2_Kinv_mul_K : Kinv * K = 1 := balancedUnit.val_inv
theorem sl2_K_mul_Kinv : K * Kinv = 1 := balancedUnit.inv_val

theorem sl2_monomial_smul_pow (r : ℚ) (a : U) (n : ℕ) :
    (monomial n (r • a ^ n) : UU) = (monomial n r : ℚ⟦X⟧) • C a ^ n := by
  ext m
  rw [Topo.smul_eq, ← map_pow, coeff_mul_C, coeff_map, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [Algebra.smul_def]

theorem sl2_X_pow_mul (N : ℕ) (y : UU) : X ^ N * y = (X ^ N : ℚ⟦X⟧) • y := by
  rw [Topo.smul_eq, map_pow, map_X]

abbrev sl2dH : U ⊗[ℚ] U := hU ⊗ₜ 1 + 1 ⊗ₜ hU

theorem sl2_sum_antidiagonal_dH (s : ℚ) (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, ((s ^ p.1 / p.1.factorial : ℚ) • hU ^ p.1) ⊗ₜ[ℚ]
      ((s ^ p.2 / p.2.factorial : ℚ) • hU ^ p.2) = (s ^ k / k.factorial : ℚ) • sl2dH ^ k := by
  have hc : Commute (hU ⊗ₜ[ℚ] (1 : U)) (1 ⊗ₜ hU) := by
    simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]
  rw [hc.add_pow, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, one_mul, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  rw [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have hf := Nat.choose_mul_factorial_mul_factorial hmk
  have h1 : (k.factorial : ℚ) = k.choose m * m.factorial * (k - m).factorial := by
    exact_mod_cast hf.symm
  have h2 : s ^ k = s ^ m * s ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hmk]
  rw [h1, h2]
  have h3 : (k.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmk).ne'
  field_simp

theorem sl2_coeff_monomial_smul_C (r : ℚ) (n k : ℕ) (z : U ⊗[ℚ] U) :
    coeff k ((monomial n r : ℚ⟦X⟧) • (C z : UU2)) = if k = n then r • z else 0 := by
  show coeff k (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) (monomial n r) * C z) = _
  rw [coeff_mul_C, coeff_map, coeff_monomial]
  split_ifs <;> simp [Algebra.smul_def]

variable {𝓗 : TopologicalHopfAlgebra ℚ UU}

theorem tE_comul_mul (x y : UU) :
    tensorEquiv (𝓗.comul (x * y)) = tensorEquiv (𝓗.comul x) * tensorEquiv (𝓗.comul y) := by
  rw [comul_mul'', tensorEquiv_completedMul]

theorem tE_comul_one : tensorEquiv (𝓗.comul 1) = 1 := by
  have h1 : (1 : UU) = C (1 : U) := (map_one _).symm
  rw [𝓗.comul_one, h1, tensorEquiv_of_C, ← Algebra.TensorProduct.one_def, map_one]

variable (hC : ComulGen 𝓗)
include hC

theorem tE_comul_H : tensorEquiv (𝓗.comul H) = C sl2dH := by
  have h1 : (1 : UU) = C (1 : U) := (map_one _).symm
  rw [hC.H, prim, map_add, map_add, h1, show H = C hU from rfl, tensorEquiv_of_C,
    tensorEquiv_of_C, map_add]

theorem tE_comul_H_pow (n : ℕ) : tensorEquiv (𝓗.comul (H ^ n)) = C (sl2dH ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tE_comul_one, map_one]
  | succ n ih => rw [pow_succ, tE_comul_mul, ih, tE_comul_H hC, pow_succ, map_mul]

theorem coeff_tE_comul_K (k : ℕ) :
    coeff k (tensorEquiv (𝓗.comul K)) = ((1 / 8 : ℚ) ^ k / k.factorial : ℚ) • sl2dH ^ k := by
  have hd := Deform.UU_decomp (k + 1) K
  rw [sl2_X_pow_mul] at hd
  rw [hd, map_add, map_add, map_smul, map_smul, map_add, map_sum, map_sum, map_sum]
  have h0 : ∀ z : UU2, coeff k ((X ^ (k + 1) : ℚ⟦X⟧) • z) = 0 := fun z => by
    show coeff k (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) (X ^ (k + 1)) * z) = 0
    rw [map_pow, map_X, coeff_X_pow_mul']
    simp
  rw [h0, add_zero]
  have hn : ∀ n, coeff k (tensorEquiv (𝓗.comul (monomial n (coeff n K)))) =
      if k = n then ((1 / 8 : ℚ) ^ n / n.factorial : ℚ) • sl2dH ^ n else 0 := fun n => by
    rw [show coeff n K = ((1 / 8 : ℚ) ^ n / n.factorial : ℚ) • hU ^ n from coeff_mk _ _,
      sl2_monomial_smul_pow, map_smul, map_smul, show C hU = H from rfl, tE_comul_H_pow hC,
      sl2_coeff_monomial_smul_C]
  simp only [hn]
  rw [Finset.sum_ite_eq]
  simp

theorem comul_K' : 𝓗.comul K = ιc _ (K ⊗ₜ K) := by
  apply tensorEquiv.injective
  ext k
  rw [coeff_tE_comul_K hC, coeff_tensorEquiv_of, ← sl2_sum_antidiagonal_dH]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [show ∀ n, coeff n K = ((1 / 8 : ℚ) ^ n / n.factorial : ℚ) • hU ^ n from
    fun n => coeff_mk _ _]

theorem comul_Kinv' : 𝓗.comul Kinv = ιc _ (Kinv ⊗ₜ Kinv) := by
  have e1 : completedMul (UU ⊗[ℚ⟦X⟧] UU) (ιc _ (Kinv ⊗ₜ Kinv)) (𝓗.comul K) =
      ιc (UU ⊗[ℚ⟦X⟧] UU) 1 := by
    rw [comul_K' hC, mulC_of, Algebra.TensorProduct.tmul_mul_tmul, sl2_Kinv_mul_K]
    rfl
  calc 𝓗.comul Kinv = completedMul _ (ιc (UU ⊗[ℚ⟦X⟧] UU) 1) (𝓗.comul Kinv) :=
        (one_mulC _).symm
    _ = completedMul _ (completedMul _ (ιc _ (Kinv ⊗ₜ Kinv)) (𝓗.comul K)) (𝓗.comul Kinv) := by
        rw [e1]
    _ = completedMul _ (ιc _ (Kinv ⊗ₜ Kinv)) (𝓗.comul (K * Kinv)) := by
        rw [mulC_assoc, comul_mul'']
    _ = ιc _ (Kinv ⊗ₜ Kinv) := by
        rw [sl2_K_mul_Kinv, 𝓗.comul_one]
        exact mulC_one _

omit hC in
theorem antipode_series (r : ℕ → ℚ) (a a' : U) (ha : ∀ n, 𝓗.antipode (C a ^ n) = C a' ^ n) :
    𝓗.antipode (mk fun n => r n • a ^ n) = mk fun n => r n • a' ^ n := by
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := 𝔥) _ fun N => ?_
  rw [SModEq.zero]
  set y : UU := mk fun n => r n • a ^ n
  set y' : UU := mk fun n => r n • a' ^ n
  have hP : 𝓗.antipode (∑ n ∈ Finset.range N, monomial n (coeff n y)) =
      ∑ n ∈ Finset.range N, monomial n (coeff n y') := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [show coeff n y = r n • a ^ n from coeff_mk _ _,
      show coeff n y' = r n • a' ^ n from coeff_mk _ _, sl2_monomial_smul_pow,
      sl2_monomial_smul_pow, map_smul, ha]
  have hd := Deform.UU_decomp N y
  have hd' := Deform.UU_decomp N y'
  rw [sl2_X_pow_mul] at hd hd'
  have e1 : 𝓗.antipode y - ∑ n ∈ Finset.range N, monomial n (coeff n y') =
      (X ^ N : ℚ⟦X⟧) • 𝓗.antipode (mk fun n => coeff (n + N) y) := by
    conv_lhs => arg 1; rw [hd]
    rw [map_add, hP, map_smul, add_sub_cancel_left]
  have e2 : y' - ∑ n ∈ Finset.range N, monomial n (coeff n y') =
      (X ^ N : ℚ⟦X⟧) • (mk fun n => coeff (n + N) y') := by
    conv_lhs => arg 1; rw [hd']
    rw [add_sub_cancel_left]
  rw [← sub_sub_sub_cancel_right _ _ (∑ n ∈ Finset.range N, monomial n (coeff n y')), e1, e2,
    ← smul_sub]
  exact Deform.mem_pow_smul_top.mpr ⟨_, rfl⟩

omit hC in
theorem sl2_expH_neg (s : ℚ) :
    expH (-s) = mk fun n => (s ^ n / n.factorial : ℚ) • (-hU) ^ n := by
  ext n
  rw [expH, coeff_mk, coeff_mk, neg_pow hU, show (-1 : U) ^ n = algebraMap ℚ U ((-1) ^ n) by simp,
    ← Algebra.smul_def, smul_smul]
  congr 1
  rw [neg_pow s]
  ring

variable (hS : RibbonAlg.AntipodeHyp 𝓗)
include hS

omit hC in
theorem antipode_H_pow (n : ℕ) : 𝓗.antipode (C hU ^ n) = C (-hU) ^ n := by
  rw [map_neg]
  induction n with
  | zero => rw [pow_zero, pow_zero, antipode_one']
  | succ n ih =>
    rw [pow_succ, hS.mul, ih, show C hU = H from rfl, hS.gen.1]
    exact (pow_succ' _ _).symm

omit hC in
theorem antipode_expH (s : ℚ) : 𝓗.antipode (expH s) = expH (-s) := by
  rw [sl2_expH_neg]
  exact antipode_series _ _ _ (antipode_H_pow hS)

omit hC in
theorem antipode_K : 𝓗.antipode K = Kinv := by
  rw [antipode_expH hS, show -(1 / 8 : ℚ) = -1 / 8 by norm_num]

omit hC in
theorem antipode_Kinv : 𝓗.antipode Kinv = K := by
  rw [antipode_expH hS, show -(-1 / 8 : ℚ) = 1 / 8 by norm_num]

theorem comul_antipode_E :
    𝓗.comul (𝓗.antipode E) = map (sS 𝓗) (flipC (𝓗.comul E)) := by
  rw [hS.gen.2.1, map_neg, comul_mul'', comul_Kinv' hC, hC.E, mulC_of, map_of', map_of',
    ← map_neg]
  congr 1
  rw [mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    sl2_Kinv_mul_K, mul_one]
  simp only [map_add, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul]
  rw [antipode_one', hS.gen.2.1, antipode_K hS, tmul_neg, neg_tmul]
  abel

theorem comul_antipode_Fq :
    𝓗.comul (𝓗.antipode Fq) = map (sS 𝓗) (flipC (𝓗.comul Fq)) := by
  rw [hS.gen.2.2, map_neg, comul_mul'', comul_K' hC, hC.Fq, mulC_of, map_of', map_of',
    ← map_neg]
  congr 1
  rw [add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    sl2_Kinv_mul_K, one_mul]
  simp only [map_add, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TensorProduct.map_tmul]
  rw [antipode_one', hS.gen.2.2, antipode_Kinv hS, tmul_neg, neg_tmul]
  abel

theorem comul_antipode_H :
    𝓗.comul (𝓗.antipode H) = map (sS 𝓗) (flipC (𝓗.comul H)) := by
  rw [hS.gen.1, map_neg, hC.H, map_of', map_of', ← map_neg]
  congr 1
  simp [prim, antipode_one', hS.gen.1, tmul_neg, neg_tmul]

omit hC hS in
theorem isHausdorff_mop : IsHausdorff 𝔥 UU2ᵐᵒᵖ := by
  refine ⟨fun x hx => ?_⟩
  have h0 : MulOpposite.unop x = 0 := IsHausdorff.haus' (I := 𝔥) _ fun n => by
    have h := hx n
    rw [SModEq.zero] at h ⊢
    exact Completed.map_mem_pow_smul_top (MulOpposite.opLinearEquiv ℚ⟦X⟧).symm.toLinearMap h
  simpa using congrArg MulOpposite.op h0

omit hC in
def comulS : UU →ₐ[ℚ⟦X⟧] UU2ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv ℚ⟦X⟧).toLinearMap ∘ₗ tensorEquiv.toLinearMap ∘ₗ
      𝓗.comul ∘ₗ 𝓗.antipode)
    (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, antipode_one', tE_comul_one]
      rfl)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hS.mul, tE_comul_mul]
      rfl)

omit hC in
def sSComulOp : UU →ₐ[ℚ⟦X⟧] UU2ᵐᵒᵖ :=
  AlgHom.ofLinearMap ((MulOpposite.opLinearEquiv ℚ⟦X⟧).toLinearMap ∘ₗ tensorEquiv.toLinearMap ∘ₗ
      map (sS 𝓗) ∘ₗ flipC ∘ₗ 𝓗.comul)
    (by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [𝓗.comul_one, map_of', map_of']
      have e : sS 𝓗 ((TensorProduct.comm ℚ⟦X⟧ UU UU).toLinearMap (1 ⊗ₜ 1)) = 1 ⊗ₜ 1 := by
        simp [antipode_one']
      rw [e, ← 𝓗.comul_one, tE_comul_one]
      rfl)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [comul_mul'', flipC_mul, map_sS_mul hS.mul, tensorEquiv_completedMul]
      rfl)

theorem comul_antipode_sl2 (x : UU) :
    𝓗.comul (𝓗.antipode x) = map (sS 𝓗) (flipC (𝓗.comul x)) := by
  have := isHausdorff_mop
  have h := algHom_ext (comulS hS) (sSComulOp hS)
    (congrArg (fun z => MulOpposite.op (tensorEquiv z)) (comul_antipode_E hC hS))
    (congrArg (fun z => MulOpposite.op (tensorEquiv z)) (comul_antipode_Fq hC hS))
    (congrArg (fun z => MulOpposite.op (tensorEquiv z)) (comul_antipode_H hC hS))
  have hx := congrArg MulOpposite.unop (AlgHom.congr_fun h x)
  exact tensorEquiv.injective hx

theorem comul_drinfeldElement_mul_sl2 {R : UU ⊗̂[ℚ] UU} (hR : 𝓗.IsQuasitriangularElement R) :
    completedMul _ (𝓗.comul (𝓗.drinfeldElement R)) (RibbonAlg.rrOf R) =
      ιc _ (𝓗.drinfeldElement R ⊗ₜ 𝓗.drinfeldElement R) :=
  comul_drinfeldElement_mul_of hS.mul (comul_antipode_sl2 hC hS) hR

theorem comul_antipode_mul_sl2 {R : UU ⊗̂[ℚ] UU} (hR : 𝓗.IsQuasitriangularElement R) {v : UU}
    (hv : completedMul _ (𝓗.comul v) (RibbonAlg.rrOf R) = ιc _ (v ⊗ₜ v)) :
    completedMul _ (𝓗.comul (𝓗.antipode v)) (RibbonAlg.rrOf R) =
      ιc _ (𝓗.antipode v ⊗ₜ 𝓗.antipode v) :=
  comul_antipode_mul_of hS.mul (comul_antipode_sl2 hC hS) hR hv

end RibbonAB

end UhSl2

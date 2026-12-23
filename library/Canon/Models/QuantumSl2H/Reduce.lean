import Canon.Models.QuantumSl2H.Cartan

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UhSl2.CMul

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

/-- The truncation `Θ_N = Σ_{m ≤ N} θₘ Fᵐ ⊗ Eᵐ` of the quasi-R-matrix. -/
abbrev thetaTrunc (F : UU) (N : ℕ) : UU ⊗[ℚ⟦X⟧] UU := ser thetaRed (F ⊗ₜ[ℚ⟦X⟧] E) N

namespace RMat

theorem H_mul_expH (s : ℚ) : H * expH s = expH s * H := by
  ext n
  rw [H, gen, coeff_C_mul, coeff_mul_C, expH, coeff_mk, mul_smul_comm, smul_mul_assoc,
    ← pow_succ', ← pow_succ]

theorem C_smul (c : ℚ) (x : UU) :
    (C c : ℚ⟦X⟧) • x = C (algebraMap ℚ U c) * x := by
  change PowerSeries.map _ (C c) * x = _
  rw [map_C]

theorem H_mul_E_smul : H * E = E * H + (C (2 : ℚ) : ℚ⟦X⟧) • E := by
  rw [C_smul, map_ofNat, map_ofNat, ← H_mul_E]
  abel

theorem H_mul_F_smul {F : UU} (hF : H * F - F * H = -(2 * F)) :
    H * F = F * H + (C (-2 : ℚ) : ℚ⟦X⟧) • F := by
  rw [C_smul, map_neg, map_ofNat, map_neg, map_ofNat, neg_mul, ← hF]
  abel

theorem Kinv_mul_K : Kinv * K = 1 := by
  rw [expH_mul_expH]; norm_num [expH_zero]

theorem K_mul_Kinv : K * Kinv = 1 := by
  rw [expH_mul_expH]; norm_num [expH_zero]

/-- `(a₁ + a₂) D T ≡ D T c` from `D b₁ ≡ a₁ D`, `D b₂ ≡ a₂ D`, `(b₁ + b₂) T ≡ T c`. -/
theorem comb {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] {k : ℕ} {D T a₁ a₂ b₁ b₂ c : A}
    (h₁ : D * b₁ - a₁ * D ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A))
    (h₂ : D * b₂ - a₂ * D ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A))
    (hT : (b₁ + b₂) * T - T * c ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A)) :
    (a₁ + a₂) * (D * T) - D * T * c ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have e : (a₁ + a₂) * (D * T) - D * T * c =
      -((D * b₁ - a₁ * D) * T) - (D * b₂ - a₂ * D) * T + D * ((b₁ + b₂) * T - T * c) := by
    noncomm_ring
  rw [e]
  exact add_mem (sub_mem (neg_mem (mul_mem_right T h₁)) (mul_mem_right T h₂))
    (mul_mem_left D hT)

/-- `Δ^op(x) R = R Δ(x)` in `𝕌 ⊗̂ 𝕌` from `Δ^op(x) R_N ≡ R_N Δ(x)` mod `h^{N+1}`. -/
theorem comul_op_of_trunc (F : UU) {a c : UU ⊗[ℚ⟦X⟧] UU}
    (h : ∀ N, a * rTrunc F N - rTrunc F N * c ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU))) :
    completedMul _ (ιc _ a) (rMatOf F) = completedMul _ (rMatOf F) (ιc _ c) := by
  refine eval_ext fun n => ?_
  rw [eval_completedMul n rfl (eval_rMatOf _ n), eval_completedMul n (eval_rMatOf _ n) rfl]
  exact eval_of_eq_of_sub_mem n (mem_of_le (Nat.le_succ n) (h n))

end RMat

open RMat in
/-- `Δ^op(E) R = R Δ(E)`, given `(K⁻¹ ⊗ E + E ⊗ 1) Θ ≡ Θ (E ⊗ 1 + K ⊗ E)` mod `h^{N+1}`. -/
theorem comul_op_E_of_theta (P : DJComul)
    (hT : ∀ N, (Kinv ⊗ₜ[ℚ⟦X⟧] E + E ⊗ₜ[ℚ⟦X⟧] (1 : UU)) * thetaTrunc P.Fq N -
      thetaTrunc P.Fq N * (E ⊗ₜ[ℚ⟦X⟧] (1 : UU) + K ⊗ₜ[ℚ⟦X⟧] E) ∈
        (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU))) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul E)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul E) := by
  rw [P.comul_E, CMul.map_of]
  refine comul_op_of_trunc _ fun N => ?_
  have h₁ := cartan_tmul_right (x := Kinv) H_mul_E_smul (H_mul_expH _) N
  have h₂ := cartan_tmul_left (x := 1) H_mul_E_smul (by rw [one_mul, mul_one]) N
  norm_num only [one_mul] at h₁ h₂
  rw [Kinv_mul_K] at h₁
  simp only [LinearEquiv.coe_coe, map_add, TensorProduct.comm_tmul]
  rw [rTrunc_eq_mul]
  exact comb h₁ h₂ (hT N)

open RMat in
/-- `Δ^op(F) R = R Δ(F)`, given `(1 ⊗ F + F ⊗ K) Θ ≡ Θ (F ⊗ K⁻¹ + 1 ⊗ F)` mod `h^{N+1}`. -/
theorem comul_op_Fq_of_theta (P : DJComul)
    (hT : ∀ N, ((1 : UU) ⊗ₜ[ℚ⟦X⟧] P.Fq + P.Fq ⊗ₜ[ℚ⟦X⟧] K) * thetaTrunc P.Fq N -
      thetaTrunc P.Fq N * (P.Fq ⊗ₜ[ℚ⟦X⟧] Kinv + (1 : UU) ⊗ₜ[ℚ⟦X⟧] P.Fq) ∈
        (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU))) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul P.Fq)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul P.Fq) := by
  rw [P.comul_Fq, CMul.map_of]
  refine comul_op_of_trunc _ fun N => ?_
  have hF := H_mul_F_smul P.H_mul_Fq
  have h₁ := cartan_tmul_right (x := 1) hF (by rw [one_mul, mul_one]) N
  have h₂ := cartan_tmul_left (x := K) hF (H_mul_expH _) N
  norm_num only [one_mul] at h₁ h₂
  have e : expH (-(1 / 8)) = Kinv := by rw [Kinv]; congr 1; norm_num
  rw [e, K_mul_Kinv] at h₂
  rw [e] at h₁
  simp only [LinearEquiv.coe_coe, map_add, TensorProduct.comm_tmul]
  rw [rTrunc_eq_mul]
  exact comb h₁ h₂ (hT N)

end UhSl2

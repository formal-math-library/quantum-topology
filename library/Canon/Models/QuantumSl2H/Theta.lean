import Canon.Models.QuantumSl2H.Reduce

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UhSl2.CMul

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}

namespace RMat

theorem thetaTrunc_eq (F : UU) (N : ℕ) : thetaTrunc F N =
    ∑ m ∈ Finset.range (N + 1), thetaCoeff m • ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m)) := by
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [thetaCoeff_eq, Algebra.TensorProduct.tmul_pow]

/-- `Σ_{m ≤ N} (gₘ - gₘ₊₁) = g₀ - g_{N+1} ∈ h^{N+1}` when `g₀ = 0` and `θ_{N+1} ∣ g_{N+1}`. -/
theorem telescope {a c : UU ⊗[ℚ⟦X⟧] UU} (F : UU) (g : ℕ → UU ⊗[ℚ⟦X⟧] UU)
    (hstep : ∀ m, a * (thetaCoeff m • ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m))) -
      (thetaCoeff m • ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m))) * c = g m - g (m + 1))
    (h0 : g 0 = 0) (hg : ∀ m, ∃ y, g m = thetaCoeff m • y) (N : ℕ) :
    a * thetaTrunc F N - thetaTrunc F N * c ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  rw [thetaTrunc_eq, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [hstep]
  rw [Finset.sum_range_sub', h0, zero_sub]
  obtain ⟨y, hy⟩ := hg (N + 1)
  rw [hy]
  exact neg_mem (pow_smul_mem (X_pow_dvd_thetaCoeff _) _)

end RMat

open RMat in
/-- `(K⁻¹ ⊗ E + E ⊗ 1) Θ ≡ Θ (E ⊗ 1 + K ⊗ E)` mod `h^{N+1}`, from the identity in `𝕌`. -/
theorem theta_E_of {F : UU} (hQ : ∀ k, thetaCoeff (k + 1) • (E * F ^ (k + 1) - F ^ (k + 1) * E) =
    thetaCoeff k • (F ^ k * K - Kinv * F ^ k)) (N : ℕ) :
    (Kinv ⊗ₜ[ℚ⟦X⟧] E + E ⊗ₜ[ℚ⟦X⟧] (1 : UU)) * thetaTrunc F N -
      thetaTrunc F N * (E ⊗ₜ[ℚ⟦X⟧] (1 : UU) + K ⊗ₜ[ℚ⟦X⟧] E) ∈
        (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  refine telescope F (fun m => thetaCoeff m • ((E * F ^ m - F ^ m * E) ⊗ₜ (E ^ m)))
    (fun m => ?_) (by simp) (fun m => ⟨_, rfl⟩) N
  have key : thetaCoeff (m + 1) • ((E * F ^ (m + 1) - F ^ (m + 1) * E) ⊗ₜ[ℚ⟦X⟧] (E ^ (m + 1))) =
      (thetaCoeff m • (F ^ m * K - Kinv * F ^ m)) ⊗ₜ[ℚ⟦X⟧] (E ^ (m + 1)) := by
    rw [smul_tmul', hQ m]
  have inner : (Kinv ⊗ₜ[ℚ⟦X⟧] E + E ⊗ₜ[ℚ⟦X⟧] (1 : UU)) * ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m)) -
      ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m)) * (E ⊗ₜ[ℚ⟦X⟧] (1 : UU) + K ⊗ₜ[ℚ⟦X⟧] E) =
      (E * F ^ m - F ^ m * E) ⊗ₜ[ℚ⟦X⟧] (E ^ m) -
        (F ^ m * K - Kinv * F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ (m + 1)) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← pow_succ', ← pow_succ, sub_tmul]
    abel
  rw [key, mul_smul_comm, smul_mul_assoc]
  have h := congrArg (fun t => thetaCoeff m • t) inner
  simp only [smul_sub, smul_tmul', sub_tmul] at h ⊢
  exact h

open RMat in
/-- `(1 ⊗ F + F ⊗ K) Θ ≡ Θ (F ⊗ K⁻¹ + 1 ⊗ F)` mod `h^{N+1}`, from the identity in `𝕌`. -/
theorem theta_F_of {F : UU} (hQ : ∀ k, thetaCoeff (k + 1) • (E ^ (k + 1) * F - F * E ^ (k + 1)) =
    thetaCoeff k • (K * E ^ k - E ^ k * Kinv)) (N : ℕ) :
    ((1 : UU) ⊗ₜ[ℚ⟦X⟧] F + F ⊗ₜ[ℚ⟦X⟧] K) * thetaTrunc F N -
      thetaTrunc F N * (F ⊗ₜ[ℚ⟦X⟧] Kinv + (1 : UU) ⊗ₜ[ℚ⟦X⟧] F) ∈
        (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) := by
  refine telescope F (fun m => thetaCoeff m • ((F ^ m) ⊗ₜ (F * E ^ m - E ^ m * F)))
    (fun m => ?_) (by simp) (fun m => ⟨_, rfl⟩) N
  have key : thetaCoeff (m + 1) • ((F ^ (m + 1)) ⊗ₜ[ℚ⟦X⟧] (F * E ^ (m + 1) - E ^ (m + 1) * F)) =
      -((F ^ (m + 1)) ⊗ₜ[ℚ⟦X⟧] (thetaCoeff m • (K * E ^ m - E ^ m * Kinv))) := by
    rw [← tmul_smul, ← neg_sub (E ^ (m + 1) * F), smul_neg, hQ m, tmul_neg]
  have inner : ((1 : UU) ⊗ₜ[ℚ⟦X⟧] F + F ⊗ₜ[ℚ⟦X⟧] K) * ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m)) -
      ((F ^ m) ⊗ₜ[ℚ⟦X⟧] (E ^ m)) * (F ⊗ₜ[ℚ⟦X⟧] Kinv + (1 : UU) ⊗ₜ[ℚ⟦X⟧] F) =
      (F ^ m) ⊗ₜ[ℚ⟦X⟧] (F * E ^ m - E ^ m * F) +
        (F ^ (m + 1)) ⊗ₜ[ℚ⟦X⟧] (K * E ^ m - E ^ m * Kinv) := by
    simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← pow_succ', ← pow_succ, tmul_sub]
    abel
  rw [key, sub_neg_eq_add, mul_smul_comm, smul_mul_assoc]
  have h := congrArg (fun t => thetaCoeff m • t) inner
  simp only [smul_sub, smul_add, tmul_smul, tmul_sub] at h ⊢
  exact h

/-- `Δ^op(E) R = R Δ(E)`, given `θₖ₊₁ [E, Fᵏ⁺¹] = θₖ (Fᵏ K - K⁻¹ Fᵏ)` in `𝕌`. -/
theorem comul_op_E_of (P : DJComul) (hQ : ∀ k, thetaCoeff (k + 1) •
    (E * P.Fq ^ (k + 1) - P.Fq ^ (k + 1) * E) = thetaCoeff k • (P.Fq ^ k * K - Kinv * P.Fq ^ k)) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul E)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul E) :=
  comul_op_E_of_theta P (theta_E_of hQ)

/-- `Δ^op(F) R = R Δ(F)`, given `θₖ₊₁ [Eᵏ⁺¹, F] = θₖ (K Eᵏ - Eᵏ K⁻¹)` in `𝕌`. -/
theorem comul_op_Fq_of (P : DJComul) (hQ : ∀ k, thetaCoeff (k + 1) •
    (E ^ (k + 1) * P.Fq - P.Fq * E ^ (k + 1)) = thetaCoeff k • (K * E ^ k - E ^ k * Kinv)) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul P.Fq)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul P.Fq) :=
  comul_op_Fq_of_theta P (theta_F_of hQ)

end UhSl2

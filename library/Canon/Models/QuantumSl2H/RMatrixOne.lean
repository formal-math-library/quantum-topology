import Canon.Models.QuantumSl2H.Series
import Canon.Models.QuantumSl2H.RTrunc
import Canon.Models.QuantumSl2H.Rel

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UhSl2.CMul

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥
local notation "hX" => (PowerSeries.X : ℚ⟦X⟧)

/-- The deformed lowering element and the coproduct, with the Drinfeld–Jimbo relations. -/
structure DJComul where
  /-- The lowering element; `Fq = f Φ(H, 4c + 1)` in `djComul` (`Fields`). -/
  Fq : UU
  Fq_sub_mem : Fq - Fc ∈ (𝔥 • ⊤ : Submodule ℚ⟦X⟧ UU)
  H_mul_Fq : H * Fq - Fq * H = -(2 * Fq)
  E_mul_Fq : E * Fq - Fq * E = cartanQuotient
  /-- The Drinfeld–Jimbo coproduct. -/
  comul : UU →ₗ[ℚ⟦X⟧] UU ⊗̂[ℚ] UU
  comul_H : comul H = ιc _ (prim H)
  comul_E : comul E = ιc _ (E ⊗ₜ 1 + K ⊗ₜ E)
  comul_Fq : comul Fq = ιc _ (Fq ⊗ₜ Kinv + 1 ⊗ₜ Fq)
  comul_one : comul 1 = ιc _ (1 ⊗ₜ 1)
  comul_mul : ∀ x y : UU, comul (x * y) =
    map (LinearMap.mul' ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU)) (tensor _ _ (comul x ⊗ₜ comul y))

/-- `R = exp(h H ⊗ H/16) Σₘ θₘ Fᵐ ⊗ Eᵐ ∈ 𝕌 ⊗̂ 𝕌` for a lowering element `F`;
`rMat` is `rMatOf Fq`. -/
def rMatOf (F : UU) : UU ⊗̂[ℚ] UU := AdicCompletion.mk 𝔥 _ ⟨rTrunc F, rTrunc_isAdicCauchy F⟩

/-- `θₘ / hᵐ = v^{m(m-1)/2} (h⁻¹(v - v⁻¹))ᵐ / [m]!`. -/
def thetaRed (m : ℕ) : ℚ⟦X⟧ := expQ ((m.choose 2 : ℚ) / 8) * divX vDiff ^ m * (qFact m)⁻¹

/-- `1 / (16ʲ j!)`, the coefficient of `hʲ (H ⊗ H)ʲ` in `exp(h H ⊗ H/16)`. -/
def cartanRed (j : ℕ) : ℚ⟦X⟧ := C ((1 / 16 : ℚ) ^ j / j.factorial)

/-- `R⁻¹ = Θ⁻¹ exp(-h H ⊗ H/16)`, with `Θ⁻¹ = Σₘ hᵐ θ'ₘ (F ⊗ E)ᵐ` for
`Σ θ'ₘ zᵐ = (Σ θₘ h⁻ᵐ zᵐ)⁻¹`. -/
def rMatInv (F : UU) : UU ⊗̂[ℚ] UU :=
  completedMul _ (serC (invCoeff thetaRed) (F ⊗ₜ[ℚ⟦X⟧] E))
    (serC (invCoeff cartanRed) (H ⊗ₜ[ℚ⟦X⟧] H))

namespace RMat

theorem expQ_zero : expQ 0 = 1 := by
  ext n
  rcases n with _ | n <;> simp [expQ, coeff_one]

theorem X_mul_divX_vDiff : hX * divX vDiff = vDiff := by
  ext n
  rcases n with _ | n
  · simp [vDiff, expQ]
  · rw [coeff_succ_X_mul, divX, coeff_mk]

theorem thetaCoeff_eq (m : ℕ) : thetaCoeff m = hX ^ m * thetaRed m := by
  rw [thetaCoeff, thetaRed]
  conv_lhs => rw [← X_mul_divX_vDiff]
  rw [mul_pow]
  ring

theorem thetaRed_zero : thetaRed 0 = 1 := by
  simp [thetaRed, qFact, expQ_zero]

theorem cartanRed_zero : cartanRed 0 = 1 := by
  simp [cartanRed]

theorem rTrunc_eq_mul (F : UU) (N : ℕ) :
    rTrunc F N = ser cartanRed (H ⊗ₜ[ℚ⟦X⟧] H) N * ser thetaRed (F ⊗ₜ[ℚ⟦X⟧] E) N := by
  rw [rTrunc, ser, ser, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
  rw [smul_mul_smul_comm, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, thetaCoeff_eq, cartanRed]

theorem eval_rMatOf (F : UU) (n : ℕ) :
    AdicCompletion.eval 𝔥 _ n (rMatOf F) = AdicCompletion.eval 𝔥 _ n (ιc _ (rTrunc F n)) :=
  eval_mk n _

theorem eval_ext {P : Type*} [AddCommGroup P] [Module ℚ⟦X⟧ P] {x y : AdicCompletion 𝔥 P}
    (h : ∀ n, AdicCompletion.eval 𝔥 P n x = AdicCompletion.eval 𝔥 P n y) : x = y :=
  AdicCompletion.ext fun n => by simpa only [AdicCompletion.eval_apply] using h n

/-- `a b c d - 1 ∈ hᵏ` when `b c - 1` and `a d - 1` are. -/
theorem mul4_sub_one_mem {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] {k : ℕ} (a b c d : A)
    (hbc : b * c - 1 ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A))
    (had : a * d - 1 ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A)) :
    a * b * (c * d) - 1 ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have e : a * b * (c * d) - 1 = a * ((b * c - 1) * d) + (a * d - 1) := by noncomm_ring
  rw [e]
  exact add_mem (mul_mem_left a (mul_mem_right d hbc)) had

end RMat

open RMat in
/-- `R R⁻¹ = 1`. -/
theorem rMatOf_mul_rMatInv (F : UU) : completedMul _ (rMatOf F) (rMatInv F) = ιc _ 1 := by
  refine eval_ext fun n => ?_
  rw [rMatInv, eval_completedMul n (eval_rMatOf F n)
    (eval_completedMul n (eval_serC _ _ n) (eval_serC _ _ n))]
  refine eval_of_eq_of_sub_mem n (mem_of_le (Nat.le_succ n) ?_)
  change rTrunc F n * _ - 1 ∈ _
  rw [rTrunc_eq_mul]
  exact mul4_sub_one_mem _ _ _ _ (ser_mul_invCoeff thetaRed_zero _ n)
    (ser_mul_invCoeff cartanRed_zero _ n)

open RMat in
/-- `R⁻¹ R = 1`. -/
theorem rMatInv_mul_rMatOf (F : UU) : completedMul _ (rMatInv F) (rMatOf F) = ιc _ 1 := by
  refine eval_ext fun n => ?_
  rw [rMatInv, eval_completedMul n
    (eval_completedMul n (eval_serC _ _ n) (eval_serC _ _ n)) (eval_rMatOf F n)]
  refine eval_of_eq_of_sub_mem n (mem_of_le (Nat.le_succ n) ?_)
  change _ * rTrunc F n - 1 ∈ _
  rw [rTrunc_eq_mul]
  exact mul4_sub_one_mem _ _ _ _ (ser_invCoeff_mul cartanRed_zero _ n)
    (ser_invCoeff_mul thetaRed_zero _ n)

/-- `R` is invertible in `𝕌 ⊗̂ 𝕌` (the `isUnit` field of `IsUniversalRMatrix`), for any `F`. -/
theorem rMatOf_isUnit (F : UU) : ∃ R' : UU ⊗̂[ℚ] UU,
    completedMul _ (rMatOf F) R' = ιc _ 1 ∧ completedMul _ R' (rMatOf F) = ιc _ 1 :=
  ⟨rMatInv F, rMatOf_mul_rMatInv F, rMatInv_mul_rMatOf F⟩

namespace RMat

/-- `H a = a H + c a` propagates to `H (Hʲ aᵐ) = (Hʲ aᵐ) H + m c (Hʲ aᵐ)`. -/
theorem H_mul_pow_mul {a : UU} {c : ℤ} (ha : H * a = a * H + c • a) (j m : ℕ) :
    H * (H ^ j * a ^ m) = H ^ j * a ^ m * H + ((m : ℤ) * c) • (H ^ j * a ^ m) := by
  have hm : H * a ^ m = a ^ m * H + ((m : ℤ) * c) • a ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, ih, add_mul, mul_assoc, ha, mul_add, ← mul_assoc,
        smul_mul_assoc, mul_smul_comm, ← pow_succ, add_assoc, ← add_smul]
      push_cast
      ring_nf
  rw [← mul_assoc, ← pow_succ', pow_succ, mul_assoc, hm, mul_add, mul_smul_comm, mul_assoc]

theorem H_mul_E' : H * E = E * H + (2 : ℤ) • E := by
  rw [← sub_eq_iff_eq_add', H_mul_E, two_smul, two_mul]

/-- `H ⊗ 1 + 1 ⊗ H` commutes with `Hʲ Fᵐ ⊗ Hʲ Eᵐ` when `[H, F] = -2F`. -/
theorem prim_H_mul_tmul {F : UU} (hF : H * F - F * H = -(2 * F)) (j m : ℕ) :
    prim H * ((H ^ j * F ^ m) ⊗ₜ[ℚ⟦X⟧] (H ^ j * E ^ m)) =
      ((H ^ j * F ^ m) ⊗ₜ[ℚ⟦X⟧] (H ^ j * E ^ m)) * prim H := by
  have hF' : H * F = F * H + (-2 : ℤ) • F := by
    rw [← sub_eq_iff_eq_add', hF, neg_smul, two_smul, two_mul]
  simp only [prim, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    H_mul_pow_mul hF', H_mul_pow_mul H_mul_E', add_tmul, tmul_add, ← smul_tmul', tmul_smul]
  have e : ((m : ℤ) * 2) = -((m : ℤ) * -2) := by ring
  rw [e, neg_smul]
  abel

theorem prim_H_mul_rTrunc {F : UU} (hF : H * F - F * H = -(2 * F)) (N : ℕ) :
    prim H * rTrunc F N = rTrunc F N * prim H := by
  simp only [rTrunc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    prim_H_mul_tmul hF]

end RMat

open RMat in
/-- `Δ^op(H) R = R Δ(H)`. -/
theorem comul_op_H (P : DJComul) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul H)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul H) := by
  have hc : (TensorProduct.comm ℚ⟦X⟧ UU UU).toLinearMap (prim H) = prim H := by
    simp [prim, add_comm]
  rw [P.comul_H, CMul.map_of, hc]
  refine eval_ext fun n => ?_
  rw [eval_completedMul n rfl (eval_rMatOf _ n), eval_completedMul n (eval_rMatOf _ n) rfl,
    prim_H_mul_rTrunc P.H_mul_Fq]

end UhSl2

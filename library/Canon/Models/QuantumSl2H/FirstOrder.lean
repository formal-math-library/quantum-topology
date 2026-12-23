import Canon.Models.QuantumSl2H.Completed
import Canon.Models.QuantumSl2H.Deform
import Canon.Models.QuantumSl2H.RTrunc
import Canon.Models.QuantumSl2H.RMatEval


noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UniversalEnvelopingAlgebra

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥


variable (comul : UU →ₗ[ℚ⟦X⟧] UU ⊗̂[ℚ] UU)
  (comul_H : comul H = ιc _ (prim H))
  (comul_E : comul E = ιc _ (E ⊗ₜ 1 + K ⊗ₜ E))
  (comul_Fq : comul Fq = ιc _ (Fq ⊗ₜ Kinv + 1 ⊗ₜ Fq))


def rr : UU ⊗̂[ℚ] UU :=
  completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap rMat) rMat

namespace FirstOrder

def c0 (x : UU ⊗̂[ℚ] UU) : U ⊗[ℚ] U := coeff 0 (tensorEquiv x)

theorem coeff_zero_smul (c : ℚ⟦X⟧) (w : UU2) :
    coeff 0 (c • w) = constantCoeff c • coeff 0 w := by
  rw [Algebra.smul_def, coeff_zero_eq_constantCoeff_apply, map_mul,
    ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (PowerSeries.map (algebraMap ℚ (U ⊗[ℚ] U)) c) * _ = _
  rw [coeff_map, coeff_zero_eq_constantCoeff_apply, ← Algebra.smul_def]

theorem c0_add (x y : UU ⊗̂[ℚ] UU) : c0 (x + y) = c0 x + c0 y := by
  simp [c0]

theorem c0_sub (x y : UU ⊗̂[ℚ] UU) : c0 (x - y) = c0 x - c0 y := by
  simp [c0]

theorem c0_smul (c : ℚ⟦X⟧) (x : UU ⊗̂[ℚ] UU) : c0 (c • x) = constantCoeff c • c0 x := by
  rw [c0, map_smul, coeff_zero_smul, c0]

theorem c0_of (a b : UU) : c0 (ιc _ (a ⊗ₜ b)) = coeff 0 a ⊗ₜ coeff 0 b := by
  rw [c0, coeff_tensorEquiv_of]
  simp

theorem eval_one_eq_iff {x y : UU ⊗̂[ℚ] UU} :
    AdicCompletion.eval 𝔥 _ 1 x = AdicCompletion.eval 𝔥 _ 1 y ↔ c0 x = c0 y := by
  rw [eval_eq_iff_coeff]
  exact ⟨fun h => h 0 one_pos, fun h k hk => by rw [Nat.lt_one_iff.mp hk]; exact h⟩

theorem coeff_zero_expH (s : ℚ) : coeff 0 (expH s) = 1 := by
  simp [expH]

theorem C_ι_smul (q : ℚ) (x : L) : C (ι ℚ (q • x)) = (C q : ℚ⟦X⟧) • (C (ι ℚ x) : UU) := by
  rw [show ι ℚ (q • x) = q • ι ℚ x by simp, Algebra.smul_def]
  change _ = PowerSeries.map (algebraMap ℚ U) (C q) * _
  rw [map_C, ← map_mul, ← Algebra.smul_def]

theorem gen_decomp (x : L) : (C (ι ℚ x) : UU) =
    (C (x.1 0 0) : ℚ⟦X⟧) • H + (C (x.1 0 1) : ℚ⟦X⟧) • E + (C (x.1 1 0) : ℚ⟦X⟧) • Fc := by
  conv_lhs => rw [Deform.sl2_decomp x]
  simp only [map_add, C_ι_smul]
  rfl

def primL : UU →ₗ[ℚ⟦X⟧] UU ⊗̂[ℚ] UU :=
  ιc _ ∘ₗ ((TensorProduct.mk ℚ⟦X⟧ UU UU).flip 1 + TensorProduct.mk ℚ⟦X⟧ UU UU 1)

theorem primL_apply (y : UU) : primL y = ιc _ (y ⊗ₜ 1 + 1 ⊗ₜ y) := rfl

include comul_H in
theorem c0_H : c0 (comul H - primL H) = 0 := by
  rw [comul_H, primL_apply, prim, sub_self]
  simp [c0]

include comul_E in
theorem c0_E : c0 (comul E - primL E) = 0 := by
  rw [comul_E, primL_apply, c0_sub, map_add, map_add, c0_add, c0_add]
  simp only [c0_of, coeff_zero_expH, coeff_one, if_true]
  abel

include comul_Fq in
theorem c0_Fq : c0 (comul Fq - primL Fq) = 0 := by
  rw [comul_Fq, primL_apply, c0_sub, map_add, map_add, c0_add, c0_add]
  simp only [c0_of, coeff_zero_expH, coeff_one, if_true]
  abel

include comul_Fq in
theorem c0_Fc : c0 (comul Fc - primL Fc) = 0 := by
  obtain ⟨w, hw⟩ := (Deform.mem_pow_smul_top (N := 1)).mp (by simpa using Fq_sub_mem)
  have hF : Fc = Fq - (X : ℚ⟦X⟧) ^ 1 • w := by rw [hw, sub_sub_cancel]
  rw [hF, map_sub, map_sub, sub_sub_sub_comm, c0_sub, c0_Fq comul comul_Fq, map_smul,
    map_smul, ← smul_sub, c0_smul]
  simp


local notation "N2" => (𝔥 ^ 2 • ⊤ : Submodule ℚ⟦X⟧ (UU ⊗[ℚ⟦X⟧] UU))

theorem expQ_zero : expQ 0 = 1 := by
  ext n
  rcases n with _ | n <;> simp [expQ, coeff_one]

theorem thetaCoeff_zero : thetaCoeff 0 = 1 := by
  simp [thetaCoeff, qFact, expQ_zero]

theorem constantCoeff_divX_vDiff : constantCoeff (divX vDiff) = 1 / 4 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [divX, vDiff, expQ]
  norm_num

theorem qInt_one : qInt 1 = 1 := by
  have h : divX (expQ ((1 : ℤ) / 8) - expQ (-(1 : ℤ) / 8)) = divX vDiff := by
    simp [vDiff, neg_div]
  rw [qInt, h, PowerSeries.mul_inv_cancel]
  rw [constantCoeff_divX_vDiff]
  norm_num

theorem thetaCoeff_one : thetaCoeff 1 = vDiff := by
  simp [thetaCoeff, qFact, qInt_one, expQ_zero]

theorem X_sq_dvd_vDiff_sub : (X : ℚ⟦X⟧) ^ 2 ∣ vDiff - X * C (1 / 4 : ℚ) := by
  rw [X_pow_dvd_iff]
  intro d hd
  interval_cases d
  · simp [vDiff, expQ]
  · simp [vDiff, expQ]
    norm_num

def r1Lin : UU ⊗[ℚ⟦X⟧] UU :=
  (C (1 / 16 : ℚ) : ℚ⟦X⟧) • (H ⊗ₜ H) + (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (Fc ⊗ₜ E)

def r1 : UU ⊗[ℚ⟦X⟧] UU := 1 + (X : ℚ⟦X⟧) • r1Lin

theorem rTerm_00 (F : UU) : rTerm F (0, 0) = 1 := by
  simp [rTerm, thetaCoeff_zero, Algebra.TensorProduct.one_def]

theorem rTerm_10 (F : UU) : rTerm F (1, 0) = (X * C (1 / 16 : ℚ)) • (H ⊗ₜ H) := by
  simp [rTerm, thetaCoeff_zero]

theorem rTerm_01 (F : UU) : rTerm F (0, 1) = vDiff • (F ⊗ₜ E) := by
  simp [rTerm, thetaCoeff_one]

theorem rTrunc_two_sub_mem : rTrunc Fq 2 - r1 ∈ N2 := by
  have hS : ({(0, 0), (1, 0), (0, 1)} : Finset (ℕ × ℕ)) ⊆
      Finset.range (2 + 1) ×ˢ Finset.range (2 + 1) := by decide
  rw [rTrunc_eq, ← Finset.sum_sdiff hS, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, rTerm_00, rTerm_10, rTerm_01,
    add_sub_assoc]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun p hp => rTerm_mem Fq p ?_) ?_
  · obtain ⟨a, b⟩ := p
    simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq] at hp
    omega
  obtain ⟨w, hw⟩ := (Deform.mem_pow_smul_top (N := 1)).mp (by simpa using Fq_sub_mem)
  obtain ⟨v, hv⟩ := X_sq_dvd_vDiff_sub
  have hvd : vDiff = X * C (1 / 4 : ℚ) + X ^ 2 * v := by rw [← hv]; ring
  have key : 1 + ((X * C (1 / 16 : ℚ)) • (H ⊗ₜ H) + vDiff • (Fq ⊗ₜ E)) - r1 =
      (X ^ 2 * v) • (Fq ⊗ₜ[ℚ⟦X⟧] E) + (X * C (1 / 4 : ℚ)) • ((Fq - Fc) ⊗ₜ[ℚ⟦X⟧] E) := by
    rw [sub_tmul, r1, r1Lin, hvd, add_smul]
    simp only [smul_add, smul_sub, mul_smul]
    abel
  rw [key, ← hw, ← smul_tmul', smul_smul]
  exact Submodule.add_mem _ (smul_mem_pow_smul_top (dvd_mul_right _ _) _)
    (smul_mem_pow_smul_top ⟨C (1 / 4 : ℚ), by ring⟩ _)

theorem eval_two_rMat :
    AdicCompletion.eval 𝔥 _ 2 rMat = AdicCompletion.eval 𝔥 _ 2 (ιc _ r1) := by
  rw [AdicCompletion.eval_of]
  change Submodule.mkQ _ (rTrunc Fq 2) = _
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact rTrunc_two_sub_mem

theorem eval_rr_congr {n : ℕ} {x y : UU ⊗̂[ℚ] UU}
    (h : AdicCompletion.eval 𝔥 _ n x = AdicCompletion.eval 𝔥 _ n y) :
    AdicCompletion.eval 𝔥 _ n
        (completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap x) x) =
      AdicCompletion.eval 𝔥 _ n
        (completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap y) y) := by
  rw [eval_eq_iff_coeff] at h ⊢
  intro k hk
  rw [tensorEquiv_completedMul, tensorEquiv_completedMul, tensorEquiv_map_comm,
    tensorEquiv_map_comm, coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  rw [coeff_map, coeff_map, h p.1 (by omega), h p.2 (by omega)]

theorem map_comm_of (m : UU ⊗[ℚ⟦X⟧] UU) :
    map (TensorProduct.comm _ UU UU).toLinearMap (ιc _ m) =
      ιc _ (TensorProduct.comm _ UU UU m) :=
  rfl

theorem casimir_sum :
    ∑ i, C (ι ℚ (casimirLeft i)) ⊗ₜ[ℚ⟦X⟧] (C (ι ℚ (casimirRight i)) : UU) =
      (C (1 / 8 : ℚ) : ℚ⟦X⟧) • (H ⊗ₜ H) + (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (E ⊗ₜ Fc) +
        (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (Fc ⊗ₜ E) := by
  rw [Fin.sum_univ_three]
  change C (ι ℚ hL) ⊗ₜ[ℚ⟦X⟧] C (ι ℚ ((1 / 8 : ℚ) • hL)) +
    C (ι ℚ eL) ⊗ₜ[ℚ⟦X⟧] C (ι ℚ ((1 / 4 : ℚ) • fL)) +
      C (ι ℚ fL) ⊗ₜ[ℚ⟦X⟧] C (ι ℚ ((1 / 4 : ℚ) • eL)) = _
  rw [C_ι_smul, C_ι_smul, C_ι_smul, tmul_smul, tmul_smul, tmul_smul]
  rfl

theorem rr1_sub_mem : TensorProduct.comm _ UU UU r1 * r1 - ((1 : UU) ⊗ₜ[ℚ⟦X⟧] (1 : UU) +
    (X : ℚ⟦X⟧) • ∑ i, C (ι ℚ (casimirLeft i)) ⊗ₜ[ℚ⟦X⟧] C (ι ℚ (casimirRight i))) ∈ N2 := by
  set a : UU ⊗[ℚ⟦X⟧] UU := (C (1 / 16 : ℚ) : ℚ⟦X⟧) • (H ⊗ₜ H) +
    (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (E ⊗ₜ Fc)
  have hc : TensorProduct.comm _ UU UU r1 = 1 + (X : ℚ⟦X⟧) • a := by
    simp [a, r1, r1Lin, Algebra.TensorProduct.one_def]
  have h8 : (C (1 / 8 : ℚ) : ℚ⟦X⟧) = C (1 / 16 : ℚ) + C (1 / 16 : ℚ) := by
    rw [← map_add]; norm_num
  have key : (1 + (X : ℚ⟦X⟧) • a) * r1 = 1 + (X : ℚ⟦X⟧) • a + (X : ℚ⟦X⟧) • r1Lin +
      (X ^ 2 : ℚ⟦X⟧) • (a * r1Lin) := by
    rw [r1, add_mul, mul_add, mul_add, one_mul, mul_one, one_mul, smul_mul_smul_comm, sq]
    abel
  rw [hc, key, casimir_sum, h8, ← Algebra.TensorProduct.one_def]
  have e : 1 + (X : ℚ⟦X⟧) • a + (X : ℚ⟦X⟧) • r1Lin + (X ^ 2 : ℚ⟦X⟧) • (a * r1Lin) -
      (1 + (X : ℚ⟦X⟧) • ((C (1 / 16 : ℚ) + C (1 / 16 : ℚ)) • (H ⊗ₜ H) +
        (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (E ⊗ₜ Fc) + (C (1 / 4 : ℚ) : ℚ⟦X⟧) • (Fc ⊗ₜ E))) =
      (X ^ 2 : ℚ⟦X⟧) • (a * r1Lin) := by
    generalize a * r1Lin = z
    simp only [a, r1Lin, smul_add, add_smul]
    abel
  rw [e]
  exact smul_mem_pow_smul_top dvd_rfl _

end FirstOrder

open FirstOrder

include comul_H comul_E comul_Fq in
theorem comul_classical_of (x : L) : AdicCompletion.eval 𝔥 _ 1 (comul (C (ι ℚ x))) =
    AdicCompletion.eval 𝔥 _ 1 (AdicCompletion.of 𝔥 _
      (C (ι ℚ x) ⊗ₜ[ℚ⟦X⟧] (1 : UU) + (1 : UU) ⊗ₜ C (ι ℚ x))) := by
  rw [eval_one_eq_iff, ← primL_apply, ← sub_eq_zero, ← c0_sub, ← LinearMap.sub_apply,
    gen_decomp]
  simp only [map_add, map_smul, c0_add, c0_smul, LinearMap.sub_apply]
  rw [c0_H comul comul_H, c0_E comul comul_E, c0_Fc comul comul_Fq]
  simp

theorem rMatrix_classical_of : AdicCompletion.eval 𝔥 _ 2 rr =
    AdicCompletion.eval 𝔥 _ 2 (AdicCompletion.of 𝔥 _ ((1 : UU) ⊗ₜ[ℚ⟦X⟧] (1 : UU) +
      (X : ℚ⟦X⟧) • ∑ i, C (ι ℚ (casimirLeft i)) ⊗ₜ[ℚ⟦X⟧] C (ι ℚ (casimirRight i)))) := by
  rw [rr, eval_rr_congr eval_two_rMat, map_comm_of, Completed.completedMul_of,
    AdicCompletion.eval_of, AdicCompletion.eval_of, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq]
  exact rr1_sub_mem

end UhSl2

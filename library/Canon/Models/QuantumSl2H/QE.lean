import Canon.Models.QuantumSl2H.Theta


noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct UhSl2.CMul

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "hX" => (PowerSeries.X : ℚ⟦X⟧)

namespace RMat

theorem coeff_eq_zero_of_mem {k : ℕ} {p : UU} (hp : p ∈ (𝔥 ^ k • ⊤ : Submodule ℚ⟦X⟧ UU))
    {n : ℕ} (hn : n < k) : coeff n p = 0 := by
  refine Submodule.smul_induction_on hp (fun r hr m _ => ?_) (fun a b ha hb => ?_)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hr
    obtain ⟨d, rfl⟩ := hr
    change coeff n (PowerSeries.map _ (hX ^ k * d) * m) = 0
    rw [RingHom.map_mul, RingHom.map_pow, map_X, mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
  · rw [map_add, ha, hb, add_zero]

theorem eq_of_forall_mem {p q : UU}
    (h : ∀ N : ℕ, p - q ∈ (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ UU)) : p = q := by
  rw [← sub_eq_zero]
  ext n
  rw [map_zero]
  exact coeff_eq_zero_of_mem (h n) (Nat.lt_succ_self n)

theorem ser_one_sub (t : ℚ) (N : ℕ) :
    ser (expCoeff t) (1 : UU) N - algebraMap ℚ⟦X⟧ UU (expQ t) ∈
      (𝔥 ^ (N + 1) • ⊤ : Submodule ℚ⟦X⟧ UU) := by
  have e : ser (expCoeff t) (1 : UU) N - algebraMap ℚ⟦X⟧ UU (expQ t) =
      (∑ j ∈ Finset.range (N + 1), hX ^ j * expCoeff t j - expQ t) • (1 : UU) := by
    rw [ser, sub_smul, Finset.sum_smul, Algebra.algebraMap_eq_smul_one]
    simp only [one_pow]
  rw [e]
  refine pow_smul_mem ?_ _
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, map_sum, sub_eq_zero, Finset.sum_eq_single m]
  · rw [expCoeff, mul_comm, coeff_C_mul_X_pow, if_pos rfl, expQ, coeff_mk]
  · intro j _ hj
    rw [expCoeff, mul_comm, coeff_C_mul_X_pow, if_neg (Ne.symm hj)]
  · intro hm'
    exact absurd (Finset.mem_range.2 hm) hm'

theorem expH_mul_of {a : UU} {c : ℚ} (ha : H * a = a * ((C c : ℚ⟦X⟧) • (1 : UU) + H)) (s : ℚ) :
    expH s * a = a * expH s * algebraMap ℚ⟦X⟧ UU (expQ (c * s)) := by
  refine eq_of_forall_mem fun N => ?_
  have h1 := ser_mul_comm (c := expCoeff s) ha N
  have h2 := ser_exp_mul s (w := (C c : ℚ⟦X⟧) • (1 : UU)) (y := H)
    ((Commute.one_left _).smul_left _) N
  rw [ser_expCoeff_smul] at h2
  have h3 := ser_one_sub (c * s) N
  have h4 := expH_sub_ser s N
  set S := ser (expCoeff s) H N
  set T := ser (expCoeff (c * s)) (1 : UU) N
  set G := algebraMap ℚ⟦X⟧ UU (expQ (c * s))
  have hG : Commute G (expH s) := Algebra.commutes _ _
  have e : expH s * a - a * expH s * G =
      (expH s - S) * a + a * (-(T * S - ser (expCoeff s) ((C c : ℚ⟦X⟧) • (1 : UU) + H) N)) +
        a * ((T - G) * S) + a * (G * (S - expH s)) := by
    rw [mul_assoc a (expH s) G, ← hG.eq, mul_neg a, mul_sub a, ← h1]
    noncomm_ring
  rw [e]
  refine add_mem (add_mem (add_mem (mul_mem_right a h4) ?_) ?_) ?_
  · exact mul_mem_left a (neg_mem h2)
  · exact mul_mem_left a (mul_mem_right S h3)
  · rw [← neg_sub]
    exact mul_mem_left a (mul_mem_left G (neg_mem h4))

theorem expQ_eq (a : ℚ) : expQ a = rescale a (exp ℚ) := by
  ext n
  simp [expQ, coeff_rescale, coeff_exp, div_eq_mul_inv]

theorem expQ_mul_expQ (a b : ℚ) : expQ a * expQ b = expQ (a + b) := by
  rw [expQ_eq, expQ_eq, expQ_eq, exp_mul_exp_eq_exp_add]

theorem constantCoeff_divX_vDiff : constantCoeff (divX vDiff) = 1 / 4 := by
  simp [divX, vDiff, expQ, ← coeff_zero_eq_constantCoeff_apply]
  norm_num

theorem divX_vDiff_mul_inv : divX vDiff * (divX vDiff)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by rw [constantCoeff_divX_vDiff]; norm_num)

theorem X_smul_divX {p : UU} (hp : coeff 0 p = 0) : hX • divX p = p := by
  ext n
  change coeff n (PowerSeries.map _ hX * divX p) = _
  rw [map_X]
  rcases n with _ | n
  · rw [coeff_zero_X_mul, hp]
  · rw [coeff_succ_X_mul, divX, coeff_mk]

theorem vDiff_smul_comm {F : UU} (hEF : E * F - F * E = cartanQuotient) :
    vDiff • (E * F - F * E) = K - Kinv := by
  have hv : vDiff * (divX vDiff)⁻¹ = hX := by
    nth_rewrite 1 [← X_mul_divX_vDiff]
    rw [mul_assoc, divX_vDiff_mul_inv, mul_one]
  rw [hEF, cartanQuotient, smul_smul, hv, X_smul_divX]
  simp [expH]

abbrev G (t : ℚ) : UU := algebraMap ℚ⟦X⟧ UU (expQ t)

theorem H_mul_F_shift {F : UU} (hF : H * F - F * H = -(2 * F)) :
    H * F = F * ((C (-2 : ℚ) : ℚ⟦X⟧) • (1 : UU) + H) := by
  rw [H_mul_F_smul hF, mul_add, mul_smul_comm, mul_one, add_comm]

theorem K_mul_F {F : UU} (hF : H * F - F * H = -(2 * F)) : K * F = F * K * G (-1 / 4) := by
  rw [expH_mul_of (H_mul_F_shift hF)]; norm_num

theorem Kinv_mul_F {F : UU} (hF : H * F - F * H = -(2 * F)) :
    Kinv * F = F * Kinv * G (1 / 4) := by
  have e : (-2 : ℚ) * (-1 / 8) = 1 / 4 := by norm_num
  rw [expH_mul_of (H_mul_F_shift hF), e]

def alphaS (k : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range (k + 1), expQ (-(i : ℚ) / 4)

def betaS (k : ℕ) : ℚ⟦X⟧ := ∑ i ∈ Finset.range (k + 1), expQ ((i : ℚ) / 4)

theorem alphaS_succ (k : ℕ) : alphaS (k + 1) = expQ (-1 / 4) * alphaS k + 1 := by
  rw [alphaS, Finset.sum_range_succ', alphaS, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [expQ_mul_expQ]; congr 1; push_cast; ring
  · simp [expQ_zero]

theorem betaS_succ (k : ℕ) : betaS (k + 1) = expQ (1 / 4) * betaS k + 1 := by
  rw [betaS, Finset.sum_range_succ', betaS, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [expQ_mul_expQ]; congr 1; push_cast; ring
  · simp [expQ_zero]

theorem vDiff_smul_comm_pow {F : UU} (hF : H * F - F * H = -(2 * F))
    (hEF : E * F - F * E = cartanQuotient) (k : ℕ) :
    vDiff • (E * F ^ (k + 1) - F ^ (k + 1) * E) =
      F ^ k * (K * algebraMap ℚ⟦X⟧ UU (alphaS k) - Kinv * algebraMap ℚ⟦X⟧ UU (betaS k)) := by
  induction k with
  | zero =>
    simp [alphaS, betaS, expQ_zero, vDiff_smul_comm hEF]
  | succ k ih =>
    have split : E * F ^ (k + 1 + 1) - F ^ (k + 1 + 1) * E =
        (E * F ^ (k + 1) - F ^ (k + 1) * E) * F + F ^ (k + 1) * (E * F - F * E) := by
      rw [pow_succ F (k + 1)]; noncomm_ring
    rw [split, smul_add, ← smul_mul_assoc, ← mul_smul_comm, ih, vDiff_smul_comm hEF, alphaS_succ,
      betaS_succ, map_add, map_add, map_mul, map_mul, map_one, mul_assoc (F ^ k), sub_mul,
      mul_assoc K,
      mul_assoc Kinv, Algebra.commutes (alphaS k) F, Algebra.commutes (betaS k) F,
      ← mul_assoc K F, ← mul_assoc Kinv F, K_mul_F hF, Kinv_mul_F hF]
    noncomm_ring

theorem G_mul_G (a b : ℚ) : G a * G b = G (a + b) := by
  rw [← map_mul, expQ_mul_expQ]

theorem Kinv_mul_F_pow {F : UU} (hF : H * F - F * H = -(2 * F)) (k : ℕ) :
    Kinv * F ^ k = F ^ k * Kinv * G (k / 4) := by
  induction k with
  | zero => simp [G, expQ_zero]
  | succ k ih =>
    have c1 : G (k / 4) * F = F * G (k / 4) := Algebra.commutes _ _
    have e : (1 : ℚ) / 4 + k / 4 = ((k + 1 : ℕ) : ℚ) / 4 := by push_cast; ring
    calc Kinv * F ^ (k + 1) = F ^ k * Kinv * G (k / 4) * F := by rw [pow_succ, ← mul_assoc, ih]
      _ = F ^ k * (Kinv * F) * G (k / 4) := by rw [mul_assoc _ (G _) F, c1]; noncomm_ring
      _ = F ^ (k + 1) * Kinv * (G (1 / 4) * G (k / 4)) := by
        rw [Kinv_mul_F hF, pow_succ]; noncomm_ring
      _ = F ^ (k + 1) * Kinv * G ((k + 1 : ℕ) / 4) := by rw [G_mul_G, e]

theorem X_mul_divX_of {p : ℚ⟦X⟧} (hp : coeff 0 p = 0) : hX * divX p = p := by
  ext n
  rcases n with _ | n
  · rw [coeff_zero_X_mul, hp]
  · rw [coeff_succ_X_mul, divX, coeff_mk]

theorem expQ_mul_alphaS_mul_vDiff (k : ℕ) : expQ (k / 8) * alphaS k * vDiff =
    expQ (((k + 1 : ℕ) : ℤ) / 8) - expQ (-(((k + 1 : ℕ) : ℤ) : ℚ) / 8) := by
  have h := Finset.sum_range_sub' (fun i : ℕ => expQ (((k : ℚ) + 1 - 2 * i) / 8)) (k + 1)
  rw [alphaS, vDiff, Finset.mul_sum, Finset.sum_mul]
  convert h using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_sub, expQ_mul_expQ]
    congr 2 <;> push_cast <;> ring
  · congr 2 <;> push_cast <;> ring

theorem qInt_succ (k : ℕ) : qInt ((k + 1 : ℕ) : ℤ) = expQ (k / 8) * alphaS k := by
  have hc : coeff 0 (expQ (((k + 1 : ℕ) : ℤ) / 8) - expQ (-(((k + 1 : ℕ) : ℤ) : ℚ) / 8)) = 0 := by
    simp [expQ]
  have h : expQ (k / 8) * alphaS k * divX vDiff =
      divX (expQ (((k + 1 : ℕ) : ℤ) / 8) - expQ (-(((k + 1 : ℕ) : ℤ) : ℚ) / 8)) := by
    refine mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ)) ?_
    rw [X_mul_divX_of hc, ← expQ_mul_alphaS_mul_vDiff]
    nth_rewrite 2 [← X_mul_divX_vDiff]
    ring
  rw [qInt, ← h, mul_assoc, divX_vDiff_mul_inv, mul_one]

theorem constantCoeff_qInt_succ (k : ℕ) : constantCoeff (qInt ((k + 1 : ℕ) : ℤ)) ≠ 0 := by
  rw [qInt_succ, map_mul, alphaS, map_sum]
  simp [expQ, ← coeff_zero_eq_constantCoeff_apply]
  positivity

def thetaPrime (k : ℕ) : ℚ⟦X⟧ :=
  expQ (((k + 1).choose 2 : ℚ) / 8) * vDiff ^ k * (qFact (k + 1))⁻¹

theorem thetaCoeff_succ (k : ℕ) : thetaCoeff (k + 1) = thetaPrime k * vDiff := by
  rw [thetaCoeff, thetaPrime, pow_succ]; ring

theorem thetaPrime_mul_alphaS (k : ℕ) : thetaPrime k * alphaS k = thetaCoeff k := by
  have hq := constantCoeff_qInt_succ k
  have hf : qFact (k + 1) = qFact k * qInt ((k + 1 : ℕ) : ℤ) := by
    rw [qFact, Finset.prod_range_succ]; rfl
  have hch : ((k + 1).choose 2 : ℚ) / 8 = (k.choose 2 : ℚ) / 8 + k / 8 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; push_cast; ring
  rw [thetaPrime, thetaCoeff, hf, PowerSeries.mul_inv_rev, hch, ← expQ_mul_expQ]
  have hinv := PowerSeries.inv_mul_cancel _ hq
  rw [qInt_succ] at hinv ⊢
  linear_combination (expQ ((k.choose 2 : ℚ) / 8) * vDiff ^ k * (qFact k)⁻¹) * hinv

theorem betaS_eq (k : ℕ) : betaS k = expQ (k / 4) * alphaS k := by
  rw [betaS, alphaS, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [expQ_mul_expQ, Finset.mem_range] at *
  congr 1
  rw [Nat.cast_sub (by omega)]
  push_cast; ring

theorem q_E_of {F : UU} (hF : H * F - F * H = -(2 * F)) (hEF : E * F - F * E = cartanQuotient)
    (k : ℕ) : thetaCoeff (k + 1) • (E * F ^ (k + 1) - F ^ (k + 1) * E) =
      thetaCoeff k • (F ^ k * K - Kinv * F ^ k) := by
  have hβ : algebraMap ℚ⟦X⟧ UU (betaS k) = G (k / 4) * algebraMap ℚ⟦X⟧ UU (alphaS k) := by
    rw [betaS_eq, map_mul]
  rw [thetaCoeff_succ, mul_smul, vDiff_smul_comm_pow hF hEF, Kinv_mul_F_pow hF,
    ← thetaPrime_mul_alphaS k, Algebra.smul_def, Algebra.smul_def, map_mul, hβ]
  set t := algebraMap ℚ⟦X⟧ UU (thetaPrime k)
  set a := algebraMap ℚ⟦X⟧ UU (alphaS k)
  have ht : ∀ z, t * z = z * t := fun z => Algebra.commutes _ z
  have ha : ∀ z, a * z = z * a := fun z => Algebra.commutes _ z
  rw [ht (F ^ k * _), mul_assoc t a, ht (a * _), ha (F ^ k * K - _)]
  noncomm_ring

end RMat

open RMat in
theorem comul_op_E (P : DJComul) :
    completedMul _ (map (TensorProduct.comm _ UU UU).toLinearMap (P.comul E)) (rMatOf P.Fq) =
      completedMul _ (rMatOf P.Fq) (P.comul E) :=
  comul_op_E_of P (q_E_of P.H_mul_Fq P.E_mul_Fq)

end UhSl2

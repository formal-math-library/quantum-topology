import Canon.Models.QuantumSl2.QuasiRMatrix
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module


noncomputable section

open TensorProduct Finset

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ}

namespace QuasiRMatrixComm

scoped instance (A B : Type*) [Ring A] [Ring B] [Algebra k A] [Algebra k B] :
    IsRightCancelAdd (A ⊗[k] B) := AddRightCancelSemigroup.toIsRightCancelAdd

theorem qInt_aux_inv (t : ℕ) :
    qInt q (t + 1) * (q : k)⁻¹ ^ (t + 2) + 1 = qInt q (t + 2) * (q : k)⁻¹ ^ (t + 1) := by
  have hq : (q : k) ^ (t + 1) * (q : k)⁻¹ ^ (t + 1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow]
  rw [show qInt q (t + 2) = (q : k) ^ (t + 1) + (q : k)⁻¹ * qInt q (t + 1) from rfl]
  linear_combination -hq

theorem qInt_aux (t : ℕ) :
    qInt q (t + 1) * (q : k) ^ (t + 2) + 1 = qInt q (t + 2) * (q : k) ^ (t + 1) := by
  have h := qInt_add (q := q) 1 (t + 1)
  rw [show 1 + (t + 1) = t + 2 by omega] at h
  have h1 : qInt q 1 = 1 := by simp [qInt]
  have hq : (q : k)⁻¹ ^ (t + 1) * (q : k) ^ (t + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ q.ne_zero, one_pow]
  rw [h, h1]
  linear_combination -hq

theorem E_F_comm' : ((q : k) - (q : k)⁻¹) • (gen .E * gen .F - gen .F * gen .E : U q) =
    gen .K - gen .Kinv := by
  rw [← Units.val_inv_eq_inv_val]; exact E_F_comm

theorem F_pow_K_F (t : ℕ) : (gen .F ^ t * gen .K * gen .F : U q) =
    (q : k)⁻¹ ^ 2 • (gen .F ^ (t + 1) * gen .K) := by
  rw [mul_assoc, DivPow.K_F, mul_smul_comm, ← mul_assoc, ← pow_succ]

theorem F_pow_Kinv_F (t : ℕ) : (gen .F ^ t * gen .Kinv * gen .F : U q) =
    (q : k) ^ 2 • (gen .F ^ (t + 1) * gen .Kinv) := by
  rw [mul_assoc, DivPow.Kinv_F, mul_smul_comm, ← mul_assoc, ← pow_succ]

theorem E_F_pow (t : ℕ) :
    ((q : k) - (q : k)⁻¹) • (gen .E * gen .F ^ (t + 1) - gen .F ^ (t + 1) * gen .E : U q) =
      qInt q (t + 1) • ((q : k)⁻¹ ^ t • (gen .F ^ t * gen .K) -
        (q : k) ^ t • (gen .F ^ t * gen .Kinv)) := by
  induction t with
  | zero => simp [qInt, E_F_comm']
  | succ t ih =>
    have split : (gen .E * gen .F ^ (t + 1 + 1) - gen .F ^ (t + 1 + 1) * gen .E : U q) =
        (gen .E * gen .F ^ (t + 1) - gen .F ^ (t + 1) * gen .E) * gen .F +
          gen .F ^ (t + 1) * (gen .E * gen .F - gen .F * gen .E) := by
      rw [pow_succ _ (t + 1)]; simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [split, smul_add, ← smul_mul_assoc, ih,
      ← mul_smul_comm ((q : k) - (q : k)⁻¹) (gen .F ^ (t + 1) : U q), E_F_comm']
    simp only [smul_mul_assoc, sub_mul, F_pow_K_F, F_pow_Kinv_F, mul_sub, smul_sub, smul_smul]
    rw [show t + 1 + 1 = t + 2 by rfl]
    have h1 := qInt_aux_inv (q := q) t
    have h2 := qInt_aux (q := q) t
    rw [← h1, ← h2]
    module

theorem qFact_ne_zero_of_le {a b : ℕ} (h : a ≤ b) (hb : qFact q b ≠ 0) : qFact q a ≠ 0 := by
  induction b with
  | zero => rwa [Nat.le_zero.1 h]
  | succ b ih =>
    rcases Nat.of_le_succ h with h | rfl
    · exact ih h (right_ne_zero_of_mul hb)
    · exact hb

theorem E_mul_divE {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    (gen .E * divE q t : U q) = qInt q (t + 1) • divE q (t + 1) := by
  have h' : qFact q t ≠ 0 := right_ne_zero_of_mul h
  rw [divE, divE, mul_smul_comm, smul_smul, ← pow_succ', qFact_succ, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (left_ne_zero_of_mul h), one_mul]

theorem divE_mul_E {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    (divE q t * gen .E : U q) = qInt q (t + 1) • divE q (t + 1) := by
  rw [← E_mul_divE h, divE, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

theorem Kinv_mul_divF (t : ℕ) :
    (gen .Kinv * divF q t : U q) = (q : k) ^ (2 * t) • (divF q t * gen .Kinv) := by
  rw [divF, mul_smul_comm, DivPow.mul_pow_of_mul_eq DivPow.Kinv_F, smul_mul_assoc, smul_comm,
    ← pow_mul]

theorem E_divF {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    ((q : k) - (q : k)⁻¹) • (gen .E * divF q (t + 1) - divF q (t + 1) * gen .E : U q) =
      (q : k)⁻¹ ^ t • (divF q t * gen .K) - (q : k) ^ t • (divF q t * gen .Kinv) := by
  have h1 : qInt q (t + 1) ≠ 0 := left_ne_zero_of_mul h
  have e := congrArg (fun x => (qFact q (t + 1))⁻¹ • x) (E_F_pow (q := q) t)
  have hc : (qFact q (t + 1))⁻¹ * qInt q (t + 1) = (qFact q t)⁻¹ := by
    rw [qFact_succ, mul_inv, mul_comm (qInt q (t + 1))⁻¹, mul_assoc, inv_mul_cancel₀ h1, mul_one]
  simp only [smul_sub, smul_smul, smul_mul_assoc, mul_smul_comm, divF] at e ⊢
  rw [← mul_assoc, ← mul_assoc, hc] at e
  rw [mul_comm ((q : k) - (q : k)⁻¹) (qFact q (t + 1))⁻¹, e, mul_comm _ (qFact q t)⁻¹,
    mul_comm _ (qFact q t)⁻¹]

variable (q) in
/-- The term of `theta` in degree `t` with `E F^(t) - F^(t) E` in place of `F^(t)`. -/
def commTerm (t : ℕ) : U q ⊗[k] U q :=
  thetaCoeff q t • ((gen .E * divF q t - divF q t * gen .E) ⊗ₜ divE q t)

theorem commTerm_zero : commTerm q 0 = 0 := by
  simp [commTerm, divF, qFact]

end QuasiRMatrixComm

open QuasiRMatrixComm

variable (q) in
/-- The commutator term of degree `t + 1`: the amount by which the sum `theta q t`, cut off after
degree `t`, fails to exchange `Δ(E)` with `K⁻¹ ⊗ E + E ⊗ 1` (`theta_comulL_E`). -/
def thetaBdry (t : ℕ) : U q ⊗[k] U q :=
  (thetaCoeff q t * qInt q (t + 1)) • ((divF q t * gen .K) ⊗ₜ divE q (t + 1) -
    (q : k) ^ (2 * t) • ((divF q t * gen .Kinv) ⊗ₜ divE q (t + 1)))

theorem QuasiRMatrixComm.commTerm_succ {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    commTerm q (t + 1) = thetaBdry q t := by
  have hq : (q : k) ^ t * (q : k)⁻¹ ^ t = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow]
  rw [commTerm, thetaCoeff_succ, mul_smul, smul_tmul', E_divF h, thetaBdry]
  simp only [sub_tmul, smul_tmul', smul_sub, smul_smul]
  rw [pow_mul, sq, mul_pow]
  simp only [← smul_tmul']
  linear_combination (norm := module)
    (thetaCoeff q t * qInt q (t + 1)) • hq • ((divF q t * gen .K) ⊗ₜ[k] divE q (t + 1))

theorem QuasiRMatrixComm.term_eq {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    thetaCoeff q t • ((divF q t ⊗ₜ divE q t) * (gen .K ⊗ₜ gen .E + gen .E ⊗ₜ 1)) -
      thetaCoeff q t • ((gen .Kinv ⊗ₜ gen .E + gen .E ⊗ₜ 1) * (divF q t ⊗ₜ[k] divE q t)) =
      thetaBdry q t - commTerm q t := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    divE_mul_E h, E_mul_divE h, Kinv_mul_divF, thetaBdry, commTerm]
  simp only [sub_tmul, smul_tmul', tmul_smul, smul_sub, smul_add, smul_smul]
  simp only [← smul_tmul']
  module

theorem theta_comulL_E {N : ℕ} (hN : qFact q (N + 1) ≠ 0) :
    theta q N * comulL q (gen .E) - (gen .Kinv ⊗ₜ gen .E + gen .E ⊗ₜ 1) * theta q N =
      thetaBdry q N := by
  rw [comulL_E, theta, Finset.sum_mul, Finset.mul_sum]
  have hsum (f g : ℕ → U q ⊗[k] U q) (s : Finset ℕ) :
      ∑ i ∈ s, f i - ∑ i ∈ s, g i = ∑ i ∈ s, (f i - g i) := (Finset.sum_sub_distrib f g).symm
  rw [hsum]
  simp only [smul_mul_assoc, mul_smul_comm]
  induction N with
  | zero =>
    rw [Finset.sum_range_one, term_eq hN, commTerm_zero]
    abel
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (right_ne_zero_of_mul hN), term_eq hN,
      commTerm_succ (right_ne_zero_of_mul hN)]
    abel


namespace QuasiRMatrixComm

theorem E_K_E_pow (t : ℕ) : (gen .E * (gen .K * gen .E ^ t) : U q) =
    (q : k)⁻¹ ^ 2 • (gen .K * gen .E ^ (t + 1)) := by
  have h : (gen .E * gen .K : U q) = (q : k)⁻¹ ^ 2 • (gen .K * gen .E) := by
    rw [DivPow.K_E, smul_smul, ← mul_pow, inv_mul_cancel₀ q.ne_zero, one_pow, one_smul]
  rw [← mul_assoc, h, smul_mul_assoc, mul_assoc, ← pow_succ']

theorem E_Kinv_E_pow (t : ℕ) : (gen .E * (gen .Kinv * gen .E ^ t) : U q) =
    (q : k) ^ 2 • (gen .Kinv * gen .E ^ (t + 1)) := by
  rw [← mul_assoc, E_mul_Kinv, Units.val_pow_eq_pow_val, smul_mul_assoc, mul_assoc, ← pow_succ']

theorem E_pow_F (t : ℕ) :
    ((q : k) - (q : k)⁻¹) • (gen .E ^ (t + 1) * gen .F - gen .F * gen .E ^ (t + 1) : U q) =
      qInt q (t + 1) • ((q : k)⁻¹ ^ t • (gen .K * gen .E ^ t) -
        (q : k) ^ t • (gen .Kinv * gen .E ^ t)) := by
  induction t with
  | zero => simp [qInt, E_F_comm']
  | succ t ih =>
    have split : (gen .E ^ (t + 1 + 1) * gen .F - gen .F * gen .E ^ (t + 1 + 1) : U q) =
        gen .E * (gen .E ^ (t + 1) * gen .F - gen .F * gen .E ^ (t + 1)) +
          (gen .E * gen .F - gen .F * gen .E) * gen .E ^ (t + 1) := by
      rw [pow_succ' _ (t + 1)]; simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [split, smul_add, ← mul_smul_comm, ih,
      ← smul_mul_assoc ((q : k) - (q : k)⁻¹) (gen .E * gen .F - gen .F * gen .E : U q), E_F_comm']
    simp only [mul_smul_comm, mul_sub, E_K_E_pow, E_Kinv_E_pow, sub_mul, smul_sub, smul_smul,
      mul_assoc]
    have h1 := qInt_aux_inv (q := q) t
    have h2 := qInt_aux (q := q) t
    rw [show t + 1 + 1 = t + 2 by rfl, ← h1, ← h2]
    module

theorem F_mul_divF {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    (gen .F * divF q t : U q) = qInt q (t + 1) • divF q (t + 1) := by
  rw [divF, divF, mul_smul_comm, smul_smul, ← pow_succ', qFact_succ, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ (left_ne_zero_of_mul h), one_mul]

theorem divF_mul_F {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    (divF q t * gen .F : U q) = qInt q (t + 1) • divF q (t + 1) := by
  rw [← F_mul_divF h, divF, smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']

theorem K_mul_divE' (t : ℕ) :
    (gen .K * divE q t : U q) = (q : k) ^ (2 * t) • (divE q t * gen .K) := K_mul_divE t

theorem Kinv_mul_divE (t : ℕ) :
    (gen .Kinv * divE q t : U q) = (q : k)⁻¹ ^ (2 * t) • (divE q t * gen .Kinv) := by
  rw [divE, mul_smul_comm, DivPow.mul_pow_of_mul_eq DivPow.Kinv_E, smul_mul_assoc, smul_comm,
    ← pow_mul]

theorem F_divE {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    ((q : k) - (q : k)⁻¹) • (gen .F * divE q (t + 1) - divE q (t + 1) * gen .F : U q) =
      (q : k)⁻¹ ^ t • (divE q t * gen .Kinv) - (q : k) ^ t • (divE q t * gen .K) := by
  have h1 : qInt q (t + 1) ≠ 0 := left_ne_zero_of_mul h
  have e := congrArg (fun x => (qFact q (t + 1))⁻¹ • x) (E_pow_F (q := q) t)
  have hc : (qFact q (t + 1))⁻¹ * qInt q (t + 1) = (qFact q t)⁻¹ := by
    rw [qFact_succ, mul_inv, mul_comm (qInt q (t + 1))⁻¹, mul_assoc, inv_mul_cancel₀ h1, mul_one]
  have hK : (gen .K * gen .E ^ t : U q) = (q : k) ^ (2 * t) • (gen .E ^ t * gen .K) := by
    rw [DivPow.mul_pow_of_mul_eq DivPow.K_E, ← pow_mul]
  have hKi : (gen .Kinv * gen .E ^ t : U q) = (q : k)⁻¹ ^ (2 * t) • (gen .E ^ t * gen .Kinv) := by
    rw [DivPow.mul_pow_of_mul_eq DivPow.Kinv_E, ← pow_mul]
  have hq : (q : k) ^ t * (q : k)⁻¹ ^ t = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow]
  simp only [smul_sub, smul_smul, smul_mul_assoc, mul_smul_comm, divE, hK, hKi] at e ⊢
  rw [mul_comm ((q : k) - (q : k)⁻¹) (qFact q (t + 1))⁻¹, ← neg_sub, e]
  linear_combination (norm := module)
    ((qFact q t)⁻¹ * (q : k)⁻¹ ^ t) • hq • (gen .E ^ t * gen .Kinv : U q) -
      ((qFact q t)⁻¹ * (q : k) ^ t) • hq • (gen .E ^ t * gen .K : U q) +
      ((q : k) ^ t * (q : k)⁻¹ ^ (2 * t)) • hc • (gen .E ^ t * gen .Kinv : U q) -
      ((q : k) ^ (2 * t) * (q : k)⁻¹ ^ t) • hc • (gen .E ^ t * gen .K : U q)

variable (q) in
/-- The term of `theta` in degree `t` with `F E^(t) - E^(t) F` in place of `E^(t)`. -/
def commTermF (t : ℕ) : U q ⊗[k] U q :=
  thetaCoeff q t • (divF q t ⊗ₜ (gen .F * divE q t - divE q t * gen .F))

theorem commTermF_zero : commTermF q 0 = 0 := by
  simp [commTermF, divE, qFact]

end QuasiRMatrixComm

variable (q) in
/-- The commutator term of degree `t + 1`: the amount by which the sum `theta q t`, cut off after
degree `t`, fails to exchange `Δ(F)` with `1 ⊗ F + F ⊗ K` (`theta_comulL_F`). -/
def thetaBdryF (t : ℕ) : U q ⊗[k] U q :=
  (thetaCoeff q t * qInt q (t + 1)) • (divF q (t + 1) ⊗ₜ (divE q t * gen .Kinv) -
    (q : k) ^ (2 * t) • (divF q (t + 1) ⊗ₜ (divE q t * gen .K)))

theorem QuasiRMatrixComm.commTermF_succ {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    commTermF q (t + 1) = thetaBdryF q t := by
  have hq : (q : k) ^ t * (q : k)⁻¹ ^ t = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ q.ne_zero, one_pow]
  rw [commTermF, thetaCoeff_succ, mul_smul, ← tmul_smul, F_divE h, thetaBdryF]
  simp only [tmul_sub, tmul_smul, smul_sub, smul_smul]
  rw [pow_mul, sq, mul_pow]
  linear_combination (norm := module)
    (thetaCoeff q t * qInt q (t + 1)) • hq • (divF q (t + 1) ⊗ₜ[k] (divE q t * gen .Kinv))

theorem QuasiRMatrixComm.term_eqF {t : ℕ} (h : qFact q (t + 1) ≠ 0) :
    thetaCoeff q t • ((divF q t ⊗ₜ divE q t) * (1 ⊗ₜ gen .F + gen .F ⊗ₜ gen .Kinv)) -
      thetaCoeff q t • ((1 ⊗ₜ gen .F + gen .F ⊗ₜ gen .K) * (divF q t ⊗ₜ[k] divE q t)) =
      thetaBdryF q t - commTermF q t := by
  simp only [mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
    divF_mul_F h, F_mul_divF h, K_mul_divE', thetaBdryF, commTermF]
  simp only [tmul_sub, smul_tmul', tmul_smul, smul_sub, smul_add, smul_smul]
  simp only [← smul_tmul']
  module

theorem theta_comulL_F {N : ℕ} (hN : qFact q (N + 1) ≠ 0) :
    theta q N * comulL q (gen .F) - (1 ⊗ₜ gen .F + gen .F ⊗ₜ gen .K) * theta q N =
      thetaBdryF q N := by
  rw [comulL_F, theta, Finset.sum_mul, Finset.mul_sum]
  have hsum (f g : ℕ → U q ⊗[k] U q) (s : Finset ℕ) :
      ∑ i ∈ s, f i - ∑ i ∈ s, g i = ∑ i ∈ s, (f i - g i) := (Finset.sum_sub_distrib f g).symm
  rw [hsum]
  simp only [smul_mul_assoc, mul_smul_comm]
  induction N with
  | zero =>
    rw [Finset.sum_range_one, term_eqF hN, commTermF_zero]
    abel
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (right_ne_zero_of_mul hN), term_eqF hN,
      commTermF_succ (right_ne_zero_of_mul hN)]
    abel

theorem theta_comulL_K (N : ℕ) :
    theta q N * comulL q (gen .K) = comulL q (gen .K) * theta q N := by
  rw [comulL_K, theta, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, K_mul_divF,
    K_mul_divE]
  rw [← smul_tmul', tmul_smul, smul_smul, smul_smul, mul_assoc, ← mul_pow,
    inv_mul_cancel₀ q.ne_zero, one_pow, mul_one]

end UqSl2

import Canon.Models.QuantumSl2.SmallCartan
import Mathlib.RingTheory.Nilpotent.Basic

noncomputable section

open TensorProduct

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- The coefficient `c_n = (q - q⁻¹)^n q^{n(n-1)/2} / [n]!` of `Θ`, in the form
`(q - q⁻¹)^n / (n)!_{q^{-2}}` (the `q⁻²`-factorial of `Gaussian.qFact`). -/
def rCoeff (q : kˣ) (n : ℕ) : k := ((q : k) - (q : k)⁻¹) ^ n / Gaussian.qFact (qm q) n

variable (q ℓ) in
/-- The quasi-R-matrix `Θ = ∑_{n<ℓ} c_n E^n ⊗ F^n` of `u_q(sl₂)`. -/
def thetaR : SmallU q ℓ ⊗[k] SmallU q ℓ :=
  ∑ n ∈ Finset.range ℓ,
    rCoeff q n • ((toSmall q ℓ (gen .E) ^ n) ⊗ₜ[k] (toSmall q ℓ (gen .F) ^ n))

variable (q ℓ) in
/-- The universal R-matrix `R = R_K Θ` of `u_q(sl₂)`:
`R = (1/ℓ) ∑_{i,j<ℓ} q^{-2ij} K^i ⊗ K^j · ∑_{n<ℓ} c_n E^n ⊗ F^n`. -/
def rMatrix : SmallU q ℓ ⊗[k] SmallU q ℓ := cartanR q ℓ * thetaR q ℓ

namespace SmallR

/-- `E` in `u_q(sl₂)`. -/
local notation "𝐞" => toSmall q ℓ (gen Gen.E)
/-- `F` in `u_q(sl₂)`. -/
local notation "𝐟" => toSmall q ℓ (gen Gen.F)
/-- `K` in `u_q(sl₂)`. -/
local notation "𝐤" => toSmall q ℓ (gen Gen.K)
/-- `K⁻¹` in `u_q(sl₂)`. -/
local notation "𝐤ᵢ" => toSmall q ℓ (gen Gen.Kinv)

/-- A telescoping rule for sums over `range ℓ` with vanishing boundary terms. -/
theorem sum_shift {M : Type*} [AddCommMonoid M] (A B C : ℕ → M) (hℓ : 0 < ℓ) (h0 : A 0 = 0)
    (hB : B (ℓ - 1) = 0) (hC : C (ℓ - 1) = 0) (h : ∀ n, n + 1 < ℓ → A (n + 1) + B n = C n) :
    ∑ n ∈ Finset.range ℓ, (A n + B n) = ∑ n ∈ Finset.range ℓ, C n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ.ne'
  simp only [Nat.succ_sub_one] at hB hC
  rw [Finset.sum_add_distrib, Finset.sum_range_succ' A, Finset.sum_range_succ B,
    Finset.sum_range_succ C, h0, hB, hC, add_zero, add_zero, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n hn => h n (by have := Finset.mem_range.mp hn; omega)

/-- `∑_{i≤n} q^{2i} = q^{2n} ∑_{i≤n} q^{-2i}`. -/
theorem sum_qp_eq (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), qp q ^ i = qp q ^ n * ∑ i ∈ Finset.range (n + 1), qm q ^ i := by
  rw [← Finset.sum_range_reflect (fun i => qm q ^ i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show n + 1 - 1 - i = n - i by omega,
    show qp q ^ n = qp q ^ i * qp q ^ (n - i) by rw [← pow_add, Nat.add_sub_cancel' hi],
    mul_assoc, ← mul_pow, qp_mul_qm, one_pow, mul_one]

section

variable [IsSmallRoot q ℓ]

/-- `q - q⁻¹ ≠ 0` when `ℓ ≥ 2`. -/
theorem sub_inv_ne_zero (hℓ : 2 ≤ ℓ) : (q : k) - (q : k)⁻¹ ≠ 0 := by
  intro h
  apply SmallBasis.sq_ne_one q ℓ hℓ
  have hq : (q : k) ≠ 0 := q.ne_zero
  have : (q : k) = (q : k)⁻¹ := sub_eq_zero.mp h
  calc (q : k) ^ 2 = q * q := sq _
    _ = q * (q : k)⁻¹ := by rw [← this]
    _ = 1 := mul_inv_cancel₀ hq

/-- The recursion `c_{n+1} (q - q⁻¹)⁻¹ [n+1]_{q⁻²} = c_n` of the coefficients of `Θ`, for `n + 1 <
ℓ`. -/
theorem rCoeff_succ (hℓ : 2 ≤ ℓ) {n : ℕ} (hn : n + 1 < ℓ) :
    rCoeff q (n + 1) * (qc q * ∑ i ∈ Finset.range (n + 1), qm q ^ i) = rCoeff q n := by
  have hF := Gaussian.qFact_ne_zero (qm_isPrimitiveRoot (q := q) (ℓ := ℓ)) hn
  rw [Gaussian.qFact_succ] at hF
  have hF1 := left_ne_zero_of_mul hF
  have hI := right_ne_zero_of_mul hF
  have hs := sub_inv_ne_zero (q := q) hℓ
  rw [Gaussian.qInt] at hI
  rw [rCoeff, rCoeff, Gaussian.qFact_succ, Gaussian.qInt, qc, pow_succ]
  generalize (q : k) - (q : k)⁻¹ = s at hs ⊢
  generalize ∑ j ∈ Finset.range (n + 1), qm q ^ j = S at hI ⊢
  field_simp

/-- `c_0 = 1`. -/
theorem rCoeff_zero : rCoeff q 0 = 1 := by simp [rCoeff, Gaussian.qFact]

omit [IsSmallRoot q ℓ] in
/-- `K E^n = q^{2n} E^n K` in `u_q(sl₂)`. -/
theorem K_mul_E_pow' (n : ℕ) : (toSmall q ℓ (gen .K) * toSmall q ℓ (gen .E) ^ n : SmallU q ℓ) =
    qp q ^ n • (toSmall q ℓ (gen .E) ^ n * toSmall q ℓ (gen .K)) := by
  simpa only [map_mul, map_pow, map_smul] using congrArg (toSmall q ℓ) (K_mul_E_pow (q := q) n)

omit [IsSmallRoot q ℓ] in
/-- `K F^n = q^{-2n} F^n K` in `u_q(sl₂)`. -/
theorem K_mul_F_pow' (n : ℕ) : (toSmall q ℓ (gen .K) * toSmall q ℓ (gen .F) ^ n : SmallU q ℓ) =
    qm q ^ n • (toSmall q ℓ (gen .F) ^ n * toSmall q ℓ (gen .K)) := by
  simpa only [map_mul, map_pow, map_smul] using congrArg (toSmall q ℓ) (K_mul_F_pow (q := q) n)

omit [IsSmallRoot q ℓ] in
/-- `K⁻¹ F^n = q^{2n} F^n K⁻¹` in `u_q(sl₂)`. -/
theorem Kinv_mul_F_pow' (n : ℕ) :
    (toSmall q ℓ (gen .Kinv) * toSmall q ℓ (gen .F) ^ n : SmallU q ℓ) =
      qp q ^ n • (toSmall q ℓ (gen .F) ^ n * toSmall q ℓ (gen .Kinv)) := by
  simpa only [map_mul, map_pow, map_smul] using
    congrArg (toSmall q ℓ) (Kinv_mul_F_pow (q := q) n)

omit [IsSmallRoot q ℓ] in
/-- `E^n K⁻¹ = q^{2n} K⁻¹ E^n` in `u_q(sl₂)`. -/
theorem E_pow_mul_Kinv' (n : ℕ) :
    (toSmall q ℓ (gen .E) ^ n * toSmall q ℓ (gen .Kinv) : SmallU q ℓ) =
      qp q ^ n • (toSmall q ℓ (gen .Kinv) * toSmall q ℓ (gen .E) ^ n) := by
  calc (toSmall q ℓ (gen .E) ^ n * toSmall q ℓ (gen .Kinv) : SmallU q ℓ)
      = toSmall q ℓ (gen .Kinv) * (toSmall q ℓ (gen .K) * toSmall q ℓ (gen .E) ^ n) *
          toSmall q ℓ (gen .Kinv) := by rw [← mul_assoc, Kinv_mul_K', one_mul]
    _ = qp q ^ n • (toSmall q ℓ (gen .Kinv) * toSmall q ℓ (gen .E) ^ n) := by
      rw [K_mul_E_pow', mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv',
        mul_one]

/-- The commutator `[E, F^{n+1}]` in `u_q(sl₂)`. -/
theorem E_mul_F_pow_succ' (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (toSmall q ℓ (gen .E) * toSmall q ℓ (gen .F) ^ (n + 1) : SmallU q ℓ) =
      toSmall q ℓ (gen .F) ^ (n + 1) * toSmall q ℓ (gen .E) +
      qc q • (toSmall q ℓ (gen .F) ^ n *
        ((∑ i ∈ Finset.range (n + 1), qm q ^ i) • toSmall q ℓ (gen .K) -
          (∑ i ∈ Finset.range (n + 1), qp q ^ i) • toSmall q ℓ (gen .Kinv))) := by
  simpa only [map_mul, map_pow, map_smul, map_add, map_sub] using
    congrArg (toSmall q ℓ) (E_mul_F_pow_succ (SmallBasis.sq_ne_one q ℓ hℓ) n)

/-- The commutator `[E^{n+1}, F]` in `u_q(sl₂)`. -/
theorem E_pow_succ_mul_F' (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (toSmall q ℓ (gen .E) ^ (n + 1) * toSmall q ℓ (gen .F) : SmallU q ℓ) =
      toSmall q ℓ (gen .F) * toSmall q ℓ (gen .E) ^ (n + 1) +
      qc q • ((∑ i ∈ Finset.range (n + 1), qm q ^ i) •
          (toSmall q ℓ (gen .K) * toSmall q ℓ (gen .E) ^ n) -
        (∑ i ∈ Finset.range (n + 1), qp q ^ i) •
          (toSmall q ℓ (gen .Kinv) * toSmall q ℓ (gen .E) ^ n)) := by
  simpa only [map_mul, map_pow, map_smul, map_add, map_sub] using
    congrArg (toSmall q ℓ) (E_pow_succ_mul_F (SmallBasis.sq_ne_one q ℓ hℓ) n)

omit [IsSmallRoot q ℓ] in
/-- `E^ℓ = 0` in `u_q(sl₂)`. -/
theorem E_pow_ell : (toSmall q ℓ (gen .E) : SmallU q ℓ) ^ ℓ = 0 := by
  rw [← map_pow, Small.toSmall_E_pow]

omit [IsSmallRoot q ℓ] in
/-- `F^ℓ = 0` in `u_q(sl₂)`. -/
theorem F_pow_ell : (toSmall q ℓ (gen .F) : SmallU q ℓ) ^ ℓ = 0 := by
  rw [← map_pow, Small.toSmall_F_pow]

/-- The coefficient identity in `U q` behind the telescoping of `Θ` against `E`. -/
theorem stepE (hℓ : 2 ≤ ℓ) {n : ℕ} (hn : n + 1 < ℓ) :
    rCoeff q (n + 1) • (gen .E * gen .F ^ (n + 1) - gen .F ^ (n + 1) * gen .E : U q) +
      rCoeff q n • (gen .Kinv * gen .F ^ n) = rCoeff q n • (gen .F ^ n * gen .K) := by
  rw [E_mul_F_pow_succ (SmallBasis.sq_ne_one q ℓ hℓ), add_sub_cancel_left, Kinv_mul_F_pow,
    sum_qp_eq]
  have hrec := rCoeff_succ (q := q) hℓ hn
  have h2 : rCoeff q (n + 1) * (qc q * (qp q ^ n * ∑ i ∈ Finset.range (n + 1), qm q ^ i)) =
      rCoeff q n * qp q ^ n := by rw [← hrec]; ring
  simp only [mul_sub, mul_smul_comm]
  linear_combination (norm := module) hrec • (gen .F ^ n * gen .K : U q) -
    h2 • (gen .F ^ n * gen .Kinv : U q)

omit [IsSmallRoot q ℓ] in
/-- `E^n K⁻¹ = q^{2n} K⁻¹ E^n` in `U q`. -/
theorem E_pow_mul_Kinv (n : ℕ) : (gen .E ^ n * gen .Kinv : U q) =
    qp q ^ n • (gen .Kinv * gen .E ^ n) := by
  calc (gen .E ^ n * gen .Kinv : U q) = gen .Kinv * (gen .K * gen .E ^ n) * gen .Kinv := by
        rw [← mul_assoc, Kinv_mul_K, one_mul]
    _ = qp q ^ n • (gen .Kinv * gen .E ^ n) := by
      rw [K_mul_E_pow, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

/-- The coefficient identity in `U q` behind the telescoping of `Θ` against `F`. -/
theorem stepF (hℓ : 2 ≤ ℓ) {n : ℕ} (hn : n + 1 < ℓ) :
    rCoeff q (n + 1) • (gen .E ^ (n + 1) * gen .F - gen .F * gen .E ^ (n + 1) : U q) +
      rCoeff q n • (gen .E ^ n * gen .Kinv) = rCoeff q n • (gen .K * gen .E ^ n) := by
  rw [E_pow_succ_mul_F (SmallBasis.sq_ne_one q ℓ hℓ), add_sub_cancel_left, E_pow_mul_Kinv,
    sum_qp_eq]
  have hrec := rCoeff_succ (q := q) hℓ hn
  have h2 : rCoeff q (n + 1) * (qc q * (qp q ^ n * ∑ i ∈ Finset.range (n + 1), qm q ^ i)) =
      rCoeff q n * qp q ^ n := by rw [← hrec]; ring
  linear_combination (norm := module) hrec • (gen .K * gen .E ^ n : U q) -
    h2 • (gen .Kinv * gen .E ^ n : U q)

/-- `((1 ⊗ E) + (E ⊗ K⁻¹)) Θ = Θ ((E ⊗ K) + (1 ⊗ E))`. -/
theorem thetaR_E :
    ((1 : SmallU q ℓ) ⊗ₜ[k] toSmall q ℓ (gen .E) +
      toSmall q ℓ (gen .E) ⊗ₜ[k] toSmall q ℓ (gen .Kinv)) * thetaR q ℓ =
    thetaR q ℓ * (toSmall q ℓ (gen .E) ⊗ₜ[k] toSmall q ℓ (gen .K) +
      (1 : SmallU q ℓ) ⊗ₜ[k] toSmall q ℓ (gen .E)) := by
  rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
  · obtain rfl : ℓ = 1 := by have := IsSmallRoot.pos q (ℓ := ℓ); omega
    have hE : (toSmall q 1 (gen .E) : SmallU q 1) = 0 := by
      simpa only [pow_one] using E_pow_ell (q := q) (ℓ := 1)
    simp only [hE, tmul_zero, zero_tmul, add_zero, zero_mul, mul_zero]
  have hsplit : ∀ n, 𝐞 * 𝐟 ^ n =
      𝐟 ^ n * 𝐞 + toSmall q ℓ (gen .E * gen .F ^ n - gen .F ^ n * gen .E) := fun n => by
    have := congrArg (toSmall q ℓ)
      (add_sub_cancel (gen .F ^ n * gen .E : U q) (gen .E * gen .F ^ n)).symm
    simpa only [map_add, map_mul, map_pow] using this
  have lhs : ((1 : SmallU q ℓ) ⊗ₜ[k] 𝐞 + 𝐞 ⊗ₜ[k] 𝐤ᵢ) * thetaR q ℓ =
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((𝐞 ^ n) ⊗ₜ[k] (𝐟 ^ n * 𝐞)) +
      ∑ n ∈ Finset.range ℓ, (rCoeff q n •
          ((𝐞 ^ n) ⊗ₜ[k] toSmall q ℓ (gen .E * gen .F ^ n - gen .F ^ n * gen .E)) +
        rCoeff q n • ((𝐞 ^ (n + 1)) ⊗ₜ[k] (𝐤ᵢ * 𝐟 ^ n))) := by
    rw [thetaR, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [add_mul, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ']
    simp only [hsplit n, tmul_add, smul_add, add_assoc]
  have rhs : thetaR q ℓ * (𝐞 ⊗ₜ[k] 𝐤 + (1 : SmallU q ℓ) ⊗ₜ[k] 𝐞) =
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((𝐞 ^ n) ⊗ₜ[k] (𝐟 ^ n * 𝐞)) +
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((𝐞 ^ (n + 1)) ⊗ₜ[k] (𝐟 ^ n * 𝐤)) := by
    rw [thetaR, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mul_add, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
    rw [add_comm]
  rw [lhs, rhs]
  congr 1
  refine sum_shift _ _ _ (IsSmallRoot.pos q) (by simp) ?_ ?_ fun n hn => ?_
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), E_pow_ell, zero_tmul, smul_zero]
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), E_pow_ell, zero_tmul, smul_zero]
  · rw [← tmul_smul, ← tmul_smul, ← tmul_add, ← tmul_smul]
    congr 1
    simpa only [map_add, map_smul, map_mul, map_pow] using congrArg (toSmall q ℓ) (stepE hℓ hn)

/-- `((K ⊗ F) + (F ⊗ 1)) Θ = Θ ((F ⊗ 1) + (K⁻¹ ⊗ F))`. -/
theorem thetaR_F :
    (toSmall q ℓ (gen .K) ⊗ₜ[k] toSmall q ℓ (gen .F) +
      toSmall q ℓ (gen .F) ⊗ₜ[k] (1 : SmallU q ℓ)) * thetaR q ℓ =
    thetaR q ℓ * (toSmall q ℓ (gen .F) ⊗ₜ[k] (1 : SmallU q ℓ) +
      toSmall q ℓ (gen .Kinv) ⊗ₜ[k] toSmall q ℓ (gen .F)) := by
  rcases Nat.lt_or_ge ℓ 2 with hℓ | hℓ
  · obtain rfl : ℓ = 1 := by have := IsSmallRoot.pos q (ℓ := ℓ); omega
    have hF : (toSmall q 1 (gen .F) : SmallU q 1) = 0 := by
      simpa only [pow_one] using F_pow_ell (q := q) (ℓ := 1)
    simp only [hF, tmul_zero, zero_tmul, add_zero, zero_mul, mul_zero]
  have hsplit : ∀ n, 𝐞 ^ n * 𝐟 =
      𝐟 * 𝐞 ^ n + toSmall q ℓ (gen .E ^ n * gen .F - gen .F * gen .E ^ n) := fun n => by
    have := congrArg (toSmall q ℓ)
      (add_sub_cancel (gen .F * gen .E ^ n : U q) (gen .E ^ n * gen .F)).symm
    simpa only [map_add, map_mul, map_pow] using this
  have lhs : (𝐤 ⊗ₜ[k] 𝐟 + 𝐟 ⊗ₜ[k] (1 : SmallU q ℓ)) * thetaR q ℓ =
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((𝐟 * 𝐞 ^ n) ⊗ₜ[k] (𝐟 ^ n)) +
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((𝐤 * 𝐞 ^ n) ⊗ₜ[k] (𝐟 ^ (n + 1))) := by
    rw [thetaR, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [add_mul, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, ← pow_succ',
      smul_add, add_comm]
  have rhs : thetaR q ℓ * (𝐟 ⊗ₜ[k] (1 : SmallU q ℓ) + 𝐤ᵢ ⊗ₜ[k] 𝐟) =
      ∑ n ∈ Finset.range ℓ, rCoeff q n • ((𝐟 * 𝐞 ^ n) ⊗ₜ[k] (𝐟 ^ n)) +
      ∑ n ∈ Finset.range ℓ, (rCoeff q n •
          (toSmall q ℓ (gen .E ^ n * gen .F - gen .F * gen .E ^ n) ⊗ₜ[k] (𝐟 ^ n)) +
        rCoeff q n • ((𝐞 ^ n * 𝐤ᵢ) ⊗ₜ[k] (𝐟 ^ (n + 1)))) := by
    rw [thetaR, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [mul_add, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
    simp only [hsplit n, add_tmul, smul_add, add_assoc]
  rw [lhs, rhs]
  congr 1
  refine (sum_shift _ _ _ (IsSmallRoot.pos q) (by simp) ?_ ?_ fun n hn => ?_).symm
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), F_pow_ell, tmul_zero, smul_zero]
  · simp only [Nat.sub_add_cancel (IsSmallRoot.pos q (ℓ := ℓ)), F_pow_ell, tmul_zero, smul_zero]
  · rw [smul_tmul', smul_tmul', ← add_tmul, smul_tmul']
    congr 1
    simpa only [map_add, map_smul, map_mul, map_pow] using congrArg (toSmall q ℓ) (stepF hℓ hn)

omit [IsSmallRoot q ℓ] in
/-- `(K ⊗ K) Θ = Θ (K ⊗ K)`. -/
theorem commute_K_tmul_K_thetaR :
    Commute (toSmall q ℓ (gen .K) ⊗ₜ[k] toSmall q ℓ (gen .K)) (thetaR q ℓ) := by
  refine Commute.sum_right _ _ _ fun n _ => ?_
  show _ = _
  rw [mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, K_mul_E_pow', K_mul_F_pow', smul_tmul_smul, ← mul_pow,
    qp_mul_qm, one_pow, one_smul]

/-- `Θ` is a unit: `Θ - 1` is nilpotent. -/
theorem isUnit_thetaR : IsUnit (thetaR q ℓ) := by
  let _ : Ring (SmallU q ℓ ⊗[k] SmallU q ℓ) :=
    @Algebra.TensorProduct.instRing k (SmallU q ℓ) (SmallU q ℓ) _ _ _ _ _
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (IsSmallRoot.pos q (ℓ := ℓ)).ne'
  set X : SmallU q ℓ ⊗[k] SmallU q ℓ := 𝐞 ⊗ₜ[k] 𝐟 with hX
  set Y : SmallU q ℓ ⊗[k] SmallU q ℓ :=
    ∑ n ∈ Finset.range m, rCoeff q (n + 1) • X ^ n with hY
  have hθ : thetaR q ℓ = X * Y + 1 := by
    have hr : Finset.range ℓ = Finset.range (m + 1) := by rw [hm]
    rw [thetaR, hr, Finset.sum_range_succ', hY, Finset.mul_sum]
    simp only [Algebra.TensorProduct.tmul_pow, hX, pow_zero, rCoeff_zero, one_smul,
      Algebra.TensorProduct.one_def, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
      ← pow_succ']
  have hXY : Commute X Y :=
    Commute.sum_right _ _ _ fun n _ => ((Commute.refl X).pow_right n).smul_right _
  have hXn : IsNilpotent X :=
    ⟨ℓ, by rw [hX, Algebra.TensorProduct.tmul_pow, E_pow_ell, zero_tmul]⟩
  rw [hθ]
  exact (Commute.isNilpotent_mul_right hXY hXn).isUnit_add_one

end

end SmallR

end UqSl2

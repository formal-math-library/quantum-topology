import Canon.Models.QuantumSl2.SmallHopf
import Mathlib.Tactic.Module

noncomputable section

namespace UqSl2

universe u

variable {k : Type u} [Field k] {q : kˣ} {ℓ : ℕ}

/-- The scalar `q²` as used in the relations. -/
abbrev qp (q : kˣ) : k := ((q ^ 2 : kˣ) : k)

/-- The scalar `q⁻²` as used in the relations. -/
abbrev qm (q : kˣ) : k := ((q ^ (-2 : ℤ) : kˣ) : k)

/-- The scalar `(q - q⁻¹)⁻¹`. -/
abbrev qc (q : kˣ) : k := ((q : k) - (q : k)⁻¹)⁻¹

/-- `K E^n = q^{2n} E^n K` in `U q`. -/
theorem K_mul_E_pow (n : ℕ) : (gen .K * gen .E ^ n : U q) = qp q ^ n • (gen .E ^ n * gen .K) :=
  Gaussian.mul_pow_comm K_mul_E n

/-- `K F^n = q^{-2n} F^n K` in `U q`. -/
theorem K_mul_F_pow (n : ℕ) : (gen .K * gen .F ^ n : U q) = qm q ^ n • (gen .F ^ n * gen .K) :=
  Gaussian.mul_pow_comm K_mul_F n

/-- `K⁻¹ F^n = q^{2n} F^n K⁻¹` in `U q`. -/
theorem Kinv_mul_F_pow (n : ℕ) :
    (gen .Kinv * gen .F ^ n : U q) = qp q ^ n • (gen .F ^ n * gen .Kinv) :=
  Gaussian.mul_pow_comm Kinv_mul_F n

/-- `E K^n = q^{-2n} K^n E` in `U q`. -/
theorem E_mul_K_pow (n : ℕ) : (gen .E * gen .K ^ n : U q) = qm q ^ n • (gen .K ^ n * gen .E) :=
  Gaussian.mul_pow_comm E_mul_K n

/-- `F K = q² K F` in `U q`. -/
theorem F_mul_K : (gen .F * gen .K : U q) = qp q • (gen .K * gen .F) := by
  rw [K_mul_F, smul_smul, q2_mul_qm2, one_smul]

/-- `F K^n = q^{2n} K^n F` in `U q`. -/
theorem F_mul_K_pow (n : ℕ) : (gen .F * gen .K ^ n : U q) = qp q ^ n • (gen .K ^ n * gen .F) :=
  Gaussian.mul_pow_comm F_mul_K n

/-- `E^{n+1} F = F E^{n+1} + (q - q⁻¹)⁻¹ ([n+1]_+ K E^n - [n+1]_- K⁻¹ E^n)`. -/
theorem E_pow_succ_mul_F (hq : (q : k) ^ 2 ≠ 1) (n : ℕ) :
    (gen .E ^ (n + 1) * gen .F : U q) = gen .F * gen .E ^ (n + 1) +
      qc q • ((∑ i ∈ Finset.range (n + 1), qm q ^ i) • (gen .K * gen .E ^ n) -
        (∑ i ∈ Finset.range (n + 1), qp q ^ i) • (gen .Kinv * gen .E ^ n)) := by
  induction n with
  | zero => simp [E_mul_F_eq hq, Units.val_inv_eq_inv_val]
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_add, ← mul_assoc, E_mul_F_eq hq, mul_smul_comm, mul_sub,
      mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, E_mul_K, E_mul_Kinv,
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ' (fun i => qp q ^ i) (n + 1)]
    simp only [pow_succ', ← Finset.mul_sum, smul_mul_assoc, add_mul, sub_mul, mul_assoc,
      pow_zero, Units.val_inv_eq_inv_val]
    module

/-- `E F^{n+1} = F^{n+1} E + (q - q⁻¹)⁻¹ F^n ([n+1]_+ K - [n+1]_- K⁻¹)`. -/
theorem E_mul_F_pow_succ (hq : (q : k) ^ 2 ≠ 1) (n : ℕ) :
    (gen .E * gen .F ^ (n + 1) : U q) = gen .F ^ (n + 1) * gen .E +
      qc q • (gen .F ^ n * ((∑ i ∈ Finset.range (n + 1), qm q ^ i) • gen .K -
        (∑ i ∈ Finset.range (n + 1), qp q ^ i) • gen .Kinv)) := by
  induction n with
  | zero => simp [E_mul_F_eq hq, Units.val_inv_eq_inv_val]
  | succ n ih =>
    rw [pow_succ' _ (n + 1), ← mul_assoc, E_mul_F_eq hq, add_mul, mul_assoc, ih,
      smul_mul_assoc, sub_mul, K_mul_F_pow, Kinv_mul_F_pow, Finset.sum_range_succ _ (n + 1),
      Finset.sum_range_succ (fun i => qp q ^ i) (n + 1)]
    simp only [mul_add, mul_smul_comm, mul_sub, ← mul_assoc, ← pow_succ',
      Units.val_inv_eq_inv_val]
    module

namespace SmallBasis

variable [IsSmallRoot q ℓ]

variable (q ℓ) in
/-- `q²` is a primitive `ℓ`-th root of unity. -/
theorem isPrimitiveRoot_sq : IsPrimitiveRoot ((q : k) ^ 2) ℓ := IsSmallRoot.isPrimitiveRoot

/-- `(q²)^ℓ = 1`. -/
theorem qp_pow_ell : qp q ^ ℓ = 1 := by
  simp only [qp, q_sq_val]; exact (isPrimitiveRoot_sq q ℓ).pow_eq_one

/-- `(q⁻²)^ℓ = 1`. -/
theorem qm_pow_ell : qm q ^ ℓ = 1 := by
  have h := congrArg (· ^ ℓ) (qm2_mul_q2 (q := q))
  simp only [mul_pow, one_pow] at h
  rwa [qp_pow_ell, mul_one] at h

/-- `q⁻² = (q²)⁻¹`. -/
theorem qm_eq_inv : qm q = (qp q)⁻¹ :=
  eq_inv_of_mul_eq_one_left qm2_mul_q2

variable (q ℓ) in
/-- `q² ≠ 1` when `ℓ ≥ 2`. -/
theorem sq_ne_one (hℓ : 2 ≤ ℓ) : (q : k) ^ 2 ≠ 1 :=
  (isPrimitiveRoot_sq q ℓ).ne_one (by omega)

/-- `∑_{i<ℓ} q^{2i} = 0` when `ℓ ≥ 2`. -/
theorem sum_qp_eq_zero (hℓ : 2 ≤ ℓ) : ∑ i ∈ Finset.range ℓ, qp q ^ i = 0 := by
  simp only [qp, q_sq_val]; exact (isPrimitiveRoot_sq q ℓ).geom_sum_eq_zero (by omega)

/-- `∑_{i<ℓ} q^{-2i} = 0` when `ℓ ≥ 2`. -/
theorem sum_qm_eq_zero (hℓ : 2 ≤ ℓ) : ∑ i ∈ Finset.range ℓ, qm q ^ i = 0 := by
  rw [qm_eq_inv]; simp only [qp, q_sq_val]
  exact (isPrimitiveRoot_sq q ℓ).inv.geom_sum_eq_zero (by omega)

end SmallBasis

/-- An element commuting with the four generators is central. -/
theorem commute_of_gen {z : U q} (h : ∀ g, Commute z (gen g)) (x : U q) : Commute z x := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (Rel q) x
  induction y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r z
  | grade1 g => exact h g
  | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  | add a b ha hb => rw [map_add]; exact ha.add_right hb

/-- An element commuting with `K` commutes with `K⁻¹`. -/
theorem commute_Kinv {z : U q} (h : Commute z (gen .K)) : Commute z (gen .Kinv) :=
  Commute.units_inv_right (u := Kunit) h

open SmallBasis in
/-- `E^ℓ` is central when `q²` is a primitive `ℓ`-th root of unity, `ℓ ≥ 2`. -/
theorem commute_E_pow [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) (x : U q) :
    Commute (gen .E ^ ℓ) x := by
  have hK : Commute (gen .E ^ ℓ : U q) (gen .K) := by
    show _ = _; rw [K_mul_E_pow, qp_pow_ell, one_smul]
  refine commute_of_gen (fun g => ?_) x
  cases g
  · exact (Commute.refl _).pow_left ℓ
  · show _ = _
    obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
    rw [E_pow_succ_mul_F (sq_ne_one q _ hℓ), sum_qm_eq_zero hℓ, sum_qp_eq_zero hℓ]
    simp
  · exact hK
  · exact commute_Kinv hK

open SmallBasis in
/-- `F^ℓ` is central when `q²` is a primitive `ℓ`-th root of unity, `ℓ ≥ 2`. -/
theorem commute_F_pow [IsSmallRoot q ℓ] (hℓ : 2 ≤ ℓ) (x : U q) :
    Commute (gen .F ^ ℓ) x := by
  have hK : Commute (gen .F ^ ℓ : U q) (gen .K) := by
    show _ = _; rw [K_mul_F_pow, qm_pow_ell, one_smul]
  refine commute_of_gen (fun g => ?_) x
  cases g
  · show _ = _
    obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
    rw [E_mul_F_pow_succ (sq_ne_one q _ hℓ), sum_qm_eq_zero hℓ, sum_qp_eq_zero hℓ]
    simp
  · exact (Commute.refl _).pow_left ℓ
  · exact hK
  · exact commute_Kinv hK

open SmallBasis in
/-- `K^ℓ` is central when `q²` is a primitive `ℓ`-th root of unity. -/
theorem commute_K_pow [IsSmallRoot q ℓ] (x : U q) : Commute (gen .K ^ ℓ) x := by
  have hK : Commute (gen .K ^ ℓ : U q) (gen .K) := (Commute.refl _).pow_left ℓ
  refine commute_of_gen (fun g => ?_) x
  cases g
  · show _ = _; rw [E_mul_K_pow, qm_pow_ell, one_smul]
  · show _ = _; rw [F_mul_K_pow, qp_pow_ell, one_smul]
  · exact hK
  · exact commute_Kinv hK

end UqSl2

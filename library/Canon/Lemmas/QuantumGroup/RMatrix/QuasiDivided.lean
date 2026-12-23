/-
The terms of the q-exponential of a quasi-R-matrix factor, through divided powers.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Graded
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# The terms of the `q`-exponential through divided powers

The term `Uq.quasiTerm v e f n = (v - v⁻¹)^n / (n)_(v⁻²)! • e^n ⊗ f^n` of the `q`-exponential of
`(v - v⁻¹) e ⊗ f` is `v^(n(n+1)/2) (1 - v⁻²)^n [n]_v! • e^(n) ⊗ f^(n)` in the divided powers
`x^(n) = x^n / [n]_v!`: the coefficient of the product formula `QuantumGroup.rMatrixFormula`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The coefficient of the `q`-exponential times the quantum factorial: for `v` not a root of
unity, `(v - v⁻¹)^n / (n)_(v⁻²)! * [n]_v! = v^(n(n+1)/2) (1 - v⁻²)^n`. -/
theorem quasiCoeff_mul_qFactorial {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) (n : ℕ) :
    quasiCoeff k v n * qFactorial v n =
      ((v ^ (n * (n + 1) / 2) : kˣ) : k) * (1 - ((v ^ (-2 : ℤ) : kˣ) : k)) ^ n := by
  induction n with
  | zero => simp [quasiCoeff]
  | succ n ih =>
    have hc : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0 := by
      have := KBinomial.sub_inv_ne_zero hv
      rwa [← Units.val_inv_eq_inv_val] at this
    have hrec := quasiCoeff_eq_succ_mul (k := k) hv n
    have hq := sub_inv_mul_qInt v ((n : ℤ) + 1)
    have hgeom := mul_neg_geom_sum ((v ^ (-2 : ℤ) : kˣ) : k) (n + 1)
    have htri : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
      have h2 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
    have hx0 : (v : k) ≠ 0 := v.ne_zero
    have e1 : ((v ^ ((n : ℤ) + 1) : kˣ) : k) = (v : k) ^ (n + 1) := by
      rw [Units.val_zpow_eq_zpow_val]
      exact_mod_cast zpow_natCast (v : k) (n + 1)
    have e2 : ((v ^ (-((n : ℤ) + 1)) : kˣ) : k) = ((v : k) ^ (n + 1))⁻¹ := by
      rw [Units.val_zpow_eq_zpow_val, zpow_neg]
      congr 1
      exact_mod_cast zpow_natCast (v : k) (n + 1)
    have e3 : ((v ^ (-2 : ℤ) : kˣ) : k) ^ (n + 1) = (((v : k) ^ (n + 1))⁻¹) ^ 2 := by
      rw [Units.val_zpow_eq_zpow_val, zpow_neg, zpow_ofNat, inv_pow, inv_pow, ← pow_mul,
        ← pow_mul, mul_comm]
    rw [e1, e2] at hq
    rw [e3] at hgeom
    rw [qFactorial_succ, htri, pow_add, Units.val_mul, Units.val_pow_eq_pow_val (v) (n + 1),
      pow_succ (1 - ((v ^ (-2 : ℤ) : kˣ) : k)) n]
    have hy0 : (v : k) ^ (n + 1) ≠ 0 := pow_ne_zero _ hx0
    have key : ((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((n : ℤ) + 1) =
        (v : k) ^ (n + 1) * ((1 - ((v ^ (-2 : ℤ) : kˣ) : k)) *
          ∑ l ∈ Finset.range (n + 1), ((v ^ (-2 : ℤ) : kˣ) : k) ^ l) := by
      rw [hq, hgeom]
      field_simp
    apply mul_left_cancel₀ hc
    calc ((v : k) - ((v⁻¹ : kˣ) : k)) *
          (quasiCoeff k v (n + 1) * (qFactorial v n * qInt v ((n : ℤ) + 1)))
        = quasiCoeff k v (n + 1) * qFactorial v n *
            (((v : k) - ((v⁻¹ : kˣ) : k)) * qInt v ((n : ℤ) + 1)) := by ring
      _ = (quasiCoeff k v (n + 1) * (((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ *
            ∑ l ∈ Finset.range (n + 1), ((v ^ (-2 : ℤ) : kˣ) : k) ^ l)) * qFactorial v n *
            (((v : k) - ((v⁻¹ : kˣ) : k)) * ((v : k) ^ (n + 1) *
              (1 - ((v ^ (-2 : ℤ) : kˣ) : k)))) := by
          rw [key]
          field_simp
      _ = ((v : k) - ((v⁻¹ : kˣ) : k)) *
            (((v ^ (n * (n + 1) / 2) : kˣ) : k) * (v : k) ^ (n + 1) *
              ((1 - ((v ^ (-2 : ℤ) : kˣ) : k)) ^ n * (1 - ((v ^ (-2 : ℤ) : kˣ) : k)))) := by
          rw [← hrec, ih]
          ring

/-- The term of the `q`-exponential through divided powers: for `v` not a root of unity,
`(v - v⁻¹)^n / (n)_(v⁻²)! • e^n ⊗ f^n = v^(n(n+1)/2) (1 - v⁻²)^n [n]_v! • e^(n) ⊗ f^(n)`. -/
theorem quasiTerm_eq_smul_dividedPower {v : kˣ} (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (e f : Uq k q R) (n : ℕ) :
    quasiTerm v e f n =
      (((v ^ (n * (n + 1) / 2) : kˣ) : k) * (1 - ((v ^ (-2 : ℤ) : kˣ) : k)) ^ n *
          qFactorial v n) •
        (dividedPowerB v e n ⊗ₜ[k] dividedPowerB v f n) := by
  have hF : qFactorial v n ≠ 0 := KBinomial.qFactorial_ne_zero hv n
  have hcoeff : quasiCoeff k v n =
      ((v ^ (n * (n + 1) / 2) : kˣ) : k) * (1 - ((v ^ (-2 : ℤ) : kˣ) : k)) ^ n *
        qFactorial v n * ((qFactorial v n)⁻¹ * (qFactorial v n)⁻¹) := by
    rw [← quasiCoeff_mul_qFactorial hv n]
    field_simp
  rw [quasiTerm, dividedPowerB, dividedPowerB, Ring.inverse_eq_inv', TensorProduct.smul_tmul_smul,
    smul_smul, hcoeff]

end Uq

end QuantumGroup

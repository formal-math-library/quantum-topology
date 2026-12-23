/-
The coefficients of the exponent of Frenkel and Reshetikhin's q-characters.
-/
import Canon.Lemmas.Checks.QuantumAffine.Transfer.CartanSeries

/-!
# The inverse of the symmetrised quantum Cartan matrix

Frenkel and Reshetikhin's matrix `B(q) = D(q) C(q)`, with `D(q)` the diagonal matrix of the
`[d_i]_q`, is symmetric. On the operators `h_{i,n}` the entries of its inverse become those of the
inverse of the quantum Cartan matrix `C(q)`.

## Main results

* `Published5.QCharacterTrace.inv_diagonal_mul_quantumCartanMatrix`
* `Published5.QCharacterTrace.exponent_coeff`
-/

open QuantumGroup QuantumGroup.QuantumAffine GarsideBaxter.Transfer _root_.QuantumAffine

namespace Published5.QCharacterTrace

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} [Fintype I] [DecidableEq I]
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hgcd : Finset.univ.gcd C.d = 1)
  (hq : ¬ IsOfFinOrder q)
include hC hind hgcd hq

/-- `[d_i]_v B̃_ij(v) = C̃_ji(v)` at `v = q ^ n`, `n > 0`. -/
theorem inv_diagonal_mul_quantumCartanMatrix {n : ℕ} (hn : n ≠ 0) (i j : I) :
    qInt (q ^ n) (C.d i) * (Matrix.diagonal (fun l => qInt (q ^ n) (C.d l)) *
      quantumCartanMatrix C (q ^ n))⁻¹ i j = (quantumCartanMatrix C (q ^ n))⁻¹ j i := by
  have hqn : ¬ IsOfFinOrder (q ^ n) := fun h => hq (h.of_pow hn)
  have h0 : ∀ l, qInt (q ^ n) (C.d l) ≠ 0 := fun l =>
    qInt_ne_zero hqn (Nat.cast_ne_zero.2 (C.d_pos l).ne')
  have hs := Checks.QuantumAffine.sub_inv_mul_inv_quantumCartanMatrix hC hind hgcd hq hn i j
  have hd : ∀ l, ((q ^ n : ℂˣ) : ℂ) ^ C.d l - (((q ^ n : ℂˣ) : ℂ) ^ C.d l)⁻¹ =
      (((q ^ n : ℂˣ) : ℂ) - ((q ^ n : ℂˣ) : ℂ)⁻¹) * qInt (q ^ n) (C.d l) := fun l => by
    have := sub_inv_mul_qInt (q ^ n) (C.d l : ℤ)
    rw [zpow_neg, zpow_natCast] at this
    push_cast at this ⊢
    exact this.symm
  have h1 : ((q ^ n : ℂˣ) : ℂ) - ((q ^ n : ℂˣ) : ℂ)⁻¹ ≠ 0 :=
    sub_inv_ne_zero_of_not_isOfFinOrder hqn
  rw [hd, hd, mul_assoc, mul_assoc] at hs
  have hs' := mul_left_cancel₀ h1 hs
  have hinv : (Matrix.diagonal fun l => qInt (q ^ n) (C.d l))⁻¹ =
      Matrix.diagonal fun l => (qInt (q ^ n) (C.d l))⁻¹ :=
    Matrix.inv_eq_right_inv (by simp [Matrix.diagonal_mul_diagonal, h0])
  rw [Matrix.mul_inv_rev, hinv, Matrix.mul_diagonal, ← mul_assoc, ← hs', mul_comm (qInt _ _),
    mul_assoc, mul_inv_cancel₀ (h0 j), mul_one]

/-- The coefficient of `h_{j,-n}` in the exponent, on an ℓ-weight space. -/
theorem exponent_coeff {n : ℕ} (hn : n ≠ 0) (i j : I) :
    (n : ℂ) * (qInt q n)⁻¹ * (Matrix.diagonal (fun l => qInt (q ^ n) (C.d l)) *
        quantumCartanMatrix C (q ^ n))⁻¹ i j *
      (qInt q (C.d i) * ((n : ℂ)⁻¹ * qInt (qPow C q i) n)) =
      (quantumCartanMatrix C (q ^ n))⁻¹ j i := by
  have h1 : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
    simpa using sub_inv_ne_zero_of_not_isOfFinOrder hq
  have hmul : qInt q (C.d i) * qInt (qPow C q i) n = qInt (q ^ n) (C.d i) * qInt q n := by
    refine mul_left_cancel₀ h1 ?_
    have ha := sub_inv_mul_qInt (qPow C q i) (n : ℤ)
    have hb := sub_inv_mul_qInt (q ^ n) (C.d i : ℤ)
    have hc := sub_inv_mul_qInt q (C.d i : ℤ)
    have hd := sub_inv_mul_qInt q (n : ℤ)
    simp only [qPow, zpow_neg, zpow_natCast, ← pow_mul, mul_comm (C.d i) n] at ha hb hc hd ⊢
    rw [← mul_assoc, hc, ha, ← hb, ← hd]
    ring
  rw [← inv_diagonal_mul_quantumCartanMatrix hC hind hgcd hq hn i j]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hqn : qInt q (n : ℤ) ≠ 0 := qInt_ne_zero hq (Nat.cast_ne_zero.2 hn)
  field_simp
  linear_combination (Matrix.diagonal (fun l => qInt (q ^ n) (C.d l)) *
    quantumCartanMatrix C (q ^ n))⁻¹ i j * hmul

end Published5.QCharacterTrace

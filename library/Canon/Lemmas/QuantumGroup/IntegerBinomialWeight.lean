/-
Separating integer weights.
-/
import Canon.Lemmas.QuantumGroup.IntegerBinomial
import Canon.Lemmas.QuantumGroup.RestrictedTensor

/-!
# Separating integer weights

Two integer weights are separated by the powers of the parameter and the Gaussian binomial
coefficients.

## Main results

* `QuantumGroup.qBinomialInt_succ_succ`: Pascal's rule for Gaussian binomial coefficients with
  an integer upper argument.
* `QuantumGroup.eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq`: two different integers `a`, `b`
  are separated by the scalars `v ^ a`, `[a choose t]`: an element `c` of a commutative ring with
  `v ^ a * c = v ^ b * c` and `[a choose t] c = [b choose t] c` for all `t` is zero.
-/

namespace QuantumGroup

section Separation

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Pascal's rule for an integer upper argument:
`[m + 1 choose t + 1] = v^(-(t+1)) [m choose t + 1] + v^(m - t) [m choose t]`. -/
theorem qBinomialInt_succ_succ (m : ℤ) (t : ℕ) :
    qBinomialInt v (m + 1) (t + 1) =
      ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * qBinomialInt v m (t + 1) +
        ((v ^ (m - (t : ℤ)) : Rˣ) : R) * qBinomialInt v m t := by
  rcases m with n | p
  · rw [Int.ofNat_eq_natCast, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      qBinomialInt_natCast, qBinomialInt_natCast, qBinomialInt_natCast, qBinomial_succ_succ]
  · rw [Int.negSucc_eq]
    rcases p with _ | p
    · have e0 : (-(((0 : ℕ) : ℤ) + 1) + 1) = ((0 : ℕ) : ℤ) := by norm_num
      rw [e0, qBinomialInt_natCast, qBinomial_zero_succ, qBinomialInt_neg_succ,
        qBinomialInt_neg_succ, Nat.zero_add, Nat.zero_add, qBinomial_self, qBinomial_self]
      have e1 : ((v ^ (-((((0 : ℕ) : ℤ)) + 1) - (t : ℤ)) : Rˣ) : R) =
          ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) := val_zpow_congr v (by push_cast; ring)
      rw [e1, pow_succ]
      ring
    · have e0 : (-(((p + 1 : ℕ) : ℤ) + 1) + 1) = -((p : ℤ) + 1) := by push_cast; ring
      rw [e0, qBinomialInt_neg_succ, qBinomialInt_neg_succ, qBinomialInt_neg_succ]
      have h := qBinomial_succ_succ' v (p + 1 + t) t
      have e1 : ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * ((v ^ ((t : ℤ) + 1) : Rˣ) : R) = 1 := by
        rw [mul_comm]
        exact val_zpow_mul_neg v _
      have e2 : ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) *
          ((v ^ (-(((p + 1 + t : ℕ) : ℤ) - (t : ℤ))) : Rˣ) : R) =
          ((v ^ (-(((p + 1 : ℕ) : ℤ) + 1) - (t : ℤ)) : Rˣ) : R) :=
        val_zpow_mul_val_zpow v (by push_cast; ring)
      have e3 : p + 1 + (t + 1) = p + 1 + t + 1 := by omega
      have e4 : p + (t + 1) = p + 1 + t := by omega
      rw [e3, e4, h, pow_succ]
      linear_combination ((-1 : R) ^ t * qBinomial v (p + 1 + t) (t + 1)) * e1 +
        ((-1 : R) ^ t * qBinomial v (p + 1 + t) t) * e2

/-- Pascal's rule, solved for the coefficient with the smaller upper argument:
`[m - 1 choose t + 1] = v^(t+1) [m choose t + 1] - v^m [m - 1 choose t]`. -/
theorem qBinomialInt_pred_succ (m : ℤ) (t : ℕ) :
    qBinomialInt v (m - 1) (t + 1) =
      ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * qBinomialInt v m (t + 1) -
        ((v ^ m : Rˣ) : R) * qBinomialInt v (m - 1) t := by
  have h := qBinomialInt_succ_succ v (m - 1) t
  rw [sub_add_cancel] at h
  have e1 : ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) = 1 :=
    val_zpow_mul_neg v _
  have e2 : ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * ((v ^ (m - 1 - (t : ℤ)) : Rˣ) : R) =
      ((v ^ m : Rˣ) : R) := val_zpow_mul_val_zpow v (by ring)
  rw [h]
  linear_combination (-(qBinomialInt v (m - 1) (t + 1))) * e1 -
    (qBinomialInt v (m - 1) t) * e2

variable {v}

/-- The scalars of two weights `a` and `b` agree on `c` after a shift by `1` if they agree
on `c`. -/
theorem qBinomialInt_add_one_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) (t : ℕ) :
    qBinomialInt v (a + 1) t * c = qBinomialInt v (b + 1) t * c := by
  rcases t with _ | t
  · rw [qBinomialInt_zero_right, qBinomialInt_zero_right]
  · rw [qBinomialInt_succ_succ, qBinomialInt_succ_succ]
    have ea : ((v ^ (a - (t : ℤ)) : Rˣ) : R) =
        ((v ^ (-(t : ℤ)) : Rˣ) : R) * ((v ^ a : Rˣ) : R) :=
      (val_zpow_mul_val_zpow v (by ring)).symm
    have eb : ((v ^ (b - (t : ℤ)) : Rˣ) : R) =
        ((v ^ (-(t : ℤ)) : Rˣ) : R) * ((v ^ b : Rˣ) : R) :=
      (val_zpow_mul_val_zpow v (by ring)).symm
    rw [ea, eb]
    linear_combination ((v ^ (-((t : ℤ) + 1)) : Rˣ) : R) * h (t + 1) +
      ((v ^ (-(t : ℤ)) : Rˣ) : R) * qBinomialInt v a t * hK +
      ((v ^ (-(t : ℤ)) : Rˣ) : R) * ((v ^ b : Rˣ) : R) * h t

/-- The scalars of two weights `a` and `b` agree on `c` after a shift by `-1` if they agree
on `c`. -/
theorem qBinomialInt_sub_one_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) (t : ℕ) :
    qBinomialInt v (a - 1) t * c = qBinomialInt v (b - 1) t * c := by
  induction t with
  | zero => rw [qBinomialInt_zero_right, qBinomialInt_zero_right]
  | succ t ih =>
    rw [qBinomialInt_pred_succ, qBinomialInt_pred_succ]
    linear_combination ((v ^ ((t : ℤ) + 1) : Rˣ) : R) * h (t + 1) -
      qBinomialInt v (a - 1) t * hK - ((v ^ b : Rˣ) : R) * ih

/-- The agreement of the eigenvalues of `K` for two weights is preserved by shifts. -/
theorem zpow_add_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c) (s : ℤ) :
    ((v ^ (a + s) : Rˣ) : R) * c = ((v ^ (b + s) : Rˣ) : R) * c := by
  rw [← val_zpow_mul_val_zpow v (add_comm s a), ← val_zpow_mul_val_zpow v (add_comm s b),
    mul_assoc, mul_assoc, hK]

/-- The scalars of two weights `a` and `b` agree on `c` after every shift if they agree
on `c`. -/
theorem qBinomialInt_add_mul_eq {a b : ℤ} {c : R}
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) (s : ℤ) (t : ℕ) :
    qBinomialInt v (a + s) t * c = qBinomialInt v (b + s) t * c := by
  induction s using Int.induction_on generalizing t with
  | zero => rw [add_zero, add_zero]; exact h t
  | succ s ih =>
    rw [← add_assoc, ← add_assoc]
    exact qBinomialInt_add_one_mul_eq (zpow_add_mul_eq hK s) ih t
  | pred s ih =>
    rw [← add_sub_assoc, ← add_sub_assoc]
    exact qBinomialInt_sub_one_mul_eq (zpow_add_mul_eq hK (-(s : ℤ))) ih t

variable (v)

/-- Two different integer weights `a` and `b` are separated by the eigenvalues of `K` and of
the binomial elements: an element `c` with `v ^ a * c = v ^ b * c` and
`[a choose t] c = [b choose t] c` for all `t` is zero. -/
theorem eq_zero_of_zpow_mul_eq_of_qBinomialInt_mul_eq {a b : ℤ} (hab : a ≠ b) (c : R)
    (hK : ((v ^ a : Rˣ) : R) * c = ((v ^ b : Rˣ) : R) * c)
    (h : ∀ t, qBinomialInt v a t * c = qBinomialInt v b t * c) : c = 0 := by
  refine eq_zero_of_qBinomialInt_mul_eq_natCast v 0 (a + -b) (fun e => hab ?_) c fun t => ?_
  · rw [Nat.cast_zero] at e
    exact eq_neg_of_add_eq_zero_left e |>.trans (neg_neg b)
  · have := qBinomialInt_add_mul_eq hK h (-b) t
    rwa [add_neg_cancel] at this

end Separation

end QuantumGroup

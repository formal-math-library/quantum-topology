/-
Logarithms of series and their commutators with currents.
-/
import Canon.QuantumGroup.QuantumAffine
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.NoncommRing

/-!
# Logarithms of series and commutators

`GTL.logCoeff S` are the coefficients of the logarithm of a series with coefficients `S`.  If a
series exchanges with currents by a factor `(Q - t σ) / (1 - Q t σ)`, `σ` the shift of the
currents, the coefficients of its logarithm have the shifts as commutators.
-/

noncomputable section

open Finset

namespace QuantumGroup.GTL

section Log

section Ring

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- The coefficients of the logarithm of the series `∑ S n tⁿ`, for `S 0 = 1`. -/
def logCoeff (S : ℕ → R) : ℕ → R
  | 0 => 0
  | n + 1 => S (n + 1) -
      ((n : ℂ) + 1)⁻¹ • ∑ m : Fin (n + 1), (m.1 : ℂ) • (logCoeff S m.1 * S (n + 1 - m.1))
decreasing_by exact m.isLt

/-- The derivative identity of the logarithm. -/
theorem logCoeff_spec {S : ℕ → R} (h0 : S 0 = 1) (n : ℕ) :
    (n : ℂ) • S n = ∑ m ∈ range (n + 1), (m : ℂ) • (logCoeff S m * S (n - m)) := by
  cases n with
  | zero => simp
  | succ n =>
    have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [sum_range_succ, Nat.sub_self, h0, mul_one, Nat.cast_succ]
    conv_rhs => arg 2; rw [logCoeff]
    rw [smul_sub, smul_inv_smul₀ hn, Fin.sum_univ_eq_sum_range
      (fun m => (m : ℂ) • (logCoeff S m * S (n + 1 - m))) (n + 1)]
    abel

end Ring

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The derivative identity of the exponential. -/
theorem expCoeff_succ (a : ℕ → R) (n : ℕ) :
    ((n : ℂ) + 1) • QuantumAffine.expCoeff a (n + 1) =
      ∑ m ∈ range (n + 1), ((m : ℂ) + 1) • (a (m + 1) * QuantumAffine.expCoeff a (n - m)) := by
  set F : PowerSeries R := PowerSeries.mk fun m => if m = 0 then 0 else a m with hF
  have hF0 : PowerSeries.constantCoeff F = 0 := by
    simp [hF, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hlow : ∀ l i : ℕ, i < l → PowerSeries.coeff i (F ^ l) = 0 := by
    intro l i hi
    obtain ⟨g, hg⟩ : PowerSeries.X ^ l ∣ F ^ l :=
      pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.2 hF0) l
    rw [hg, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hstep : ∀ l : ℕ, ((n : ℂ) + 1) • (((l + 1).factorial : ℂ)⁻¹ •
      PowerSeries.coeff (n + 1) (F ^ (l + 1))) =
      (l.factorial : ℂ)⁻¹ • PowerSeries.coeff n (F ^ l * PowerSeries.derivative R F) := by
    intro l
    have h : PowerSeries.coeff (n + 1) (F ^ (l + 1)) * ((n : R) + 1) =
        ((l : R) + 1) * PowerSeries.coeff n (F ^ l * PowerSeries.derivative R F) := by
      rw [← PowerSeries.coeff_derivative, PowerSeries.derivative_pow, Nat.add_sub_cancel,
        mul_assoc, show ((l + 1 : ℕ) : PowerSeries R) = PowerSeries.C ((l : R) + 1) by simp,
        PowerSeries.coeff_C_mul]
    have cast : ∀ k : ℕ, (k : R) + 1 = algebraMap ℂ R ((k : ℂ) + 1) := fun k => by simp
    rw [cast, cast, mul_comm, ← Algebra.smul_def, ← Algebra.smul_def] at h
    rw [smul_comm, h, smul_smul, Nat.factorial_succ]
    congr 1
    have : (l.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 l.factorial_ne_zero
    have : (l : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero l
    push_cast
    field_simp
  rw [QuantumAffine.expCoeff, sum_range_succ', smul_add, smul_sum]
  simp only [← hF, hstep]
  rw [show PowerSeries.coeff (n + 1) (F ^ 0) = 0 by simp, smul_zero, smul_zero, add_zero]
  simp only [PowerSeries.coeff_mul, smul_sum]
  rw [sum_comm, ← Finset.Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun m hm => ?_
  simp only [Prod.swap_prod_mk]
  rw [QuantumAffine.expCoeff, ← hF, mul_sum, smul_sum,
    ← sum_subset (range_mono (show n - m + 1 ≤ n + 1 by omega)) fun l _ hl => by
      rw [hlow l (n - m) (by simp only [mem_range, not_lt] at hl; omega)]
      simp]
  refine sum_congr rfl fun l _ => ?_
  rw [PowerSeries.coeff_derivative, hF, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero m), ← hF,
    mul_smul_comm, smul_comm, Algebra.smul_def ((m : ℂ) + 1), map_add, map_natCast, map_one]
  congr 1
  ring

/-- **The exponential of the logarithm.** -/
theorem expCoeff_logCoeff {S : ℕ → R} (h0 : S 0 = 1) (n : ℕ) :
    QuantumAffine.expCoeff (logCoeff S) n = S n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [QuantumAffine.expCoeff, h0]
    | succ n =>
      refine smul_right_injective R (Nat.cast_add_one_ne_zero n : (n : ℂ) + 1 ≠ 0) ?_
      change ((n : ℂ) + 1) • _ = ((n : ℂ) + 1) • _
      have h := logCoeff_spec h0 (n + 1)
      rw [sum_range_succ', Nat.cast_zero, zero_smul, add_zero, Nat.cast_succ] at h
      rw [h, expCoeff_succ]
      exact sum_congr rfl fun m hm => by
        rw [ih (n - m) (by omega), Nat.cast_succ, Nat.succ_sub_succ_eq_sub]

end Log

section Commutator

variable {A : Type*} [Ring A] [Algebra ℂ A] {S L : ℕ → A} {X : ℤ → A} {Q : ℂ}

/-- The exchange factor expanded. -/
theorem mul_eq_sum_of_exchange (h0 : ∀ l, S 0 * X l = Q • (X l * S 0))
    (h : ∀ n l, S (n + 1) * X l - Q • (S n * X (l + 1)) =
      Q • (X l * S (n + 1)) - X (l + 1) * S n) (n : ℕ) (l : ℤ) :
    S n * X l = ∑ i ∈ range (n + 1),
      (if i = 0 then Q else Q ^ (i + 1) - Q ^ (i - 1)) • (X (l + i) * S (n - i)) := by
  induction n generalizing l with
  | zero => simp [h0]
  | succ n ih =>
    rw [sub_eq_iff_eq_add.1 (h n l), ih (l + 1)]
    rw [sum_range_succ' _ (n + 1), sum_range_succ' _ n, sum_range_succ' _ n]
    simp only [Nat.succ_ne_zero, if_false, if_true, smul_add, smul_sum, smul_smul,
      Nat.succ_sub_succ_eq_sub, Nat.sub_zero, Nat.cast_zero, add_zero, zero_add, Nat.cast_one]
    rw [add_right_comm (∑ i ∈ range n, _) _ (Q • (X l * S (n + 1)))]
    have e : ∀ i : ℕ, l + ((i + 1 + 1 : ℕ) : ℤ) = l + 1 + ((i + 1 : ℕ) : ℤ) := fun i => by
      push_cast; ring
    simp only [e, pow_succ' Q (_ + 1), mul_sub]
    rw [show (Q * Q ^ 1 - Q ^ 0 : ℂ) = Q * Q - 1 by ring, sub_smul, one_smul]
    simp only [← pow_succ']
    abel

omit [Algebra ℂ A] in
/-- The telescoping sum behind the logarithmic derivative of the exchange factor. -/
theorem sum_exchange_factor (hQ : Q ≠ 0) (j : ℤ) (k : ℕ) :
    ∑ i ∈ range k, (Q ^ (i + 2) - Q ^ i) * (Q ^ (j - 1 - i) - Q ^ ((i : ℤ) + 1 - j)) =
      k * (Q ^ (j + 1) - Q ^ (j - 1)) - (Q ^ (2 * (k : ℤ) + 1 - j) - Q ^ (1 - j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    simp only [← zpow_natCast Q, sub_mul, mul_sub, ← zpow_add₀ hQ]
    push_cast
    ring_nf

omit [Algebra ℂ A] in
/-- The logarithmic derivative of the exchange factor. -/
theorem sum_exchange_log (hQ : Q ≠ 0) (j : ℕ) :
    ∑ i ∈ range j, (if i = 0 then Q else Q ^ (i + 1) - Q ^ (i - 1)) *
        (Q ^ (j - i) - (Q ^ (j - i))⁻¹) =
      (j : ℂ) * if j = 0 then Q else Q ^ (j + 1) - Q ^ (j - 1) := by
  cases j with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have h := sum_exchange_factor hQ ((n : ℤ) + 1) n
    rw [show ∑ i ∈ range n, (Q ^ (i + 2) - Q ^ i) *
        (Q ^ ((n : ℤ) + 1 - 1 - i) - Q ^ ((i : ℤ) + 1 - ((n : ℤ) + 1))) =
        ∑ i ∈ range n, (Q ^ (i + 1 + 1) - Q ^ i) * (Q ^ (n - i) - (Q ^ (n - i))⁻¹) from
      sum_congr rfl fun i hi => by
        rw [← zpow_natCast Q (n - i), ← zpow_neg, Nat.cast_sub (mem_range.1 hi).le]
        ring_nf] at h
    rw [h]
    simp only [two_mul, zpow_add₀ hQ, zpow_sub₀ hQ, zpow_natCast, zpow_one, pow_succ]
    push_cast
    field_simp
    ring

/-- **The coefficients of the logarithm shift the currents.** -/
theorem commutator_of_exchange (hQ : Q ≠ 0) (h0 : ∀ l, S 0 * X l = Q • (X l * S 0))
    (h : ∀ n l, S (n + 1) * X l - Q • (S n * X (l + 1)) =
      Q • (X l * S (n + 1)) - X (l + 1) * S n)
    (hL : ∀ n : ℕ, (n : ℂ) • S n = ∑ m ∈ range (n + 1), (m : ℂ) • (L m * S (n - m)))
    (hS : IsUnit (S 0)) (n : ℕ) (l : ℤ) :
    (n : ℂ) • (L n * X l - X l * L n) = (Q ^ n - (Q ^ n)⁻¹) • X (l + n) := by
  induction n using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    set c : ℕ → ℂ := fun i => if i = 0 then Q else Q ^ (i + 1) - Q ^ (i - 1) with hc
    set e : ℕ → ℂ := fun m => Q ^ m - (Q ^ m)⁻¹
    have hexp : ∀ n l, S n * X l = ∑ i ∈ range (n + 1), c i • (X (l + i) * S (n - i)) :=
      fun n l => mul_eq_sum_of_exchange h0 h n l
    set D : ℕ → ℤ → A := fun m l => (m : ℂ) • (L m * X l - X l * L m)
    -- both expansions of `n • S n * X l`
    have h1 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1),
          c i • ((X (l + i) * ((m : ℂ) • L m) + D m (l + i)) * S (n - i - m)) =
        ∑ i ∈ range (n + 1), ((n : ℂ) * c i) • (X (l + i) * S (n - i)) := by
      have := congrArg (· * X l) (hL n)
      simp only [smul_mul_assoc, hexp, sum_mul, smul_sum, smul_smul] at this
      rw [this]
      simp only [D, mul_assoc, hexp, mul_sum, smul_sum]
      rw [sum_comm' (t' := range (n + 1)) (s' := fun m => range (n - m + 1))
        (fun i m => by simp only [mem_range]; omega)]
      refine sum_congr rfl fun m hm => sum_congr rfl fun i _ => ?_
      simp only [mul_smul_comm, smul_mul_assoc, smul_sub, add_mul, sub_mul, mul_assoc]
      rw [show n - i - m = n - m - i by omega]
      module
    have h2 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1),
        c i • (X (l + i) * ((m : ℂ) • L m) * S (n - i - m)) =
        ∑ i ∈ range (n + 1), (((n - i : ℕ) : ℂ) * c i) • (X (l + i) * S (n - i)) := by
      refine sum_congr rfl fun i _ => ?_
      simp only [mul_assoc, smul_mul_assoc, ← smul_sum, ← mul_sum, ← hL]
      rw [mul_smul_comm, smul_smul, mul_comm]
    simp only [add_mul, smul_add, sum_add_distrib, h2] at h1
    have h3 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1), c i • (D m (l + i) * S (n - i - m)) =
        ∑ i ∈ range (n + 1), ((i : ℂ) * c i) • (X (l + i) * S (n - i)) := by
      rw [eq_sub_of_add_eq' h1, ← sum_sub_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [← sub_smul, Nat.cast_sub (Nat.lt_succ_iff.1 (mem_range.1 hi))]
      congr 1
      ring
    have h4 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1), c i • (D m (l + i) * S (n - i - m)) =
        c 0 • ((D n l - e n • X (l + n)) * S 0) +
          ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1),
            (c i * e m) • (X (l + i + m) * S (n - i - m)) := by
      rw [← sub_eq_iff_eq_add, ← sum_sub_distrib, sum_eq_single 0]
      · rw [← sum_sub_distrib, sum_eq_single n]
        · simp [sub_mul, smul_sub, smul_smul]
        · intro m hm hmn
          rw [Nat.sub_zero, mem_range] at hm
          have hlt : m < n := by omega
          simp [D, ih m hlt, e, smul_smul]
        · simp
      · intro i hi hi0
        rw [← sum_sub_distrib]
        refine sum_eq_zero fun m hm => ?_
        rw [mem_range] at hm hi
        simp [D, ih m (by omega), e, smul_smul]
      · simp
    have h5 : ∑ i ∈ range (n + 1), ∑ m ∈ range (n - i + 1),
        (c i * e m) • (X (l + i + m) * S (n - i - m)) =
        ∑ i ∈ range (n + 1), ((i : ℂ) * c i) • (X (l + i) * S (n - i)) := by
      rw [← sum_range_diag_flip (n + 1)
        (fun i m => (c i * e m) • (X (l + i + m) * S (n - i - m))) |>.trans
          (sum_congr rfl fun i hi => by
            rw [show n + 1 - i = n - i + 1 by rw [mem_range] at hi; omega])]
      refine sum_congr rfl fun j _ => ?_
      have hj : ∀ i ∈ range (j + 1),
          (c i * e (j - i)) • (X (l + i + (j - i : ℕ)) * S (n - i - (j - i))) =
            (c i * e (j - i)) • (X (l + j) * S (n - j)) := fun i hi => by
        rw [mem_range] at hi
        rw [Nat.cast_sub (by omega), show l + (i : ℤ) + ((j : ℤ) - i) = l + j by ring,
          show n - i - (j - i) = n - j by omega]
      rw [sum_congr rfl hj, ← sum_smul, sum_range_succ, show e (j - j) = 0 by simp [e],
        mul_zero, add_zero]
      congr 1
      exact sum_exchange_log hQ j
    rw [h4, h5, add_eq_right, show c 0 = Q from rfl, smul_eq_zero_iff_right hQ,
      hS.mul_left_eq_zero, sub_eq_zero] at h3
    exact h3

end Commutator

end QuantumGroup.GTL

/-
Quantum integers at the root of unity `e^{2πi/r}`.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Basic
import Canon.Lemmas.TuraevViro.QNumber
import Canon.Lemmas.TuraevViro.RootOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Quantum integers at the root of unity `e^{2πi/r}`

Working rules for the quantum integers `balancedInt` at the root `QuantumGroup.turaevViroRoot r`,
and for the number `QuantumGroup.turaevViroZeta r = 2 sin (2π/r)`: the product of a quantum integer
with `q - q⁻¹`, the quantum integers as quotients of sines, their non-vanishing at an odd `r`, and
the principal square root.
-/

namespace QuantumGroup

open Finset

/-- The quantum integer `balancedInt` is the quantum integer `QuantumGroup.qInt`. -/
theorem balancedInt_eq_qInt (v : ℂˣ) (n : ℤ) : balancedInt v n = qInt v n := rfl

/-- The quantum factorial `balancedFactorial` is the quantum factorial
`QuantumGroup.qFactorial`. -/
theorem balancedFactorial_eq_qFactorial (v : ℂˣ) (n : ℕ) :
    balancedFactorial v n = qFactorial v n := rfl

/-- The principal square root of `-1` is `√-1`. -/
theorem neg_one_cpow_half : (-1 : ℂ) ^ (1 / 2 : ℂ) = Complex.I := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num), Complex.log_neg_one,
    show (Real.pi : ℂ) * Complex.I * (1 / 2) = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- The square of the principal square root of `z` is `z`. -/
theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  have h := Complex.cpow_nat_inv_pow z (n := 2) two_ne_zero
  rwa [show (((2 : ℕ) : ℂ))⁻¹ = (1 / 2 : ℂ) by norm_num] at h

/-- The defining property of the quantum integers: `(q - q⁻¹) [n] = q^n - q^{-n}`. -/
theorem sub_inv_mul_balancedInt_eq_zpow_sub (q : ℂˣ) (n : ℤ) :
    ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q n = (q : ℂ) ^ n - (q : ℂ) ^ (-n) := by
  have hx : (q : ℂ) ≠ 0 := q.ne_zero
  have hnat : ∀ m : ℕ, ((q : ℂ) - (q : ℂ)⁻¹) * balancedInt q (m : ℤ) =
      (q : ℂ) ^ (m : ℤ) - (q : ℂ) ^ (-(m : ℤ)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [balancedInt]
    have hs : (m : ℤ).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hm)
    simp only [balancedInt, hs, Int.natAbs_natCast, Int.cast_one, one_mul, mul_sum,
      Units.val_zpow_eq_zpow_val]
    have key : ∀ k ∈ range m, ((q : ℂ) - (q : ℂ)⁻¹) * (q : ℂ) ^ ((m : ℤ) - 1 - 2 * k) =
        (q : ℂ) ^ ((m : ℤ) - 2 * (k : ℕ)) - (q : ℂ) ^ ((m : ℤ) - 2 * ((k + 1 : ℕ) : ℤ)) := by
      intro k _
      have h1 := zpow_add_one₀ hx ((m : ℤ) - 1 - 2 * k)
      have h2 := zpow_sub_one₀ hx ((m : ℤ) - 1 - 2 * k)
      have e1 : (m : ℤ) - 1 - 2 * k + 1 = m - 2 * k := by ring
      have e2 : (m : ℤ) - 1 - 2 * k - 1 = m - 2 * ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1] at h1
      rw [e2] at h2
      rw [h1, h2]
      ring
    rw [sum_congr rfl key, sum_range_sub' (fun i : ℕ => (q : ℂ) ^ ((m : ℤ) - 2 * (i : ℤ)))]
    have e3 : (m : ℤ) - 2 * (m : ℤ) = -(m : ℤ) := by ring
    simp only [Nat.cast_zero, mul_zero, sub_zero, e3]
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · exact hnat m
  · have hneg : balancedInt q (-(m : ℤ)) = -balancedInt q (m : ℤ) := by
      simp [balancedInt, Int.sign_neg]
    rw [hneg, neg_neg, mul_neg, hnat m]
    ring

/-- At `q = e^{2πi/r}` the quantum integers are quotients of sines:
`2 sin (2π/r) · [n] = 2 sin (2nπ/r)`. -/
theorem turaevViroZeta_mul_balancedInt_eq_two_sin (r : ℕ) (n : ℤ) :
    (turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) n =
      ((2 * Real.sin (2 * n * Real.pi / r) : ℝ) : ℂ) := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * Real.pi / r := ⟨_, rfl⟩
  have hq : ((turaevViroRoot r : ℂˣ) : ℂ) = Complex.exp (θ * Complex.I) := by
    rw [hθ]
    simp only [turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot]
    congr 1
    push_cast
    ring
  have h2 : ∀ t : ℝ, Complex.exp (t * Complex.I) - Complex.exp (-(t * Complex.I)) =
      2 * (Real.sin t : ℂ) * Complex.I := by
    intro t
    rw [show -((t : ℂ) * Complex.I) = (-(t : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have key := sub_inv_mul_balancedInt_eq_zpow_sub (turaevViroRoot r) n
  rw [hq, ← Complex.exp_int_mul, ← Complex.exp_int_mul, ← Complex.exp_neg] at key
  have e : (n : ℂ) * ((θ : ℂ) * Complex.I) = (((n : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have e' : ((-n : ℤ) : ℂ) * ((θ : ℂ) * Complex.I) = -((((n : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [e, e', h2, h2] at key
  have hz : (turaevViroZeta r : ℂ) = 2 * (Real.sin θ : ℂ) := by
    rw [hθ, turaevViroZeta, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have e2 : (n : ℝ) * θ = 2 * n * Real.pi / r := by
    rw [hθ]
    ring
  rw [hz, ← e2, Complex.ofReal_mul, Complex.ofReal_ofNat]
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination key

/-- At `q = e^{2πi/r}`, `q - q⁻¹ = √-1 · 2 sin (2π/r)`. -/
theorem turaevViroRoot_sub_inv_eq_I_mul (r : ℕ) :
    ((turaevViroRoot r : ℂˣ) : ℂ) - ((turaevViroRoot r : ℂˣ) : ℂ)⁻¹ =
      Complex.I * (turaevViroZeta r : ℂ) := by
  have hq : ((turaevViroRoot r : ℂˣ) : ℂ) = Complex.exp ((2 * Real.pi / r : ℝ) * Complex.I) := by
    simp only [turaevViroRoot, Units.val_mk0, Complex.expPrimitiveRoot]
    congr 1
    push_cast
    ring
  rw [hq, ← Complex.exp_neg, show -(((2 * Real.pi / r : ℝ) : ℂ) * Complex.I) =
      (-((2 * Real.pi / r : ℝ) : ℂ)) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, turaevViroZeta, Complex.ofReal_mul, Complex.ofReal_sin]
  push_cast
  ring

/-- At `q = e^{2πi/r}`, `q^n - q^{-n} = √-1 · 2 sin (2π/r) · [n]`. -/
theorem sub_zpow_turaevViroRoot_eq_I_mul (r : ℕ) (n : ℤ) :
    ((turaevViroRoot r : ℂˣ) : ℂ) ^ n - ((turaevViroRoot r : ℂˣ) : ℂ) ^ (-n) =
      Complex.I * ((turaevViroZeta r : ℂ) * balancedInt (turaevViroRoot r) n) := by
  rw [← sub_inv_mul_balancedInt_eq_zpow_sub, turaevViroRoot_sub_inv_eq_I_mul, mul_assoc]

/-- For `r ≥ 3` the number `2 sin (2π/r)` is positive. -/
theorem turaevViroZeta_pos_of_three_le (r : ℕ) (hr : 3 ≤ r) : 0 < turaevViroZeta r := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  unfold turaevViroZeta
  apply mul_pos two_pos
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (by positivity) (by linarith)
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- A positive real factor comes out of a complex power: `(t w)^s = t^s w^s` for `t > 0`. -/
theorem ofReal_mul_cpow_of_pos {t : ℝ} (ht : 0 < t) (w s : ℂ) :
    ((t : ℂ) * w) ^ s = (t : ℂ) ^ s * w ^ s := by
  rcases eq_or_ne w 0 with rfl | hw
  · rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simp [Complex.zero_cpow hs]
  · have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ht' hw), Complex.cpow_def_of_ne_zero ht',
      Complex.cpow_def_of_ne_zero hw, Complex.log_ofReal_mul ht hw, Complex.ofReal_log ht.le,
      ← Complex.exp_add]
    ring_nf

/-- The root `e^{2πi/r}` is a primitive `r`-th root of unity. -/
theorem isPrimitiveRoot_turaevViroRoot {r : ℕ} (hr : r ≠ 0) :
    IsPrimitiveRoot (turaevViroRoot r) r := by
  have h := Complex.isPrimitiveRoot_exp r hr
  rw [← IsPrimitiveRoot.coe_units_iff]
  simpa [turaevViroRoot, Complex.expPrimitiveRoot] using h

/-- At `q = e^{2πi/r}` with `r` odd, the quantum integers `[1], …, [r - 1]` do not vanish. -/
theorem balancedInt_turaevViroRoot_ne_zero {r : ℕ} (hr : Odd r) {n : ℕ} (h0 : 0 < n)
    (hn : n < r) : balancedInt (turaevViroRoot r) (n : ℤ) ≠ 0 := by
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact absurd hn (Nat.not_lt_zero n)
  refine TuraevViro.qInt_ne_zero (turaevViroRoot r) n fun h => ?_
  have hdvd : r ∣ 2 * n := (isPrimitiveRoot_turaevViroRoot hr0).dvd_of_pow_eq_one _ h
  have hcop : Nat.Coprime r 2 := Nat.coprime_two_right.2 hr
  exact absurd (Nat.le_of_dvd h0 (hcop.dvd_of_dvd_mul_left hdvd)) (not_le.2 hn)

/-- At `q = e^{2πi/r}` with `r` odd, the quantum factorials `[0]!, …, [r - 1]!` do not vanish. -/
theorem balancedFactorial_turaevViroRoot_ne_zero {r : ℕ} (hr : Odd r) {n : ℕ} (hn : n < r) :
    balancedFactorial (turaevViroRoot r) n ≠ 0 := by
  unfold balancedFactorial
  refine prod_ne_zero_iff.2 fun k hk => ?_
  have hk' : k + 1 < r := lt_of_le_of_lt (Nat.succ_le_of_lt (mem_range.1 hk)) hn
  exact_mod_cast balancedInt_turaevViroRoot_ne_zero hr (Nat.succ_pos k) hk'

/-- `[0]! = 1`. -/
theorem balancedFactorial_zero (v : ℂˣ) : balancedFactorial v 0 = 1 := by
  simp [balancedFactorial]

/-- `[1]! = 1`. -/
theorem balancedFactorial_one (v : ℂˣ) : balancedFactorial v 1 = 1 := by
  simp [balancedFactorial, balancedInt]

/-- `[2]! = [2]`. -/
theorem balancedFactorial_two (v : ℂˣ) : balancedFactorial v 2 = balancedInt v 2 := by
  have h1 : balancedInt v 1 = 1 := by simp [balancedInt]
  simp [balancedFactorial, prod_range_succ, h1]

/-- `[3]! = [2] [3]`. -/
theorem balancedFactorial_three (v : ℂˣ) :
    balancedFactorial v 3 = balancedInt v 2 * balancedInt v 3 := by
  have h1 : balancedInt v 1 = 1 := by simp [balancedInt]
  simp [balancedFactorial, prod_range_succ, h1]

/-- `[4]! = [2] [3] [4]`. -/
theorem balancedFactorial_four (v : ℂˣ) :
    balancedFactorial v 4 = balancedInt v 2 * balancedInt v 3 * balancedInt v 4 := by
  have h1 : balancedInt v 1 = 1 := by simp [balancedInt]
  simp [balancedFactorial, prod_range_succ, h1]

/-- At `r = 4`, `2 sin (2π/r) = 2`. -/
theorem turaevViroZeta_four : turaevViroZeta 4 = 2 := by
  rw [turaevViroZeta, show 2 * Real.pi / ((4 : ℕ) : ℝ) = Real.pi / 2 by push_cast; ring,
    Real.sin_pi_div_two, mul_one]

/-- At `r = 5`, `2 sin (2π/r) > 1`. -/
theorem one_lt_turaevViroZeta_five : 1 < turaevViroZeta 5 := by
  have h : Real.sin (Real.pi / 6) < Real.sin (2 * Real.pi / ((5 : ℕ) : ℝ)) := by
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [Real.pi_pos]
    · push_cast
      linarith [Real.pi_pos]
    · push_cast
      linarith [Real.pi_pos]
  rw [Real.sin_pi_div_six] at h
  unfold turaevViroZeta
  linarith

/-- `[5]! = [2] [3] [4] [5]`. -/
theorem balancedFactorial_five (v : ℂˣ) :
    balancedFactorial v 5 =
      balancedInt v 2 * balancedInt v 3 * balancedInt v 4 * balancedInt v 5 := by
  have h1 : balancedInt v 1 = 1 := by simp [balancedInt]
  simp [balancedFactorial, prod_range_succ, h1]

/-- The root `e^{2πi/r}` raised to the power `r` is `1`. -/
theorem turaevViroRoot_pow_self {r : ℕ} (hr : r ≠ 0) : turaevViroRoot r ^ r = 1 :=
  (isPrimitiveRoot_turaevViroRoot hr).pow_eq_one

/-- For `r ≥ 3` the root `q = e^{2πi/r}` is not its own inverse. -/
theorem turaevViroRoot_sub_inv_ne_zero {r : ℕ} (hr : 3 ≤ r) :
    ((turaevViroRoot r : ℂˣ) : ℂ) - (((turaevViroRoot r)⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  rw [Units.val_inv_eq_inv_val, turaevViroRoot_sub_inv_eq_I_mul]
  exact mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.2 (turaevViroZeta_pos_of_three_le r hr).ne')

/-- For `r ≥ 3`, at `q = e^{2πi/r}`, `[r] = 0`. -/
theorem balancedInt_turaevViroRoot_self {r : ℕ} (hr : 3 ≤ r) :
    balancedInt (turaevViroRoot r) (r : ℤ) = 0 :=
  TuraevViro.qInt_natCast_eq_zero_of_pow_eq_one (turaevViroRoot_pow_self (by omega))
    (turaevViroRoot_sub_inv_ne_zero hr)

/-- For `r ≥ 3`, at `q = e^{2πi/r}`, `[r - n] = -[n]`. -/
theorem balancedInt_turaevViroRoot_sub {r : ℕ} (hr : 3 ≤ r) (n : ℤ) :
    balancedInt (turaevViroRoot r) ((r : ℤ) - n) = -balancedInt (turaevViroRoot r) n :=
  TuraevViro.qInt_natCast_sub_of_pow_eq_one (turaevViroRoot_pow_self (by omega))
    (turaevViroRoot_sub_inv_ne_zero hr) n

/-- At `q = e^{2πi/5}`, `[3] = sin (6π/5) / sin (2π/5) = -1 / (2 cos (π/5)) = -(√5 - 1)/2`. -/
theorem balancedInt_turaevViroRoot_five_three :
    balancedInt (turaevViroRoot 5) 3 = ((-((Real.sqrt 5 - 1) / 2) : ℝ) : ℂ) := by
  have hs : 0 < Real.sin (Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hc0 : 0 < Real.cos (Real.pi / 5) := by
    rw [hc]
    positivity
  have hζ : turaevViroZeta 5 = 4 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) := by
    rw [turaevViroZeta, show 2 * Real.pi / ((5 : ℕ) : ℝ) = 2 * (Real.pi / 5) by push_cast; ring,
      Real.sin_two_mul]
    ring
  have h3 := turaevViroZeta_mul_balancedInt_eq_two_sin 5 3
  rw [show 2 * (((3 : ℤ) : ℝ)) * Real.pi / ((5 : ℕ) : ℝ) = Real.pi / 5 + Real.pi by
    push_cast; ring, Real.sin_add_pi, hζ] at h3
  have h4 : ((4 * Real.sin (Real.pi / 5) * Real.cos (Real.pi / 5) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (mul_pos (mul_pos (by norm_num) hs) hc0).ne'
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  apply mul_left_cancel₀ h4
  rw [h3, ← Complex.ofReal_mul]
  congr 1
  rw [hc]
  linear_combination ((1 / 2) * Real.sin (Real.pi / 5)) * h5

/-- At `q = e^{2πi/5}`, `[2] = -[3] = (√5 - 1)/2`, the inverse of the golden ratio. -/
theorem balancedInt_turaevViroRoot_five_two :
    balancedInt (turaevViroRoot 5) 2 = (((Real.sqrt 5 - 1) / 2 : ℝ) : ℂ) := by
  have h := balancedInt_turaevViroRoot_sub (r := 5) (by norm_num) 3
  rw [show ((5 : ℕ) : ℤ) - 3 = 2 by norm_num, balancedInt_turaevViroRoot_five_three] at h
  rw [h, Complex.ofReal_neg, neg_neg]

/-- At `q = e^{2πi/5}`, `[4] = -[1] = -1`. -/
theorem balancedInt_turaevViroRoot_five_four : balancedInt (turaevViroRoot 5) 4 = -1 := by
  have h := balancedInt_turaevViroRoot_sub (r := 5) (by norm_num) 1
  rw [show ((5 : ℕ) : ℤ) - 1 = 4 by norm_num] at h
  rw [h, balancedInt_eq_qInt, qInt_one]

/-- At `q = e^{2πi/5}`, `[5] = 0`. -/
theorem balancedInt_turaevViroRoot_five_five : balancedInt (turaevViroRoot 5) 5 = 0 :=
  balancedInt_turaevViroRoot_self (r := 5) (by norm_num)

end QuantumGroup

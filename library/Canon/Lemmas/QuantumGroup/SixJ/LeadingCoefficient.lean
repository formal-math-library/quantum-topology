/-
Lowest Laurent coefficients of quantum 6j-symbols at a root of unity.
-/
import Canon.Lemmas.QuantumGroup.SixJ.RootOfUnity
import Canon.Lemmas.VolumeConjecture.SixjSum
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Lowest coefficients at `t = exp (πi/n)`

Near `t₀ = exp (πi/n)` the quantum integer `[j]` is the quotient `(t^j - t^(-j))/(t - t⁻¹)`.  At
`t₀` it is `sin (jπ/n)/sin (π/n)`, and `[n]` has a simple zero.  So a sum of the shape of Racah's,
all of whose summands contain `[n]` in the numerator and not in the denominator, vanishes at
`t₀` to first order as soon as one summand does: all these summands have the same phase.

## Main results

* `QuantumGroup.norm_trailingCoeff_racahSum`: the order and lowest coefficient of the sum.
* `QuantumGroup.norm_trailingCoeff_triangle`: that of the square of a triangle coefficient.
* `QuantumGroup.norm_trailingCoeff_sqrtNearRoot`: from expansions in `t` to expansions in `q`.
* `QuantumGroup.sixJLeadingAbs_eq`: `|ev_n|` as `|c_n(S)| ∏ |c_n(Δ²)|^{1/2}`.
* `QuantumGroup.sixJLeadingAbs_eq_two_mul`: the same in `t`, for a zero and four poles.
-/

open Filter Topology Finset
open VolumeConjecture

noncomputable section

namespace QuantumGroup

/-- The point `exp (πi/n)`. -/
def halfRoot (n : ℕ) : ℂ := Complex.exp (Real.pi * Complex.I / n)

/-- The quantum integer `[j]` as a quotient, a function of `t`. -/
def quantumQuotient (j : ℕ) (t : ℂ) : ℂ := (t ^ j - (t ^ j)⁻¹) / (t - t⁻¹)

/-- The product of the `[j]` for `1 ≤ j ≤ k`, `j ≠ n`, as a function of `t`, for `n ≤ k`. -/
def deletedFactorial (n k : ℕ) (t : ℂ) : ℂ :=
  (∏ j ∈ range (n - 1), quantumQuotient (j + 1) t) *
    ∏ j ∈ range (k - n), quantumQuotient (n + j + 1) t

/-- The quotient of `[n]` by `t - exp (πi/n)`. -/
def reducedQuotient (n : ℕ) (t : ℂ) : ℂ :=
  (t ^ n)⁻¹ * (∑ i ∈ range (2 * n), t ^ i * halfRoot n ^ (2 * n - 1 - i)) / (t - t⁻¹)

/-- The powers of `exp (πi/n)` in terms of the exponential. -/
theorem halfRoot_pow (n j : ℕ) :
    halfRoot n ^ j = Complex.exp ((((j : ℝ) * (Real.pi / n) : ℝ) : ℂ) * Complex.I) := by
  rw [halfRoot, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- A power of `exp (πi/n)` minus its inverse is `2i sin (jπ/n)`. -/
theorem halfRoot_pow_sub_inv (n j : ℕ) :
    halfRoot n ^ j - (halfRoot n ^ j)⁻¹ =
      2 * Complex.I * (Real.sin ((j : ℝ) * (Real.pi / n)) : ℂ) := by
  rw [halfRoot_pow, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- The point `exp (πi/n)` is nonzero. -/
theorem halfRoot_ne_zero (n : ℕ) : halfRoot n ≠ 0 := Complex.exp_ne_zero _

/-- The sine of `jπ/n` is positive for `0 < j < n`. -/
theorem sin_pi_div_nat_pos {n j : ℕ} (hj : 0 < j) (hjn : j < n) :
    0 < Real.sin ((j : ℝ) * (Real.pi / n)) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast hj.trans hjn
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [← mul_div_assoc, div_lt_iff₀ hn, mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hjn) Real.pi_pos

/-- For `n ≥ 2` the point `exp (πi/n)` differs from its inverse. -/
theorem halfRoot_sub_inv_ne_zero {n : ℕ} (hn : 2 ≤ n) : halfRoot n - (halfRoot n)⁻¹ ≠ 0 := by
  have h := halfRoot_pow_sub_inv n 1
  have hs := sin_pi_div_nat_pos (n := n) Nat.one_pos hn
  rw [pow_one] at h
  rw [h]
  refine mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) ?_
  exact_mod_cast hs.ne'

/-- At `exp (πi/n)` the quantum integer `[j]` is `sin (jπ/n)/sin (π/n)`. -/
theorem quantumQuotient_halfRoot {n : ℕ} (j : ℕ) :
    quantumQuotient j (halfRoot n) =
      ((Real.sin ((j : ℝ) * (Real.pi / n)) / Real.sin (Real.pi / n) : ℝ) : ℂ) := by
  have h1 := halfRoot_pow_sub_inv n 1
  rw [pow_one, Nat.cast_one, one_mul] at h1
  rw [quantumQuotient, halfRoot_pow_sub_inv, h1, mul_div_mul_left _ _ (by simp),
    Complex.ofReal_div]

/-- `∏_{j ≤ i} [j]` at `exp (πi/n)`, `i < n`, in terms of `logSinFactorial`. -/
theorem prod_quantumQuotient_halfRoot {n i : ℕ} (hi : i < n) :
    ∏ j ∈ range i, quantumQuotient (j + 1) (halfRoot n) =
      (Real.exp (logSinFactorial n i -
        i * Real.log (2 * Real.sin (Real.pi / n))) : ℂ) := by
  induction i with
  | zero => simp [logSinFactorial]
  | succ i ih =>
    have h1 := sin_pi_div_nat_pos (n := n) Nat.one_pos (by omega : 1 < n)
    rw [Nat.cast_one, one_mul] at h1
    have h2 := sin_pi_div_nat_pos (n := n) (Nat.succ_pos i) hi
    rw [Finset.prod_range_succ, ih (by omega), quantumQuotient_halfRoot, ← Complex.ofReal_mul]
    refine congrArg _ ?_
    rw [show logSinFactorial n (i + 1) = logSinFactorial n i +
      Real.log |2 * Real.sin (((i : ℝ) + 1) * (Real.pi / n))| from Finset.sum_range_succ ..]
    push_cast at h2 ⊢
    rw [add_one_mul (i : ℝ) (Real.log _),
      show ∀ a b c d : ℝ, a + b - (c + d) = (a - c) + (b - d) by intros; ring,
      Real.exp_add, abs_of_pos (by positivity), Real.exp_sub (Real.log _),
      Real.exp_log (by positivity), Real.exp_log (by positivity),
      mul_div_mul_left _ _ two_ne_zero]

/-- `deletedFactorial n (n + i)` at `exp (πi/n)` for `i < n`. -/
theorem deletedFactorial_halfRoot {n i : ℕ} (hi : i < n) :
    deletedFactorial n (n + i) (halfRoot n) =
      ((-1) ^ i * Real.exp (logSinFactorial n (n + i) -
        ((n - 1 + i : ℕ) : ℝ) * Real.log (2 * Real.sin (Real.pi / n))) : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := by
    have : 0 < n := by omega
    positivity
  have hshift : ∀ j : ℕ, quantumQuotient (n + j + 1) (halfRoot n) =
      -quantumQuotient (j + 1) (halfRoot n) := fun j => by
    rw [quantumQuotient_halfRoot, quantumQuotient_halfRoot, ← Complex.ofReal_neg, ← neg_div,
      ← Real.sin_add_pi]
    congr 3
    push_cast
    field_simp
    ring
  have hlast : logSinFactorial n n = logSinFactorial n (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, logSinFactorial, Finset.sum_range_succ]
    have : ((m : ℝ) + 1) * (Real.pi / ((m + 1 : ℕ) : ℝ)) = ((1 : ℕ) : ℝ) * Real.pi := by
      push_cast at hn ⊢
      rw [one_mul, mul_div_cancel₀ _ hn]
    rw [this, log_abs_two_mul_sin_nat_mul_pi, add_zero, logSinFactorial]
  rw [deletedFactorial, Nat.add_sub_cancel_left, prod_quantumQuotient_halfRoot (by omega),
    Finset.prod_congr rfl (fun j _ => hshift j), Finset.prod_neg, Finset.card_range,
    prod_quantumQuotient_halfRoot hi, logSinFactorial_self_add (by omega), hlast]
  push_cast
  rw [← mul_assoc, mul_comm _ ((-1 : ℂ) ^ i), mul_assoc, ← Complex.exp_add]
  congr 2
  ring

/-- The deleted factorial vanishes at `exp (πi/n)` when `k ≥ 2n`. -/
theorem deletedFactorial_halfRoot_eq_zero {n k : ℕ} (hn : 0 < n) (hk : 2 * n ≤ k) :
    deletedFactorial n k (halfRoot n) = 0 := by
  refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := n - 1) (by simp; omega) ?_)
  rw [show n + (n - 1) + 1 = 2 * n by omega, quantumQuotient_halfRoot]
  have : ((2 * n : ℕ) : ℝ) * (Real.pi / n) = 2 * Real.pi := by
    have : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  rw [this, Real.sin_two_pi, zero_div, Complex.ofReal_zero]

/-- At `exp (πi/n)` the reduced quotient has modulus `n/sin (π/n)`. -/
theorem norm_reducedQuotient_halfRoot {n : ℕ} (hn : 2 ≤ n) :
    ‖reducedQuotient n (halfRoot n)‖ = n / Real.sin (Real.pi / n) := by
  have h1 := halfRoot_pow_sub_inv n 1
  rw [pow_one, Nat.cast_one, one_mul] at h1
  have hs := sin_pi_div_nat_pos (n := n) Nat.one_pos hn
  rw [Nat.cast_one, one_mul] at hs
  have hsum : ∑ i ∈ range (2 * n), halfRoot n ^ i * halfRoot n ^ (2 * n - 1 - i) =
      (2 * n : ℕ) * halfRoot n ^ (2 * n - 1) := by
    rw [Finset.sum_congr rfl fun i hi => by
      rw [← pow_add, show i + (2 * n - 1 - i) = 2 * n - 1 by simp at hi; omega]]
    simp
  have hnorm : ∀ j, ‖halfRoot n ^ j‖ = 1 := fun j => by
    rw [halfRoot_pow, Complex.norm_exp_ofReal_mul_I]
  rw [reducedQuotient, hsum, h1, norm_div, norm_mul, norm_mul, norm_inv, hnorm, hnorm,
    norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, Complex.norm_real,
    Real.norm_of_nonneg hs.le, Complex.norm_ofNat]
  push_cast
  field_simp

/-- The quantum integers are analytic at `exp (πi/n)`. -/
theorem analyticAt_quantumQuotient {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    AnalyticAt ℂ (quantumQuotient j) (halfRoot n) := by
  have h0 := halfRoot_ne_zero n
  exact ((analyticAt_id.pow j).sub ((analyticAt_id.pow j).inv (pow_ne_zero _ h0))).div
    (analyticAt_id.sub (analyticAt_id.inv h0)) (halfRoot_sub_inv_ne_zero hn)

/-- The deleted factorials are analytic at `exp (πi/n)`. -/
theorem analyticAt_deletedFactorial {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    AnalyticAt ℂ (deletedFactorial n k) (halfRoot n) :=
  (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _).mul
    (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _)

/-- The reduced quotient is analytic at `exp (πi/n)`. -/
theorem analyticAt_reducedQuotient {n : ℕ} (hn : 2 ≤ n) :
    AnalyticAt ℂ (reducedQuotient n) (halfRoot n) := by
  have h0 := halfRoot_ne_zero n
  exact (((analyticAt_id.pow n).inv (pow_ne_zero _ h0)).mul
    (Finset.analyticAt_fun_sum _ fun i _ => (analyticAt_id.pow i).mul analyticAt_const)).div
    (analyticAt_id.sub (analyticAt_id.inv h0)) (halfRoot_sub_inv_ne_zero hn)

/-- Near `exp (πi/n)` the quantum factorial is a product of the quotients. -/
theorem balancedFactorial_mk0_eq {t : ℂ} (h0 : t ≠ 0) (h1 : t - t⁻¹ ≠ 0) (k : ℕ) :
    balancedFactorial (Units.mk0 t h0) k = ∏ j ∈ range k, quantumQuotient (j + 1) t := by
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [quantumQuotient, eq_div_iff h1, mul_comm]
  have := sub_inv_mul_balancedInt_eq_zpow_sub (Units.mk0 t h0) ((j + 1 : ℕ) : ℤ)
  rw [Units.val_mk0, zpow_neg, zpow_natCast] at this
  exact_mod_cast this

/-- For `n ≤ k` the factorial contains the simple zero `[n]`. -/
theorem prod_quantumQuotient_eq_sub_mul {n k : ℕ} (hn : 2 ≤ n) (hk : n ≤ k) {t : ℂ}
    (h0 : t ≠ 0) :
    ∏ j ∈ range k, quantumQuotient (j + 1) t =
      (t - halfRoot n) * (reducedQuotient n t * deletedFactorial n k t) := by
  have hsplit : ∏ j ∈ range k, quantumQuotient (j + 1) t =
      quantumQuotient n t * deletedFactorial n k t := by
    conv_lhs => rw [show k = (n - 1) + 1 + (k - n) by omega]
    rw [Finset.prod_range_add, Finset.prod_range_succ, deletedFactorial,
      show n - 1 + 1 = n by omega]
    ring
  have hroot : halfRoot n ^ (2 * n) = 1 := by
    have h : ((2 * n : ℕ) : ℝ) * (Real.pi / n) = 2 * Real.pi := by
      have : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    rw [halfRoot_pow, h]
    push_cast
    exact Complex.exp_two_pi_mul_I
  have hq : quantumQuotient n t = (t - halfRoot n) * reducedQuotient n t := by
    have hg := geom_sum₂_mul t (halfRoot n) (2 * n)
    rw [hroot, two_mul, pow_add, ← two_mul] at hg
    rw [quantumQuotient, reducedQuotient, ← mul_div_assoc]
    refine congrArg (· / (t - t⁻¹)) ?_
    rw [mul_left_comm, mul_comm (t - _), hg]
    field_simp
  rw [hsplit, hq, mul_assoc]

/-- Near `exp (πi/n)`, `t` is nonzero and differs from its inverse. -/
theorem eventually_ne_zero_and_sub_inv {n : ℕ} (hn : 2 ≤ n) :
    ∀ᶠ t in 𝓝[≠] halfRoot n, t ≠ 0 ∧ t - t⁻¹ ≠ 0 := by
  have h0 := halfRoot_ne_zero n
  refine (eventually_ne_nhds h0).filter_mono nhdsWithin_le_nhds |>.and ?_
  exact (ContinuousAt.eventually_ne ((continuousAt_id.sub (continuousAt_inv₀ h0)))
    (halfRoot_sub_inv_ne_zero hn)).filter_mono nhdsWithin_le_nhds

/-- **The order and lowest coefficient of Racah's sum at `exp (πi/n)`** when every summand
contains `[n]` exactly in the numerator. -/
theorem norm_trailingCoeff_racahSum {n : ℕ} (hn : 2 ≤ n) {T : Fin 4 → ℕ} {Q : Fin 3 → ℕ}
    {s : Finset ℕ} (hs : ∀ z, z ∈ s ↔ (∀ a, T a ≤ z) ∧ ∀ b, z ≤ Q b)
    (hsum : T 0 + T 1 + T 2 + T 3 = Q 0 + Q 1 + Q 2) (hbig : ∀ z ∈ s, n ≤ z + 1)
    (hgap : ∀ a b, Q b < n + T a) (hne : (sixjRange n T Q).Nonempty) {f : ℂ → ℂ}
    (hf : ∀ t (h : t ≠ 0), f t = ∑ z ∈ s, (-1) ^ z * balancedFactorial (Units.mk0 t h) (z + 1) /
      ((∏ a, balancedFactorial (Units.mk0 t h) (z - T a)) *
        ∏ b, balancedFactorial (Units.mk0 t h) (Q b - z))) :
    meromorphicOrderAt f (halfRoot n) = 1 ∧
    ‖meromorphicTrailingCoeffAt f (halfRoot n)‖ = n / Real.sin (Real.pi / n) *
      ∑ z ∈ sixjRange n T Q, Real.exp (sixjTermExponent n T Q z) := by
  set den : ℕ → ℂ → ℂ := fun z t => (∏ a, ∏ j ∈ range (z - T a), quantumQuotient (j + 1) t) *
    ∏ b, ∏ j ∈ range (Q b - z), quantumQuotient (j + 1) t with hden
  set G : ℂ → ℂ := fun t => reducedQuotient n t *
    ∑ z ∈ s, (-1) ^ z * deletedFactorial n (z + 1) t / den z t with hG
  have hmem : ∀ z ∈ s, (∀ a, z - T a < n) ∧ ∀ b, Q b - z < n := fun z hz => by
    obtain ⟨h1, h2⟩ := (hs z).1 hz
    exact ⟨fun a => by have := h2 0; have := hgap a 0; omega,
      fun b => by have := h1 0; have := hgap 0 b; omega⟩
  set L : ℝ := Real.log (2 * Real.sin (Real.pi / n)) with hL
  have hden0 : ∀ z ∈ s, den z (halfRoot n) =
      (Real.exp (∑ a, (logSinFactorial n (z - T a) - ((z - T a : ℕ) : ℝ) * L) +
        ∑ b, (logSinFactorial n (Q b - z) - ((Q b - z : ℕ) : ℝ) * L)) : ℂ) := fun z hz => by
    simp only [hden]
    rw [Finset.prod_congr rfl fun a _ => prod_quantumQuotient_halfRoot ((hmem z hz).1 a),
      Finset.prod_congr rfl fun b _ => prod_quantumQuotient_halfRoot ((hmem z hz).2 b),
      Real.exp_add, Real.exp_sum, Real.exp_sum, Complex.ofReal_mul, Complex.ofReal_prod,
      Complex.ofReal_prod]
  have hGan : AnalyticAt ℂ G (halfRoot n) := by
    refine (analyticAt_reducedQuotient hn).mul (Finset.analyticAt_fun_sum _ fun z hz => ?_)
    refine (analyticAt_const.mul (analyticAt_deletedFactorial hn _)).div ?_ ?_
    · exact (Finset.analyticAt_fun_prod _ fun _ _ =>
        Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _).mul
        (Finset.analyticAt_fun_prod _ fun _ _ =>
          Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _)
    · rw [hden0 z hz]
      exact Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)
  have hsub : sixjRange n T Q ⊆ s := fun z hz => (hs z).2 (mem_sixjRange.1 hz).2
  have hval : ∑ z ∈ s, (-1) ^ z * deletedFactorial n (z + 1) (halfRoot n) / den z (halfRoot n) =
      (((-1) ^ (n - 1) * ∑ z ∈ sixjRange n T Q, Real.exp (sixjTermExponent n T Q z) : ℝ) : ℂ) := by
    rw [← Finset.sum_subset hsub fun z hz hz' => ?_, Finset.mul_sum, Complex.ofReal_sum]
    · refine Finset.sum_congr rfl fun z hz => ?_
      obtain ⟨hz2, hzT, hzQ⟩ := mem_sixjRange.1 hz
      obtain ⟨i, hi⟩ : ∃ i, z + 1 = n + i := ⟨z + 1 - n, by have := hbig z (hsub hz); omega⟩
      have hsign : ((-1 : ℂ) ^ z) * (-1) ^ i = (-1) ^ (n - 1) := by
        rw [← pow_add, show z + i = (n - 1) + 2 * i by omega, pow_add, pow_mul]
        simp
      have key : ∀ A B : ℝ,
          (-1 : ℂ) ^ z * (((-1) ^ i * Real.exp A : ℝ) : ℂ) / (Real.exp B : ℂ) =
            (((-1) ^ (n - 1) * Real.exp (A - B) : ℝ) : ℂ) := fun A B => by
        rw [Real.exp_sub]
        push_cast
        rw [← mul_assoc, hsign, mul_div_assoc]
      rw [hden0 z (hsub hz), hi, deletedFactorial_halfRoot (by omega), ← hi, key]
      congr 3
      rw [sixjTermExponent]
      have hc : ((n - 1 + i : ℕ) : ℝ) = z := by exact_mod_cast (show n - 1 + i = z by omega)
      have hs' : (T 0 : ℝ) + T 1 + T 2 + T 3 = Q 0 + Q 1 + Q 2 := by exact_mod_cast hsum
      simp only [Fin.sum_univ_four, Fin.sum_univ_three, Nat.cast_sub (hzT _),
        Nat.cast_sub (hzQ _), hc, ← hL]
      linear_combination (-L) * hs'
    · rw [deletedFactorial_halfRoot_eq_zero (by omega) ?_, mul_zero, zero_div]
      by_contra h
      exact hz' (mem_sixjRange.2 ⟨by omega, (hs z).1 hz⟩)
  have hpos : 0 < ∑ z ∈ sixjRange n T Q, Real.exp (sixjTermExponent n T Q z) :=
    Finset.sum_pos (fun z _ => Real.exp_pos _) hne
  have hG0 : ‖G (halfRoot n)‖ = n / Real.sin (Real.pi / n) *
      ∑ z ∈ sixjRange n T Q, Real.exp (sixjTermExponent n T Q z) := by
    simp only [hG]
    rw [hval, norm_mul, norm_reducedQuotient_halfRoot hn, Complex.norm_real, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg hpos.le]
  have hne0 : G (halfRoot n) ≠ 0 := fun h => by
    rw [h, norm_zero, eq_comm, mul_eq_zero] at hG0
    have hs1 := sin_pi_div_nat_pos (n := n) Nat.one_pos hn
    rw [Nat.cast_one, one_mul] at hs1
    exact hG0.elim (div_ne_zero (by positivity) hs1.ne') hpos.ne'
  have hev : f =ᶠ[𝓝[≠] halfRoot n] fun t => (t - halfRoot n) ^ (1 : ℤ) • G t := by
    filter_upwards [eventually_ne_zero_and_sub_inv hn] with t ⟨h0, h1⟩
    rw [hf t h0, zpow_one, smul_eq_mul]
    simp only [hG, hden, balancedFactorial_mk0_eq h0 h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [prod_quantumQuotient_eq_sub_mul hn (hbig z hz) h0]
    ring
  refine ⟨?_, by rw [hGan.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hne0 hev, hG0]⟩
  have hfm : MeromorphicAt f (halfRoot n) := by
    rw [MeromorphicAt.meromorphicAt_congr hev]
    fun_prop
  exact_mod_cast (meromorphicOrderAt_eq_int_iff hfm).2 ⟨G, hGan, hne0, hev⟩

/-- **The order and lowest coefficient of the square of a triangle coefficient at `exp (πi/n)`**
when the excesses are below `n` and the sum plus one is between `n` and `2n`. -/
theorem norm_trailingCoeff_triangle {n x y w k : ℕ} (hn : 2 ≤ n) (hx : x < n) (hy : y < n)
    (hw : w < n) (hk : n ≤ k + 1) (hk' : k + 1 < 2 * n) (hsum : x + y + w = k) {f : ℂ → ℂ}
    (hf : ∀ t (h : t ≠ 0), f t = balancedFactorial (Units.mk0 t h) x *
      balancedFactorial (Units.mk0 t h) y * balancedFactorial (Units.mk0 t h) w /
        balancedFactorial (Units.mk0 t h) (k + 1)) :
    meromorphicOrderAt f (halfRoot n) = -1 ∧
    ‖meromorphicTrailingCoeffAt f (halfRoot n)‖ = Real.sin (Real.pi / n) / n *
      Real.exp (logSinFactorial n x + logSinFactorial n y + logSinFactorial n w -
        logSinFactorial n (k + 1)) := by
  set num : ℂ → ℂ := fun t => (∏ j ∈ range x, quantumQuotient (j + 1) t) *
    (∏ j ∈ range y, quantumQuotient (j + 1) t) * ∏ j ∈ range w, quantumQuotient (j + 1) t
    with hnum
  set H : ℂ → ℂ := fun t => num t / (reducedQuotient n t * deletedFactorial n (k + 1) t) with hH
  obtain ⟨i, hi⟩ : ∃ i, k + 1 = n + i := ⟨k + 1 - n, by omega⟩
  have hsin := sin_pi_div_nat_pos (n := n) Nat.one_pos hn
  rw [Nat.cast_one, one_mul] at hsin
  set L : ℝ := Real.log (2 * Real.sin (Real.pi / n)) with hL
  have hnum0 : num (halfRoot n) = (Real.exp ((logSinFactorial n x - x * L) +
      (logSinFactorial n y - y * L) + (logSinFactorial n w - w * L)) : ℂ) := by
    simp only [hnum]
    rw [prod_quantumQuotient_halfRoot hx, prod_quantumQuotient_halfRoot hy,
      prod_quantumQuotient_halfRoot hw, Real.exp_add, Real.exp_add, Complex.ofReal_mul,
      Complex.ofReal_mul]
  have hdel : ‖deletedFactorial n (k + 1) (halfRoot n)‖ =
      Real.exp (logSinFactorial n (k + 1) - (k : ℝ) * L) := by
    rw [hi, deletedFactorial_halfRoot (by omega), show n - 1 + i = k by omega,
      Complex.norm_real, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hd0 : reducedQuotient n (halfRoot n) * deletedFactorial n (k + 1) (halfRoot n) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_mul, norm_reducedQuotient_halfRoot hn, hdel]
    exact mul_ne_zero (div_ne_zero hn0 hsin.ne') (Real.exp_ne_zero _)
  have hHan : AnalyticAt ℂ H (halfRoot n) :=
    (((Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _).mul
      (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _)).mul
      (Finset.analyticAt_fun_prod _ fun _ _ => analyticAt_quantumQuotient hn _)).div
      ((analyticAt_reducedQuotient hn).mul (analyticAt_deletedFactorial hn _)) hd0
  have hH0 : ‖H (halfRoot n)‖ = Real.sin (Real.pi / n) / n *
      Real.exp (logSinFactorial n x + logSinFactorial n y + logSinFactorial n w -
        logSinFactorial n (k + 1)) := by
    show ‖num (halfRoot n) / (_ * _)‖ = _
    rw [hnum0, norm_div, norm_mul, norm_reducedQuotient_halfRoot hn, hdel, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      show ∀ a b c d : ℝ, a / (b / c * d) = c / b * (a / d) from fun a b c d => by
        rw [div_mul_eq_div_div, div_div_eq_mul_div]; ring,
      ← Real.exp_sub]
    congr 2
    have : ((x : ℝ) + y + w) = k := by exact_mod_cast hsum
    linear_combination (-L) * this
  have hne : H (halfRoot n) ≠ 0 := by
    rw [← norm_ne_zero_iff, hH0]
    exact mul_ne_zero (div_ne_zero hsin.ne' hn0) (Real.exp_ne_zero _)
  have hev : f =ᶠ[𝓝[≠] halfRoot n] fun t => (t - halfRoot n) ^ (-1 : ℤ) • H t := by
    filter_upwards [eventually_ne_zero_and_sub_inv hn, self_mem_nhdsWithin] with t ⟨h0, h1⟩ ht
    rw [hf t h0, zpow_neg_one, smul_eq_mul]
    simp only [hH, hnum, balancedFactorial_mk0_eq h0 h1]
    rw [prod_quantumQuotient_eq_sub_mul hn hk h0, div_mul_eq_div_div, inv_mul_eq_div,
      div_right_comm]
  have hfm : MeromorphicAt f (halfRoot n) := by
    rw [MeromorphicAt.meromorphicAt_congr hev]
    fun_prop
  refine ⟨?_, by rw [hHan.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hne hev, hH0]⟩
  exact_mod_cast (meromorphicOrderAt_eq_int_iff hfm).2 ⟨H, hHan, hne, hev⟩

/-! ### Expansions in `q` -/

/-- The trailing coefficient of a composite with a map of nonzero derivative. -/
theorem meromorphicTrailingCoeffAt_fun_comp {f g : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f (g x))
    (hg : AnalyticAt ℂ g x) (hd : deriv g x ≠ 0) :
    meromorphicTrailingCoeffAt (fun z => f (g z)) x =
      deriv g x ^ (meromorphicOrderAt f (g x)).untop₀ * meromorphicTrailingCoeffAt f (g x) := by
  have ho : meromorphicOrderAt (fun z => f (g z)) x = meromorphicOrderAt f (g x) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero hg hd
  rcases eq_or_ne (meromorphicOrderAt f (g x)) ⊤ with h | h
  · rw [h] at ho ⊢
    rw [MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top ho,
      MeromorphicAt.meromorphicTrailingCoeffAt_of_order_eq_top h, mul_zero]
  obtain ⟨F, hF, hF0, hev⟩ := (meromorphicOrderAt_ne_top_iff hf).1 h
  obtain ⟨φ, hφ, hφ0, hgφ⟩ := ((hg.sub analyticAt_const).analyticOrderAt_eq_natCast (n := 1)).1
    (hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd)
  simp only [pow_one, smul_eq_mul, Pi.sub_apply] at hgφ
  have hder : deriv g x = φ x := by
    have e : g =ᶠ[𝓝 x] fun z => g x + (z - x) * φ z :=
      hgφ.mono fun z hz => by show g z = g x + (z - x) * φ z; rw [← hz]; ring
    rw [e.deriv_eq]
    simpa using ((((hasDerivAt_id x).sub_const x).mul hφ.differentiableAt.hasDerivAt).const_add
      (g x)).deriv
  have hnc : ¬EventuallyConst g (𝓝 x) := by
    rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top,
      hg.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd]
    simp
  set k := (meromorphicOrderAt f (g x)).untop₀
  have key : (fun z => f (g z)) =ᶠ[𝓝[≠] x] fun z => (z - x) ^ k • (φ z ^ k * F (g z)) := by
    filter_upwards [hev.comp_tendsto (hg.map_nhdsNE hnc),
      hgφ.filter_mono nhdsWithin_le_nhds] with z hz hz'
    simp only [Function.comp_apply, smul_eq_mul] at hz
    rw [hz, hz', smul_eq_mul, mul_zpow, mul_assoc]
  have han : AnalyticAt ℂ (fun z => φ z ^ k * F (g z)) x :=
    (hφ.zpow hφ0).mul (hF.comp hg)
  rw [han.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE
      (mul_ne_zero (zpow_ne_zero _ hφ0) hF0) key,
    hF.meromorphicTrailingCoeffAt_of_ne_zero_of_eq_nhdsNE hF0 hev, hder]

/-- The branch takes the value `exp (πi/n)` at `q_n`. -/
theorem sqrtNearRoot_self (n : ℕ) :
    sqrtNearRoot n (Complex.exp (2 * Real.pi * Complex.I / n)) = halfRoot n := by
  simp [sqrtNearRoot, halfRoot]

/-- The derivative of the branch at `q_n`. -/
theorem hasDerivAt_sqrtNearRoot (n : ℕ) :
    HasDerivAt (sqrtNearRoot n)
      (halfRoot n / (2 * Complex.exp (2 * Real.pi * Complex.I / n)))
      (Complex.exp (2 * Real.pi * Complex.I / n)) := by
  have h := ((hasDerivAt_id (Complex.exp (2 * Real.pi * Complex.I / n))).div_const
    (Complex.exp (2 * Real.pi * Complex.I / n))).cpow_const (c := (1 / 2 : ℂ))
    (by simp [Complex.slitPlane])
  refine (h.const_mul (halfRoot n)).congr_deriv ?_
  simp only [id_eq, div_self (Complex.exp_ne_zero _), Complex.one_cpow]
  ring

/-- The branch is analytic at `q_n`. -/
theorem analyticAt_sqrtNearRoot (n : ℕ) :
    AnalyticAt ℂ (sqrtNearRoot n) (Complex.exp (2 * Real.pi * Complex.I / n)) :=
  analyticAt_const.mul (AnalyticAt.cpow (analyticAt_id.div_const) analyticAt_const
    (by simp [Complex.slitPlane]))

/-- The derivative of the branch at `q_n` has absolute value `1/2`. -/
theorem norm_deriv_sqrtNearRoot (n : ℕ) :
    ‖deriv (sqrtNearRoot n) (Complex.exp (2 * Real.pi * Complex.I / n))‖ = 2⁻¹ := by
  have h1 : ‖halfRoot n‖ = 1 := by
    rw [← pow_one (halfRoot n), halfRoot_pow, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (2 * Real.pi * Complex.I / n)‖ = 1 := by
    rw [show (2 * Real.pi * Complex.I / n : ℂ) = ((2 * Real.pi / n : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  rw [(hasDerivAt_sqrtNearRoot n).deriv, norm_div, norm_mul, h1, h2, Complex.norm_ofNat]
  norm_num

/-- A function meromorphic at `exp (πi/n)` is meromorphic in `q` at `q_n`. -/
theorem meromorphicAt_comp_sqrtNearRoot {n : ℕ} {f : ℂ → ℂ} (hf : MeromorphicAt f (halfRoot n)) :
    MeromorphicAt (fun q => f (sqrtNearRoot n q))
      (Complex.exp (2 * Real.pi * Complex.I / n)) :=
  (show MeromorphicAt f (sqrtNearRoot n _) by rwa [sqrtNearRoot_self]).comp_analyticAt
    (analyticAt_sqrtNearRoot n)

/-- Near `q_n` and apart from it the branch is near `exp (πi/n)` and apart from it. -/
theorem tendsto_sqrtNearRoot (n : ℕ) :
    Tendsto (sqrtNearRoot n) (𝓝[≠] Complex.exp (2 * Real.pi * Complex.I / n))
      (𝓝[≠] halfRoot n) := by
  rw [← sqrtNearRoot_self n]
  refine (analyticAt_sqrtNearRoot n).map_nhdsNE ?_
  have hd : deriv (sqrtNearRoot n) (Complex.exp (2 * Real.pi * Complex.I / n)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_deriv_sqrtNearRoot]
    norm_num
  rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top,
    (analyticAt_sqrtNearRoot n).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd]
  simp

/-- **From `t` to `q`**: for a function of order `k` at `exp (πi/n)` the lowest coefficient in
`q - q_n` is `2^(-k)` times that in `t - exp (πi/n)` in absolute value. -/
theorem norm_trailingCoeff_sqrtNearRoot {n : ℕ} {f : ℂ → ℂ} (hf : MeromorphicAt f (halfRoot n)) :
    ‖meromorphicTrailingCoeffAt (fun q => f (sqrtNearRoot n q))
        (Complex.exp (2 * Real.pi * Complex.I / n))‖ =
      (2⁻¹ : ℝ) ^ (meromorphicOrderAt f (halfRoot n)).untop₀ *
        ‖meromorphicTrailingCoeffAt f (halfRoot n)‖ := by
  have hd : deriv (sqrtNearRoot n) (Complex.exp (2 * Real.pi * Complex.I / n)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_deriv_sqrtNearRoot]
    norm_num
  rw [meromorphicTrailingCoeffAt_fun_comp (by rwa [sqrtNearRoot_self])
    (analyticAt_sqrtNearRoot n) hd, sqrtNearRoot_self, norm_mul, norm_zpow,
    norm_deriv_sqrtNearRoot]

/-! ### The factors of the symbol -/

/-- The alternating sum `S(b)` of the doubled colours in the symbol of `b`, a function of `t`. -/
def racahSumFunction (b : Fin 6 → ℚ) (t : ℂ) : ℂ :=
  if h : t = 0 then 0
  else racahSum (balancedFactorial (Units.mk0 t h)) ⌊2 * b 0⌋₊ ⌊2 * b 1⌋₊ ⌊2 * b 2⌋₊ ⌊2 * b 3⌋₊
    ⌊2 * b 4⌋₊ ⌊2 * b 5⌋₊

/-- The square `Δ(b₀, b₁, b₂)²` of the triangle coefficient of three half-integers, as a function
of `t = q^{1/2}`: a quotient of products of quantum factorials. -/
def triangleSqFunction (b₀ b₁ b₂ : ℚ) (t : ℂ) : ℂ :=
  if h : t = 0 then 0 else spinTriangleCoefficient (Units.mk0 t h) b₀ b₁ b₂ ^ 2

/-- Away from `0` a quantum factorial is meromorphic in the parameter. -/
theorem meromorphicAt_balancedFactorial {x : ℂ} (k : ℕ) :
    MeromorphicAt (fun t => if h : t = 0 then 0 else balancedFactorial (Units.mk0 t h) k) x := by
  have hev : (fun t => if h : t = 0 then 0 else balancedFactorial (Units.mk0 t h) k)
      =ᶠ[𝓝[≠] x] fun t => ∏ j ∈ range k, (t ^ (j + 1) - (t ^ (j + 1))⁻¹) / (t - t⁻¹) := by
    filter_upwards [nhdsNE_le_cofinite x ((Set.toFinite {0, 1, -1}).compl_mem_cofinite)]
      with t ht
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    obtain ⟨h0, h1, h2⟩ := ht
    have hne : t - t⁻¹ ≠ 0 := fun h => by
      have : (t - 1) * (t + 1) = 0 := by
        field_simp at h
        linear_combination h
      rcases mul_eq_zero.1 this with h' | h'
      · exact h1 (sub_eq_zero.1 h')
      · exact h2 (eq_neg_of_add_eq_zero_left h')
    rw [dif_neg h0, balancedFactorial_mk0_eq h0 hne]
    rfl
  rw [MeromorphicAt.meromorphicAt_congr hev]
  fun_prop

/-- Racah's sum is meromorphic in the parameter. -/
theorem meromorphicAt_racahSumFunction (b : Fin 6 → ℚ) {x : ℂ} :
    MeromorphicAt (racahSumFunction b) x := by
  set P : ℕ → ℂ → ℂ := fun k t => if h : t = 0 then 0 else balancedFactorial (Units.mk0 t h) k
  have hP : ∀ k, MeromorphicAt (P k) x := fun k => meromorphicAt_balancedFactorial k
  have hev : racahSumFunction b =ᶠ[𝓝[≠] x] fun t => racahSum (fun k => P k t)
      ⌊2 * b 0⌋₊ ⌊2 * b 1⌋₊ ⌊2 * b 2⌋₊ ⌊2 * b 3⌋₊ ⌊2 * b 4⌋₊ ⌊2 * b 5⌋₊ := by
    filter_upwards [nhdsNE_le_cofinite x ((Set.toFinite {0}).compl_mem_cofinite)] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [racahSumFunction, P, dif_neg ht]
  rw [MeromorphicAt.meromorphicAt_congr hev]
  simp only [racahSum]
  fun_prop

/-- The square of a triangle coefficient is meromorphic in the parameter. -/
theorem meromorphicAt_triangleSqFunction (b₀ b₁ b₂ : ℚ) {x : ℂ} :
    MeromorphicAt (triangleSqFunction b₀ b₁ b₂) x := by
  set P : ℕ → ℂ → ℂ := fun k t => if h : t = 0 then 0 else balancedFactorial (Units.mk0 t h) k
  have hP : ∀ k, MeromorphicAt (P k) x := fun k => meromorphicAt_balancedFactorial k
  have hev : triangleSqFunction b₀ b₁ b₂ =ᶠ[𝓝[≠] x] fun t => P ⌊b₀ + b₁ - b₂⌋₊ t *
      P ⌊b₀ + b₂ - b₁⌋₊ t * P ⌊b₁ + b₂ - b₀⌋₊ t / P (⌊b₀ + b₁ + b₂⌋₊ + 1) t := by
    filter_upwards [nhdsNE_le_cofinite x ((Set.toFinite {0}).compl_mem_cofinite)] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    simp only [triangleSqFunction, P, dif_neg ht, spinTriangleCoefficient, cpow_half_sq]
  rw [MeromorphicAt.meromorphicAt_congr hev]
  fun_prop

/-- The square of the symbol: a sign times the square of the sum times the four squares of the
triangle coefficients. -/
theorem racahFunction_sq {b : Fin 6 → ℚ} (hb : IsAdmissibleSpinTuple b) {t : ℂ} (ht : t ≠ 0) :
    racahFunction b t ^ 2 =
    (Complex.I ^ (-⌊2 * (b 0 + b 1 + b 2 + b 3 + b 4 + b 5)⌋)) ^ 2 *
      (racahSumFunction b t ^ 2 * (triangleSqFunction (b 0) (b 1) (b 2) t *
        triangleSqFunction (b 0) (b 4) (b 5) t * triangleSqFunction (b 3) (b 1) (b 5) t *
        triangleSqFunction (b 3) (b 4) (b 2) t)) := by
  simp only [racahFunction, racahSumFunction, triangleSqFunction, dif_neg ht,
    dif_pos (And.intro ht hb), spinSixJSymbol, sixJSymbol]
  ring

/-- **`|ev_n|` of the symbol** is `|c_n(S)| ∏ |c_n(Δ²)|^{1/2}`, with `c_n` the lowest coefficient
in `q - q_n`. -/
theorem sixJLeadingAbs_eq (n : ℕ) {b : Fin 6 → ℚ} (hb : IsAdmissibleSpinTuple b) :
    sixJLeadingAbs n b =
    let c : (ℂ → ℂ) → ℝ := fun f => ‖meromorphicTrailingCoeffAt (fun q => f (sqrtNearRoot n q))
      (Complex.exp (2 * Real.pi * Complex.I / n))‖
    c (racahSumFunction b) * (√(c (triangleSqFunction (b 0) (b 1) (b 2))) *
      √(c (triangleSqFunction (b 0) (b 4) (b 5))) *
      √(c (triangleSqFunction (b 3) (b 1) (b 5))) *
      √(c (triangleSqFunction (b 3) (b 4) (b 2)))) := by
  dsimp only
  set σ : ℂ := (Complex.I ^ (-⌊2 * (b 0 + b 1 + b 2 + b 3 + b 4 + b 5)⌋)) ^ 2
  set s := sqrtNearRoot n with hs
  have hS := meromorphicAt_comp_sqrtNearRoot
    (meromorphicAt_racahSumFunction b (x := halfRoot n))
  have hT : ∀ i j k, MeromorphicAt (fun q => triangleSqFunction (b i) (b j) (b k) (s q))
      (Complex.exp (2 * Real.pi * Complex.I / n)) :=
    fun i j k => meromorphicAt_comp_sqrtNearRoot (meromorphicAt_triangleSqFunction _ _ _)
  have hev : (fun q => racahFunction b (s q) ^ 2)
      =ᶠ[𝓝[≠] Complex.exp (2 * Real.pi * Complex.I / n)] fun q =>
      σ * (racahSumFunction b (s q) ^ 2 * (triangleSqFunction (b 0) (b 1) (b 2) (s q) *
        triangleSqFunction (b 0) (b 4) (b 5) (s q) * triangleSqFunction (b 3) (b 1) (b 5) (s q) *
        triangleSqFunction (b 3) (b 4) (b 2) (s q))) := by
    filter_upwards [(tendsto_sqrtNearRoot n).eventually
      (nhdsNE_le_cofinite _ ((Set.toFinite {0}).compl_mem_cofinite))] with q hq
    exact racahFunction_sq hb hq
  rw [sixJLeadingAbs, meromorphicTrailingCoeffAt_congr_nhdsNE hev,
    (MeromorphicAt.const σ _).meromorphicTrailingCoeffAt_fun_mul ((hS.fun_pow 2).fun_mul
      ((((hT 0 1 2).fun_mul (hT 0 4 5)).fun_mul (hT 3 1 5)).fun_mul (hT 3 4 2))),
    (hS.fun_pow 2).meromorphicTrailingCoeffAt_fun_mul
      ((((hT 0 1 2).fun_mul (hT 0 4 5)).fun_mul (hT 3 1 5)).fun_mul (hT 3 4 2)),
    (((hT 0 1 2).fun_mul (hT 0 4 5)).fun_mul (hT 3 1 5)).meromorphicTrailingCoeffAt_fun_mul
      (hT 3 4 2),
    ((hT 0 1 2).fun_mul (hT 0 4 5)).meromorphicTrailingCoeffAt_fun_mul (hT 3 1 5),
    (hT 0 1 2).meromorphicTrailingCoeffAt_fun_mul (hT 0 4 5),
    hS.meromorphicTrailingCoeffAt_fun_pow, meromorphicTrailingCoeffAt_const]
  simp only [norm_mul, norm_pow, norm_zpow, Complex.norm_I, one_zpow, one_pow, one_mul, σ, hs]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (norm_nonneg _)]

/-- With a simple zero of the sum and simple poles of the four `Δ²`, as in the hyperbolic range,
`|ev_n|` is twice the product of the coefficients in `t`. -/
theorem sixJLeadingAbs_eq_two_mul {n : ℕ} {b : Fin 6 → ℚ} (hb : IsAdmissibleSpinTuple b)
    (hS : meromorphicOrderAt (racahSumFunction b) (halfRoot n) = 1)
    (h₁ : meromorphicOrderAt (triangleSqFunction (b 0) (b 1) (b 2)) (halfRoot n) = -1)
    (h₂ : meromorphicOrderAt (triangleSqFunction (b 0) (b 4) (b 5)) (halfRoot n) = -1)
    (h₃ : meromorphicOrderAt (triangleSqFunction (b 3) (b 1) (b 5)) (halfRoot n) = -1)
    (h₄ : meromorphicOrderAt (triangleSqFunction (b 3) (b 4) (b 2)) (halfRoot n) = -1) :
    sixJLeadingAbs n b = 2 * (‖meromorphicTrailingCoeffAt (racahSumFunction b) (halfRoot n)‖ *
      (√‖meromorphicTrailingCoeffAt (triangleSqFunction (b 0) (b 1) (b 2)) (halfRoot n)‖ *
      √‖meromorphicTrailingCoeffAt (triangleSqFunction (b 0) (b 4) (b 5)) (halfRoot n)‖ *
      √‖meromorphicTrailingCoeffAt (triangleSqFunction (b 3) (b 1) (b 5)) (halfRoot n)‖ *
      √‖meromorphicTrailingCoeffAt (triangleSqFunction (b 3) (b 4) (b 2)) (halfRoot n)‖)) := by
  rw [sixJLeadingAbs_eq n hb]
  simp only [norm_trailingCoeff_sqrtNearRoot (meromorphicAt_racahSumFunction b),
    norm_trailingCoeff_sqrtNearRoot (meromorphicAt_triangleSqFunction _ _ _), hS, h₁, h₂, h₃, h₄]
  have h : √(2 : ℝ) ^ 4 = 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [Real.sqrt_mul]
  linear_combination (‖meromorphicTrailingCoeffAt (racahSumFunction b) (halfRoot n)‖ *
      (√‖meromorphicTrailingCoeffAt (triangleSqFunction (b 0) (b 1) (b 2)) (halfRoot n)‖ *
      √‖meromorphicTrailingCoeffAt (triangleSqFunction (b 0) (b 4) (b 5)) (halfRoot n)‖ *
      √‖meromorphicTrailingCoeffAt (triangleSqFunction (b 3) (b 1) (b 5)) (halfRoot n)‖ *
      √‖meromorphicTrailingCoeffAt (triangleSqFunction (b 3) (b 4) (b 2)) (halfRoot n)‖) / 2) * h

end QuantumGroup

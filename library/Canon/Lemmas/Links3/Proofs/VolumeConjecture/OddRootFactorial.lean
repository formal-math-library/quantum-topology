import Canon.Lemmas.VolumeConjecture.OddRootFactorial
import Canon.QuantumGroup.CurlyFactorial

/-!
# The logarithm of the quantum factorial at a root of unity

The proofs on the growth of quantum `6j`-symbols use the sum `oddRootLogFactorial r n` of the
numbers `log |2 sin (2πk/r)|` for `k = 1, …, n`.  It is the logarithm of the absolute value of the
quantum factorial `{n}!` at `e^{2πi/r}` as long as this factorial is not zero, and so for all `n`
below an odd level `r`.

## Main results

* `Published3.Links.norm_curlyFactorial`: the absolute value of `{n}!` is a product of sines.
* `Published3.Links.oddRootLogFactorial_eq_log`: the sum is the logarithm of `|{n}!|`.
* `Published3.Links.curlyFactorial_ne_zero`: the factorial does not vanish below an odd level.
-/

open Finset QuantumGroup Real VolumeConjecture

namespace Published3.Links

/-- The absolute value of `{n}!` is the product of the numbers `|2 sin (2πk/r)|`. -/
theorem norm_curlyFactorial (r n : ℕ) :
    ‖curlyFactorial r n‖ = ∏ i ∈ range n, |2 * sin (((i : ℝ) + 1) * (2 * π / r))| := by
  induction n with
  | zero => simp [curlyFactorial]
  | succ n ih =>
    have h : Complex.exp (2 * π * Complex.I / r) ^ (n + 1) -
        (Complex.exp (2 * π * Complex.I / r) ^ (n + 1))⁻¹ =
          ((2 * sin (((n : ℝ) + 1) * (2 * π / r)) : ℝ) : ℂ) * Complex.I := by
      have e : ((n + 1 : ℕ) : ℂ) * (2 * π * Complex.I / r) = (n + 1) * (2 * π / r) * Complex.I := by
        push_cast
        ring
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, e]
      push_cast
      rw [Complex.two_sin, mul_assoc _ Complex.I, Complex.I_mul_I, neg_mul]
      ring
    rw [prod_range_succ, ← ih, curlyFactorial, prod_Icc_succ_top (by omega), norm_mul, h, norm_mul,
      Complex.norm_I, mul_one, Complex.norm_real, norm_eq_abs, curlyFactorial]

/-- **The logarithm of `|{n}!|`**: for all `r` and `n` with `{n}! ≠ 0` it is the sum of the
logarithms. -/
theorem oddRootLogFactorial_eq_log {r n : ℕ} (h : curlyFactorial r n ≠ 0) :
    oddRootLogFactorial r n = log ‖curlyFactorial r n‖ := by
  rw [← norm_ne_zero_iff, norm_curlyFactorial, prod_ne_zero_iff] at h
  rw [norm_curlyFactorial, log_prod h, oddRootLogFactorial]

/-- Below an odd level `r` the factorial `{n}!` is not zero. -/
theorem curlyFactorial_ne_zero {r n : ℕ} (hr : Odd r) (hn : n < r) : curlyFactorial r n ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_curlyFactorial, prod_ne_zero_iff]
  intro i hi
  rw [mem_range] at hi
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.pos.ne'
  rw [abs_ne_zero, mul_ne_zero_iff]
  refine ⟨two_ne_zero, fun h => ?_⟩
  obtain ⟨m, hm⟩ := sin_eq_zero_iff.1 h
  have h1 : (m : ℝ) * r = 2 * (i + 1) := by
    field_simp at hm
    linarith
  have h2 : (r : ℤ) ∣ 2 * ((i + 1 : ℕ) : ℤ) := Dvd.intro_left m (by exact_mod_cast h1)
  have h3 : r ∣ 2 * (i + 1) := by exact_mod_cast h2
  have h4 := Nat.le_of_dvd i.succ_pos ((Nat.coprime_two_right.2 hr).dvd_of_dvd_mul_left h3)
  omega

end Published3.Links

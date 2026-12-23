/-
Powers of `q` in the coupling and the sine of the multiple-cover formula.
-/
import Canon.AlgebraicGeometry.GromovWitten.GopakumarVafa
import Canon.Homfly.TorusKnotExpansion

/-!
# Powers of `q` and the sine of half the coupling

`Homfly.TorusKnot.qPow a` is the series `exp (a g)`, and `GromovWitten.twoSinHalf k` is the series
`2 sin (k λ / 2)`.  With `g = i λ` the difference `q^(k/2) - q^(-k/2)`, which stands below a cell
of hook length `k` in the quantum dimension, is `i` times the sine.

## Main results

* `SharedLemmasB.CouplingPowers.coeff_hook`: the difference of two powers of `q` for `g = i λ`.
* `SharedLemmasB.CouplingPowers.map_twoSinHalf`: the sine as a combination of two powers of `q`.
-/

open Homfly.TorusKnot GromovWitten

namespace SharedLemmasB.CouplingPowers

/-- The coefficients of the series `exp (a g)`. -/
theorem coeff_qPow (a : ℂ) (n : ℕ) : (qPow a).coeff n = a ^ n / n.factorial := by
  rw [qPow, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp, map_div₀, map_one, map_natCast, mul_one_div]

/-- The coefficients of the series `2 sin (k λ / 2)`. -/
theorem coeff_twoSinHalf (k n : ℕ) :
    (twoSinHalf k).coeff n =
      if Even n then 0 else 2 * ((k : ℚ) / 2) ^ n * ((-1) ^ (n / 2) / n.factorial) := by
  rw [twoSinHalf, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_rescale, PowerSeries.sin, PowerSeries.coeff_mk]
  split_ifs
  · rw [mul_zero, mul_zero]
  · rw [Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]

/-- The coefficient of `λ^n` in `q^(k/2) - q^(-k/2)`, where `q = exp (i λ)`, is `i` times the
coefficient in `2 sin (k λ / 2)`. -/
theorem coeff_hook (k n : ℕ) :
    Complex.I ^ n * (qPow ((k : ℂ) / 2) - qPow (-((k : ℂ) / 2))).coeff n =
      Complex.I * ((twoSinHalf k).coeff n : ℂ) := by
  rw [HahnSeries.coeff_sub, coeff_qPow, coeff_qPow, coeff_twoSinHalf]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [if_pos (even_two_mul m), (even_two_mul m).neg_pow, sub_self, mul_zero, Rat.cast_zero,
      mul_zero]
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one m)),
      (odd_two_mul_add_one m).neg_pow, show (2 * m + 1) / 2 = m by omega, pow_succ Complex.I,
      pow_mul, Complex.I_sq]
    push_cast
    ring

/-- Over the complex numbers `2 sin (k x / 2)` is `-i (exp (i k x / 2) - exp (-i k x / 2))`. -/
theorem map_twoSinHalf (k : ℕ) :
    (twoSinHalf k).map (algebraMap ℚ ℂ) =
      HahnSeries.C (-Complex.I) *
        (qPow (Complex.I * k / 2) - qPow (-(Complex.I * k / 2))) := by
  ext z
  rw [HahnSeries.map_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, HahnSeries.coeff_sub,
    smul_eq_mul]
  obtain ⟨n, rfl⟩ | hz := em (∃ n : ℕ, z = n)
  · have h := coeff_hook k n
    rw [HahnSeries.coeff_sub, coeff_qPow, coeff_qPow] at h
    rw [coeff_qPow, coeff_qPow, eq_ratCast]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have e1 : (Complex.I * k / 2) ^ n = Complex.I ^ n * ((k : ℂ) / 2) ^ n := by
      rw [mul_div_assoc, mul_pow]
    have e2 : (-(Complex.I * k / 2)) ^ n = Complex.I ^ n * (-((k : ℂ) / 2)) ^ n := by
      rw [← mul_pow, mul_neg, mul_div_assoc]
    rw [e1, e2]
    linear_combination Complex.I * h + ((twoSinHalf k).coeff (n : ℤ) : ℂ) * hI
  · have h0 : ∀ (R : Type) [CommRing R] (f : PowerSeries R),
        (HahnSeries.ofPowerSeries ℤ R f).coeff z = 0 := fun R _ f => by
      rw [HahnSeries.ofPowerSeries_apply]
      exact HahnSeries.embDomain_of_notMem_range fun ⟨n, hn⟩ => hz ⟨n, hn.symm⟩
    rw [twoSinHalf, qPow, qPow, h0, h0, h0, map_zero, sub_zero, mul_zero]

end SharedLemmasB.CouplingPowers

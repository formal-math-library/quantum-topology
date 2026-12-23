import Canon.Lemmas.Links3.Proofs.NumberTheory.HabiroRing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Growth
import Canon.Published3.VolumeConjecture.FiveTwo
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Dilogarithm.Classical

/-!
# Kashaev's sum for the knot `5₂` and its potential

The proof of the volume conjecture for the knot `5₂` estimates a double sum at the root of unity
`exp (2πi / N)`, which is the official sum for the knot. Its potential is written in logarithmic
coordinates and with the classical limit of Faddeev's quantum dilogarithm. On the domain on which
the proof works it is the official potential function, up to the factor `i / 2π` and an added
constant.

## Main results

* `Published3.Links.FiveTwo.kashaevSum_eq`
* `Published3.Links.FiveTwo.potential_eq`
-/

namespace Published3.Links.FiveTwo

open Complex
open scoped Real

/-- **Kashaev's sum for `5₂`** in the proof is the official sum at `exp (2πi / N)`. -/
theorem kashaevSum_eq (N : ℕ) :
    Canon.FiveTwo.kashaevSum N = fiveTwoSum (exp (2 * π * I / N)) N := by
  have hc : (starRingEnd ℂ) (exp (2 * π * I / N)) = (exp (2 * π * I / N))⁻¹ := by
    rw [← exp_conj, ← exp_neg]
    congr 1
    simp [neg_div, map_ofNat]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [Canon.FiveTwo.summand, Canon.QuantumDilog.root, qPochhammer_eq_qPochhammerSelf,
    qPochhammer_eq_qPochhammerSelf, ← hc]
  simp [qPochhammerSelf]

/-- **The two potentials of `5₂`**: for `0 < Re t ≤ 1/2 < Re u < 1` the potential of the proof at
`(t, u)` is `i / 2π` times the official one at `(exp (2πi u), exp (2πi t))`, up to a constant. -/
theorem potential_eq {t u : ℂ} (ht : 0 < t.re) (ht' : t.re ≤ 1 / 2) (hu : 1 / 2 < u.re)
    (hu' : u.re < 1) : Canon.FiveTwo.potential t u =
      I / (2 * π) * (fiveTwoPotential (exp (2 * π * I * u)) (exp (2 * π * I * t)) +
        3 * π ^ 2 / 4) := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hp := Real.pi_pos
  have h1 := VolumeConjecture.Expansion.two_pi_I_mul_dilog (t := u) (by linarith) hu'
  have h2 := VolumeConjecture.Expansion.two_pi_I_mul_dilog (t := 1 - t) (by simp; linarith)
    (by simpa using ht)
  have e2 : exp (2 * π * I * (1 - t)) = 1 / exp (2 * π * I * t) := by
    rw [one_div, ← exp_neg, mul_one_sub, sub_eq_add_neg, exp_add, exp_two_pi_mul_I, one_mul]
  have l1 : log (exp (2 * π * I * t)) = 2 * π * I * t :=
    log_exp (by simp; nlinarith) (by simp; nlinarith)
  have l2 : log (exp (2 * π * I * u)) = 2 * π * I * (u - 1) := by
    rw [← log_exp (x := 2 * π * I * (u - 1)) (by simp; nlinarith) (by simp; nlinarith), mul_sub_one,
      exp_sub, exp_two_pi_mul_I, div_one]
  rw [Canon.FiveTwo.potential, fiveTwoPotential, l1, l2, ← e2, ← h1, ← h2,
    VolumeConjecture.Expansion.dilog_half]
  field_simp
  linear_combination (-768 * Canon.QuantumDilog.dilog u - 384 * Canon.QuantumDilog.dilog (1 - t) -
    768 * π * I * t * (u - 1)) * I_sq

end Published3.Links.FiveTwo

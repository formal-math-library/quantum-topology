import Canon.Lemmas.QuantumGroup.QuantumWeyl.Coproduct.Intertwining
import Canon.Lemmas.QuantumSl2.ThetaConvolution
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# The coefficients of the quasi R-matrix over a field and over power series

`Crystal.thetaCoeff v m` is an element of a field that contains the parameter `v`, and the official
`QuantumSl2.thetaCoeff m` is a power series in `h`, the case `v = exp (h / 2)`.  Every homomorphism
from the power series to a field maps the second coefficient to the first one at the image of `v`.
But no such homomorphism to the rational functions in `s` has `v ↦ s ^ (4 d)`, the parameters of the
coproduct formula of the quantum Weyl group, so that formula does not follow from the power series.

## Main results

* `SharedLemmas.map_thetaCoeff`: where the two coefficients agree.
* `SharedLemmas.map_vUnit_ne_pow`: the parameters of the coproduct formula are not reached.
-/

open PowerSeries QuantumSl2

namespace SharedLemmas

variable {K : Type*} [Field K]

/-- A homomorphism `φ` from the power series to a field maps the official coefficient to the
coefficient over the field at the parameter `φ v`. -/
theorem map_thetaCoeff (φ : ℚ⟦X⟧ →+* K) (m : ℕ) :
    φ (QuantumSl2.thetaCoeff m) = Crystal.thetaCoeff (Units.map (φ : ℚ⟦X⟧ →* K) vUnit) m := by
  have hinv : φ (balancedFactorial vUnit m)⁻¹ = (φ (balancedFactorial vUnit m))⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← map_mul, balancedFactorial_mul_inv, map_one])
  have hfac : φ (balancedFactorial vUnit m) =
      QuantumGroup.qFactorial (Units.map (φ : ℚ⟦X⟧ →* K) vUnit) m :=
    QuantumGroup.map_qFactorial vUnit φ m
  rw [QuantumSl2.thetaCoeff, map_mul, map_mul, map_pow, hinv, hfac, vDiff_eq_sub, map_sub,
    Crystal.thetaCoeff, ← map_inv, ← map_pow]
  rfl

/-- The series `exp (h / 2)` has an `n`-th root for every `n ≠ 0`. -/
theorem exists_pow_eq_vUnit {n : ℕ} (hn : n ≠ 0) : ∃ w : ℚ⟦X⟧, w ^ n = vUnit := by
  refine ⟨rescale (1 / (2 * n) : ℚ) (exp ℚ), ?_⟩
  rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, vUnit]
  congr 2
  field_simp

/-- No homomorphism from the power series to the rational functions in `s` maps `exp (h / 2)` to a
positive power of `s`. -/
theorem map_vUnit_ne_pow (φ : ℚ⟦X⟧ →+* RatFunc K) {d : ℕ} (hd : 0 < d) :
    φ (vUnit : ℚ⟦X⟧) ≠ RatFunc.X ^ d := by
  obtain ⟨w, hw⟩ := exists_pow_eq_vUnit (n := d + 1) d.succ_ne_zero
  intro h
  rw [← hw, map_pow] at h
  have h0 : φ w ≠ 0 := by
    rintro h0
    rw [h0, zero_pow d.succ_ne_zero] at h
    exact pow_ne_zero d RatFunc.X_ne_zero h.symm
  have hdeg (x : RatFunc K) (hx : x ≠ 0) (n : ℕ) : (x ^ n).intDegree = n * x.intDegree := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n hx) hx, ih]
      push_cast
      ring
  have h' := congrArg RatFunc.intDegree h
  rw [hdeg _ h0, hdeg _ RatFunc.X_ne_zero, RatFunc.intDegree_X, mul_one] at h'
  have hdvd : ((d + 1 : ℕ) : ℤ) ∣ (d : ℤ) := ⟨_, h'.symm⟩
  exact absurd (Nat.le_of_dvd hd (by exact_mod_cast hdvd)) (by omega)

end SharedLemmas

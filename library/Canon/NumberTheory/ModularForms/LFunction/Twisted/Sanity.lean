import Canon.NumberTheory.ModularForms.LFunction.Twisted

open Complex MeasureTheory Set
open UpperHalfPlane hiding I
open scoped Real LSeries.notation

namespace LSeries.Sanity

/-- The Gamma function takes the value `1` at `s = 1`.
Catalogue: nt-def-gamma-function. -/
theorem gamma_one : Complex.Gamma 1 = 1 :=
  Complex.Gamma_one

/-- For `0 < re s` the Gamma function is the source's integral `∫_0^∞ e^{-x} x^{s-1} dx`.
Catalogue: nt-def-gamma-function. -/
theorem gamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    Gamma s = ∫ x in Ioi (0 : ℝ), (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [Gamma_eq_integral hs, GammaIntegral]

/-- Degenerate case: at the poles `s = -n` Mathlib's Gamma takes the junk value `0`.
Catalogue: nt-def-gamma-function. -/
theorem gamma_neg_nat (n : ℕ) : Gamma (-(n : ℂ)) = 0 :=
  Gamma_neg_nat_eq_zero n

open Filter Topology in
/-- The pole at `s = 0` is simple with residue `1`: `s Γ(s) → 1` as `s → 0`, `s ≠ 0`.
Catalogue: nt-def-gamma-function. -/
theorem tendsto_mul_gamma_nhds_zero : Tendsto (fun s : ℂ ↦ s * Gamma s) (𝓝[≠] 0) (𝓝 1) :=
  tendsto_self_mul_Gamma_nhds_zero

/-- The exponential series of `δ` (the sequence `1, 0, 0, …`) is `e^{-x}`.
Catalogue: nt-def-mellin-transform-2. -/
theorem expSeries_delta (x : ℝ) : expSeries δ x = (Real.exp (-x) : ℂ) := by
  rw [expSeries, tsum_eq_single 1]
  · simp [LSeries.delta]
  · intro n hn
    simp [LSeries.delta, hn]

/-- The exponential series ignores `a 0`: for the sequence supported at `0` it vanishes.
Catalogue: nt-def-mellin-transform-2. -/
theorem expSeries_zero_support (x : ℝ) :
    expSeries (fun n ↦ if n = 0 then 1 else 0) x = 0 := by
  rw [expSeries]
  convert tsum_zero with n
  split_ifs <;> simp_all

/-- The Mellin transform of the exponential series of `δ` is `Γ(s) φ(s)` with `φ = L(δ) = 1`,
for `0 < re s`: the source's Theorem 9.2 in its simplest instance.
Catalogue: nt-def-mellin-transform-2. -/
theorem mellin_expSeries_delta {s : ℂ} (hs : 0 < s.re) :
    mellin (expSeries δ) s = Gamma s * LSeries δ s := by
  rw [LSeries_delta, Pi.one_apply, mul_one, Gamma_eq_integral hs, GammaIntegral, mellin]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
  rw [expSeries_delta, smul_eq_mul, mul_comm]

/-- The Fourier series of `δ` is `q = e^{2πiz}`.
Catalogue: nt-con-completed-l-function. -/
theorem qSeries_delta (z : ℍ) : qSeries δ z = cexp (2 * π * I * z) := by
  rw [qSeries, tsum_eq_single 1]
  · simp [LSeries.delta]
  · intro n hn
    simp [LSeries.delta, hn]

/-- On the imaginary axis the Fourier series is the exponential series at `2πy`:
`f(iy) = Σ aₙ e^{-2πny}`.
Catalogue: nt-con-completed-l-function. -/
theorem qSeries_I_mul (a : ℕ → ℂ) {y : ℝ} (hy : 0 < y) :
    qSeries a (UpperHalfPlane.mk (I * y) (by simpa using hy)) = expSeries a (2 * π * y) := by
  rw [qSeries, expSeries]
  congr 1 with n
  split_ifs
  · rfl
  · rw [coe_mk, ofReal_exp]
    congr 2
    push_cast
    ring_nf
    rw [I_sq]
    ring

/-- The completed L-function of `δ` at `s = 1` is `(2π)^{-1} Γ(1) = 1/2π`.
Catalogue: nt-con-completed-l-function. -/
theorem completed_delta_one : completed δ 1 = 1 / (2 * π) := by
  rw [completed, LSeries_delta, Pi.one_apply, Gamma_one, cpow_neg_one]
  simp

/-- The completed L-function is `Γ_ℂ(s) L(s) / 2` for Mathlib's `Gammaℂ s = 2 (2π)^{-s} Γ(s)`.
Catalogue: nt-con-completed-l-function. -/
theorem completed_eq_Gammaℂ (a : ℕ → ℂ) (s : ℂ) :
    completed a s = Gammaℂ s / 2 * LSeries a s := by
  rw [completed, Gammaℂ]
  ring

/-- Degenerate case: the Fourier series ignores `a 0`: for the sequence supported at `0` it
vanishes.
Catalogue: nt-con-completed-l-function. -/
theorem qSeries_zero_support (z : ℍ) : qSeries (fun n ↦ if n = 0 then 1 else 0) z = 0 := by
  rw [qSeries]
  convert tsum_zero with n
  split_ifs <;> simp_all

/-- Degenerate case: at the pole `s = 0` of `Γ` the completed L-function takes the junk value `0`
(Mathlib's `Γ(0) = 0`), whatever the sequence; it is not the continuation's value there.
Catalogue: nt-con-completed-l-function. -/
theorem completed_zero (a : ℕ → ℂ) : completed a 0 = 0 := by
  simp [completed]

/-- The completed twisted L-function is `m^s` times the completed L-function of the twisted
sequence `n ↦ aₙ χ(n)`.
Catalogue: nt-con-twisted-l-function. -/
theorem completedTwist_eq_cpow_mul_completed {m : ℕ} [NeZero m] (a : ℕ → ℂ)
    (χ : DirichletCharacter ℂ m) (s : ℂ) :
    completedTwist a χ s = (m : ℂ) ^ s * completed (fun n ↦ a n * χ n) s := by
  have h2π : (0 : ℝ) ≤ (2 * π)⁻¹ := by positivity
  have hdiv : (m : ℂ) / (2 * π) = ((m : ℝ) : ℂ) * (((2 * π)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  have harg : ((2 * π : ℝ) : ℂ).arg ≠ π := by
    rw [arg_ofReal_of_nonneg (by positivity)]
    exact Real.pi_ne_zero.symm
  rw [completedTwist, completed, hdiv, mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) h2π,
    ofReal_inv, inv_cpow _ _ harg, cpow_neg]
  push_cast
  ring

/-- Degenerate case: twisting by the trivial character mod `1` is no twist.
Catalogue: nt-con-twisted-l-function. -/
theorem completedTwist_one (a : ℕ → ℂ) (s : ℂ) :
    completedTwist a (1 : DirichletCharacter ℂ 1) s = completed a s := by
  have h : (fun n : ℕ ↦ a n * (1 : DirichletCharacter ℂ 1) n) = a := by
    funext n
    rw [MulChar.one_apply (isUnit_of_subsingleton _), mul_one]
  rw [completedTwist_eq_cpow_mul_completed, h, Nat.cast_one, one_cpow, one_mul]

/-- Non-instance: for a character mod `2`, the twisted completed L-function of the sequence
supported at `n = 2` vanishes, since `χ(2) = 0`.
Catalogue: nt-con-twisted-l-function. -/
theorem completedTwist_eq_zero_of_dvd (χ : DirichletCharacter ℂ 2) (s : ℂ) :
    completedTwist (fun n ↦ if n = 2 then 1 else 0) χ s = 0 := by
  have h : (fun n : ℕ ↦ (if n = 2 then (1 : ℂ) else 0) * χ n) = 0 := by
    funext n
    split_ifs with hn
    · subst hn
      have : Fact (1 < 2) := ⟨by norm_num⟩
      simp only [one_mul, Pi.zero_apply]
      exact MulChar.map_zero χ
    · simp
  rw [completedTwist, h, LSeries_zero, Pi.zero_apply, mul_zero]

end LSeries.Sanity

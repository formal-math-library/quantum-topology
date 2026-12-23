/-
The factors of the local five-term identity.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.FiveTerm.Integrals

/-!
# The factors of the local five-term identity

With `A = 1 - α₁`, `C = α₃`, `u = x₃ - x₂` and `k = x₀`, the weight of a positive tetrahedron is a
constant of modulus one times `phiDen b A C k u`, and that of a negative one times
`phiNum b A C k u`, the conjugate.

## Main results

* `QuantumTeichmuller.integral_pair_eq`, `QuantumTeichmuller.integral_triple_eq`:
  the two integrals with an arbitrary exponent of the required frequency.
-/

open MeasureTheory Complex StateIntegral
open scoped Real

noncomputable section

namespace QuantumTeichmuller

variable {b : ℝ}

/-- The exponent of a positive factor. -/
def denExp (b C k u : ℝ) : ℂ :=
  (2 * π * I * k + 2 * π * phiHalfWidth b * C) * u

/-- The exponent of a negative factor. -/
def numExp (b C k u : ℝ) : ℂ :=
  (-(2 * π * I * k) + 2 * π * phiHalfWidth b * C) * u

/-- A positive factor. -/
def phiDen (b A C k u : ℝ) : ℂ :=
  exp (denExp b C k u) / phiAt b u (-A)

/-- A negative factor. -/
def phiNum (b A C k u : ℝ) : ℂ :=
  exp (numExp b C k u) * phiAt b u A

/-- Conjugation exchanges the two factors. -/
theorem conj_phiDen (hb : 0 < b) {A : ℝ} (hA : |A| < 1) (C k u : ℝ) :
    starRingEnd ℂ (phiDen b A C k u) = phiNum b A C k u := by
  rw [phiDen, phiNum, map_div₀, conj_phiAt hb (by rwa [abs_neg]), neg_neg, div_inv_eq_mul,
    ← exp_conj]
  simp only [denExp, numExp, map_mul, map_add, conj_ofReal, conj_I, map_ofNat]
  ring_nf

/-- The beta integral with an exponent of the required frequency. -/
theorem integral_pair_eq (hb : 0 < b) : ∀ A A' C x y ν : ℝ,
      0 < A → A < 1 → 0 < A' → A' < 1 → 0 < C → C < A + A' →
      ∀ (S F : ℝ → ℂ) (P E : ℂ),
        (∀ t, S t = S 0 + (2 * π * I * ν + 2 * π * phiHalfWidth b * C) * t) →
        (∀ t, F t = exp (S t) * P * (phiAt b (t + x) A / phiAt b (t + y) (-A'))) →
        S 0 + (2 * π * I * phiHalfWidth b ^ 2 * C * (1 - A) - 2 * π * I * ν * x -
            2 * π * phiHalfWidth b * (ν * (1 - A) + C * x)) = E →
        ∫ t, F t = exp (I * (betaPhase b : ℝ)) * exp E * P *
          phiAt b (y - x - ν) (1 - A - A' + C) /
            (phiAt b (y - x) (1 - A - A') * phiAt b (-ν) (C - 1)) := by
  intro A A' C x y ν h1 h2 h3 h4 h5 h6 S F P E hS hF hE
  have e : ∀ t, F t = exp (S 0) * P * (phiAt b (t + x) A / phiAt b (t + y) (-A') *
      exp ((2 * π * I * ν + 2 * π * phiHalfWidth b * C) * t)) := fun t => by
    rw [hF, hS, exp_add]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul,
    integral_phiAt_pair hb h1 h2 h3 h4 h5 h6, ← hE, exp_add (S 0)]
  ring

/-- The balanced integral with an exponent of the required frequency. -/
theorem integral_triple_eq (hb : 0 < b) : ∀ A₁ A₂ A₃ x₁ x₂ y : ℝ,
      A₁ < 1 → A₂ < 1 → A₃ < 1 → 2 < A₁ + A₂ + A₃ →
      ∀ (S F : ℝ → ℂ) (P E : ℂ),
        (∀ s, S s = S 0 + 4 * π * phiHalfWidth b * s) →
        (∀ s, F s = exp (S s) * P *
          (phiAt b (s + x₁) A₁ * phiAt b (s + x₂) A₂ / phiAt b (s + y) (-A₃))) →
        S 0 + (π * I * (x₂ - x₁) ^ 2 - 2 * π * phiHalfWidth b * (x₂ - x₁) * (A₂ - A₁) -
            2 * π * phiHalfWidth b * (x₁ + x₂) +
            π * I * phiHalfWidth b ^ 2 * (3 - 2 * A₁ - 2 * A₂ - (A₂ - A₁) ^ 2)) = E →
        ∫ s, F s = exp (I * (-(π / 4) : ℝ)) * exp E * P /
          (phiAt b (y - x₁) (1 - A₃ - A₁) * phiAt b (y - x₂) (1 - A₃ - A₂)) := by
  intro A₁ A₂ A₃ x₁ x₂ y h1 h2 h3 h4 S F P E hS hF hE
  have e : ∀ s, F s = exp (S 0) * P * (phiAt b (s + x₁) A₁ * phiAt b (s + x₂) A₂ /
      phiAt b (s + y) (-A₃) * exp (4 * π * phiHalfWidth b * s)) := fun s => by
    rw [hF, hS, exp_add]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul,
    integral_phiAt_triple hb h1 h2 h3 h4, ← hE, exp_add (S 0)]
  ring

end QuantumTeichmuller

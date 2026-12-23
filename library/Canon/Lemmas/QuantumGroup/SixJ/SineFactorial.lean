/-
The Turaev-Viro symbols in the factorials of sines.
-/
import Canon.Lemmas.QuantumGroup.SixJ.TriangleAtRoot
import Canon.Published3.QuantumGroup.SineFactorial
import Canon.RepresentationTheory.QuantumGroup.SixJ.Racah

/-!
# The quantum 6j-symbol in sines

At `q = e^{2πi/r}`, `r` odd, Detcherry and Kalfagianni write the quantum `6j`-symbol in the
factorials of `{n} = 2 sin (2nπ/r)`, with a factor `{1}^{1/2}` in each triangle coefficient.  On
admissible colours `QuantumGroup.turaevViroSixJSymbol` is this formula.
-/

open Real Published3

namespace QuantumGroup

/-- The factorial in sines is the quantum factorial up to a power of `{1}`. -/
theorem sineFactorial_eq_zeta_pow_mul (r n : ℕ) : (sineFactorial r n : ℂ) =
    (turaevViroZeta r : ℂ) ^ n * balancedFactorial (turaevViroRoot r) n := by
  induction n with
  | zero => simp [sineFactorial, balancedFactorial]
  | succ n ih =>
    have h := turaevViroZeta_mul_balancedInt_eq_two_sin r (n + 1)
    have h' : balancedFactorial (turaevViroRoot r) (n + 1) =
        balancedFactorial (turaevViroRoot r) n * balancedInt (turaevViroRoot r) (n + 1) :=
      Finset.prod_range_succ ..
    rw [sineFactorial, Finset.prod_Icc_succ_top (by omega), ← sineFactorial, Complex.ofReal_mul, ih,
      h', pow_succ, mul_mul_mul_comm, h]
    push_cast
    ring_nf

/-- The triangle coefficient `Δ(a, b, c)` in the factorials of sines; the roots are principal. -/
noncomputable def sineFaceCoefficient (r a b c : ℕ) : ℂ :=
  ((2 * sin (2 * π / r) : ℝ) : ℂ) ^ (1 / 2 : ℂ) *
    ((sineFactorial r ((a + b - c) / 2) * sineFactorial r ((b + c - a) / 2) *
      sineFactorial r ((a + c - b) / 2) / sineFactorial r ((a + b + c) / 2 + 1) : ℝ) : ℂ) ^
        (1 / 2 : ℂ)

/-- **The quantum `6j`-symbol in sines.**  On admissible 6-tuples of colours the symbol at
`q = e^{2πi/r}` is `ζ_r⁻¹ i^λ`, with `ζ_r = 2 sin (2π/r)`, times the four coefficients `Δ` times the
alternating sum, all in the factorials `{n}!` of `{m} = 2 sin (2mπ/r)`. -/
theorem turaevViroSixJSymbol_eq_sineFactorial {r : ℕ} (hr : 3 ≤ r) {a₁ a₂ a₃ a₄ a₅ a₆ : ℕ}
    (h₁ : Even (a₁ + a₂ + a₃) ∧ a₃ ≤ a₁ + a₂ ∧ a₁ ≤ a₂ + a₃ ∧ a₂ ≤ a₁ + a₃)
    (h₂ : Even (a₂ + a₄ + a₆) ∧ a₆ ≤ a₂ + a₄ ∧ a₂ ≤ a₄ + a₆ ∧ a₄ ≤ a₂ + a₆)
    (h₃ : Even (a₁ + a₅ + a₆) ∧ a₆ ≤ a₁ + a₅ ∧ a₁ ≤ a₅ + a₆ ∧ a₅ ≤ a₁ + a₆)
    (h₄ : Even (a₃ + a₄ + a₅) ∧ a₅ ≤ a₃ + a₄ ∧ a₃ ≤ a₄ + a₅ ∧ a₄ ≤ a₃ + a₅) :
    turaevViroSixJSymbol r a₁ a₂ a₃ a₄ a₅ a₆ =
      ((2 * sin (2 * π / r) : ℝ) : ℂ)⁻¹ * Complex.I ^ (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) *
        (sineFaceCoefficient r a₁ a₂ a₃ * sineFaceCoefficient r a₂ a₄ a₆ *
          sineFaceCoefficient r a₁ a₅ a₆ * sineFaceCoefficient r a₃ a₄ a₅) *
        racahSum (fun n => sineFactorial r n) a₁ a₂ a₃ a₄ a₅ a₆ := by
  have key {a b c : ℕ} (h : Even (a + b + c) ∧ c ≤ a + b ∧ a ≤ b + c ∧ b ≤ a + c) :
      sineFaceCoefficient r a b c =
        triangleCoefficient (turaevViroRoot r) (a / 2) (b / 2) (c / 2) := by
    rw [← zeta_cpow_half_mul_eq_triangleCoefficient r a b c hr h.2.1 h.2.2.1 h.2.2.2 h.1]
    rw [sineFaceCoefficient, show 2 * sin (2 * π / r) = turaevViroZeta r from rfl]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, sineFactorial_eq_zeta_pow_mul]
  rw [turaevViroSixJSymbol, key h₁, key h₂, key h₃, key h₄,
    funext (sineFactorial_eq_zeta_pow_mul r)]
  rfl

end QuantumGroup

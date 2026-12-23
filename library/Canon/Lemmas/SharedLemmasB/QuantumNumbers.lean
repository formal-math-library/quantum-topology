import Canon.Lemmas.MelvinMorton.Rational
import Canon.Skein.Quantum.Integer

/-!
# The quantum numbers of the Verma-type state sum

The proof of Rozansky's rationality theorem counts with the numbers `MelvinMorton.qNat` and the
Gaussian binomial coefficients `MelvinMorton.gaussBinom`.  They are the quantum integers
`quantumNat` and the Gaussian binomial coefficients `quantumChoose`, so the absorption rule of the
former is one for the latter.
-/

namespace SharedLemmasB.QuantumNumbers

variable {R : Type*} [CommRing R]

/-- The numbers `1 + Q + ⋯ + Q ^ (j - 1)` of the state sum are the quantum integers. -/
theorem qNat_eq_quantumNat (Q : R) (j : ℕ) : MelvinMorton.qNat Q j = quantumNat Q j :=
  rfl

/-- The Gaussian binomial coefficients of the state sum are those of the quantum integers. -/
theorem gaussBinom_eq_quantumChoose (Q : R) (n k : ℕ) :
    MelvinMorton.gaussBinom Q n k = quantumChoose Q n k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => rw [MelvinMorton.gaussBinom, quantumChoose, ih, ih]

/-- The absorption rule of Gaussian binomial coefficients and quantum integers. -/
theorem quantumChoose_succ_mul_quantumNat (Q : R) (n k : ℕ) :
    quantumChoose Q (n + 1) (k + 1) * quantumNat Q (k + 1) =
      quantumChoose Q n k * quantumNat Q (n + 1) := by
  simpa only [gaussBinom_eq_quantumChoose, qNat_eq_quantumNat] using
    (MelvinMorton.gaussBinom_mul_qNat Q n k).1

end SharedLemmasB.QuantumNumbers

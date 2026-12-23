/-
The quantum integers in the leading coefficient of a 6j-symbol.
-/
import Canon.Lemmas.QuantumGroup.SixJ.LeadingCoefficient
import Canon.RepresentationTheory.QuantumGroup.RootOfUnity.QuantumInteger

/-!
# Quantum integers as functions of the parameter

The leading coefficients of the quantum `6j`-symbols are found with the quantum integers as
functions of the parameter, `QuantumGroup.quantumQuotient`.  They have the values of
`Complex.quantumInt` at every complex number.
-/

namespace Published3.Links.QuantumQuotient

/-- The quotient that gives the quantum integer is the quantum integer. -/
theorem quantumQuotient_eq (j : ℕ) (t : ℂ) :
    QuantumGroup.quantumQuotient j t = Complex.quantumInt t j := by
  rw [QuantumGroup.quantumQuotient, Complex.quantumInt, zpow_neg, zpow_natCast]

end Published3.Links.QuantumQuotient

/-
Reciprocal quantum factorials and the terms of Racah's sum.
-/
import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.RacahContiguous
import Canon.Published3.QuantumGroup.RacahTerm

/-!
# The terms of Racah's sum

The official notions and those of the proofs differ only in the library of quantum integers that
they are built on.

## Main results

* `Published3.Links.RacahTerm.invFactorial_eq`: the reciprocal factorials are equal.
* `Published3.Links.RacahTerm.racahTerm_eq`: the terms of Racah's sum are equal.
-/

namespace Published3.Links.RacahTerm

variable {K : Type*} [Field K] (q : Kˣ)

/-- **The reciprocal quantum factorials are equal**, at every unit of a field. -/
theorem invFactorial_eq (n : ℤ) :
    Canon.RobertsDouble.invFactorial q n = reciprocalFactorial q n := by
  rw [Canon.RobertsDouble.invFactorial, QuantumGroup.otherQFactorial_eq]
  rfl

/-- **The terms of Racah's sum are equal**, at every unit of a field. -/
theorem racahTerm_eq (T : Fin 4 → ℤ) (Q : Fin 3 → ℤ) (z : ℕ) :
    Canon.RobertsDouble.racahTerm q T Q z = racahTerm q T Q z := by
  simp only [Canon.RobertsDouble.racahTerm, invFactorial_eq, QuantumGroup.otherQFactorial_eq]
  rfl

end Published3.Links.RacahTerm

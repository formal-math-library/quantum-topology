/-
The two forms of the invariants of Akutsu, Deguchi and Ohtsuki agree.
-/
import Canon.Lemmas.Links3.Proofs.QuantumInvariant.ADOBraid
import Canon.Lemmas.Links3.Proofs.UnrolledSl2.WeightModules

/-!
# The invariants of Akutsu, Deguchi and Ohtsuki

`Canon.ADO.adoInvariant` lets the first letter of a braid word act first, the official
`Published3.ADO.invariant` the last one.  So a word for one is the reversed word for the other.

## Main results

* `Published3.Links.ADOInvariant.adoInvariant_eq`: the invariants agree.
-/

namespace Published3.Links.ADOInvariant

/-- **The invariant.**  The invariant of the closure of a coloured braid word is the official one of
the reversed word, for every `r ≥ 2`, all colours and every word. -/
theorem adoInvariant_eq (r : ℕ) [r.AtLeastTwo] {n : ℕ} (c : Fin (n + 1) → ℂ)
    (w : List (Fin n × Bool)) :
    Canon.ADO.adoInvariant r c w = Published3.ADO.invariant r c w.reverse := by
  rw [Canon.ADO.adoInvariant, ADOBraid.openTrace_eq, WeightModules.modifiedDim_eq, mul_comm]
  rfl

end Published3.Links.ADOInvariant

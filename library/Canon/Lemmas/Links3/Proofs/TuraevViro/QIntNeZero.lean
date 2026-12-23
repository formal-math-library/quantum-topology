/-
The condition on the quantum integers in the proofs on Turaev-Viro sums is the official one.
-/
import Canon.Lemmas.TuraevViro.QNumber
import Canon.Published3.QuantumGroup.QIntNeZeroBelow

/-!
# Nonzero quantum integers below a level

The proofs on Turaev–Viro state sums of level `r` assume that the quantum integers `[1], …, [r - 1]`
do not vanish.  This is the official condition.

## Main results

* `Published3.Links.TuraevViro.qIntNeZero_iff`: the two conditions agree.
-/

namespace Published3.Links.TuraevViro

/-- The quantum integers below `r` are nonzero in the sense of the proofs exactly when they are in
the official sense. -/
theorem qIntNeZero_iff {K : Type*} [Field K] (v : Kˣ) (r : ℕ) :
    _root_.TuraevViro.QIntNeZero v r ↔ QIntNeZeroBelow v r :=
  Iff.rfl

end Published3.Links.TuraevViro

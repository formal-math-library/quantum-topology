import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalClassicalLimit
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTruncation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Classical
import Canon.Published3.QuantumGroup.ClassicalReduction

/-!
# The classical limit of a truncation

The proofs send an element of the quantum group modulo a positive power of `ℏ` to its constant term.
For a Cartan datum this is the official reduction modulo `ℏ` of the truncation.

## Main results

* `Published3.Links.TruncationClassicalLimit.truncationToEnveloping_truncationEquiv`
-/

namespace Published3.Links.TruncationClassicalLimit

open QuantumGroup Canon.FormalQuantumGroup
open QuantumGroup.UhB (halfParameter)

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] [Algebra ℚ k] {C : CartanDatum I}
  {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i) {N : ℕ}

/-- **The reduction modulo `ℏ` of a truncation** is the constant term, read in the enveloping
algebra. -/
theorem truncationToEnveloping_truncationEquiv (x : Truncation C.toOther.a d (N + 1)) :
    DrinfeldJimbo.truncationToEnveloping k C (halfParameter k) N
        (FormalTruncation.truncationEquiv C d hd (N + 1) x) =
      Classical.envelopingEquiv C.toOther k (truncClassical C.toOther.a d N x) := by
  obtain ⟨u, rfl⟩ := truncMk_surjective x
  rw [← truncProj_mk, FormalTruncation.truncationEquiv_truncProj]
  exact FormalQuantumGroup.toEnveloping_equiv hd (mk C.toOther.a d u)

end Published3.Links.TruncationClassicalLimit

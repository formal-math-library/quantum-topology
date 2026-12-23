/-
Centred decompositions of all weights of a symmetric datum.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.PositivityTheorem

/-!
# Centred decompositions of a symmetric datum

The configurations of the words have full flags after hyperplanes are appended, so they have the
mixed Hodge–Riemann property and every weight has a centred decomposition.

* `QuantumGroup.PositivityRoute.hasCentredDecomposition`
-/

namespace QuantumGroup.PositivityRoute

open HodgeRiemann

variable {I : Type} [Fintype I] [LinearOrder I]

/-- Every weight of a datum on an ordered finite type has a centred decomposition. -/
theorem hasCentredDecomposition (C : CartanDatum I) (ν : I → ℕ) :
    HasCentredDecomposition C ν :=
  hasCentredDecomposition_of_isMixedHR C ν fun N w => by
    rcases isEmpty_or_nonempty ((Stage.tower ν N).config.Point (wordArrows C w N)) with h | h
    · exact (isValidWith_word C w).isMixedHR_of_isEmpty _ _ _
    · exact isMixedHR_word_of_fullFlags
        (fun _ _ _ h hn ha _ _ hf => h.isMixedHR_of_hasFullFlags hn ha hf) C w h

end QuantumGroup.PositivityRoute

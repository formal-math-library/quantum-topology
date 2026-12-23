import Canon.Braid.LabelledClosure
import Canon.Braid.WordClosure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined

/-!
# Closures of a braid word with and without slots

The closure of a braid word is defined for links alone (`Braid.IsWordClosure`) and for links whose
components come with the slots in which they pass (`Braid.IsLabelledClosure`). A link is a closure
of the word exactly when its components have such slots.

## Main results

* `SharedLemmasB.isWordClosure_iff_exists_isLabelledClosure`: the comparison.
-/

open scoped Manifold

namespace SharedLemmasB

open Braid

/-- **The two closures of a braid word.** A link is a closure of the braid of the word `w` exactly
when it is one with some choice of a slot for each of its components. -/
theorem isWordClosure_iff_exists_isLabelledClosure {n : ℕ} (w : List (Fin (n - 1) × Bool)) {m : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m) :
    IsWordClosure w L ↔ ∃ f : Fin m → Fin n, IsLabelledClosure w f L := by
  constructor
  · rintro ⟨w', L₀, hw, hL, hiso⟩
    obtain ⟨L', ⟨f, hf⟩, hiso'⟩ := hL.exists_isotopic_of_mk_eq hw
    exact ⟨f, L', hf, hiso'.symm.trans hiso⟩
  · rintro ⟨f, L', hL', hiso⟩
    exact ⟨w, L', rfl, ⟨f, hL'⟩, hiso⟩

end SharedLemmasB

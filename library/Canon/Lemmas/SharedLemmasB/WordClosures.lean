/-
The closure of a braid word and the diagram of the closure.
-/
import Canon.Braid.WordClosure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.ClosureComponents
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.PresentsNatural

/-!
# The closure of a braid word and the diagram of the closure

`Braid.IsWordClosure` says of a link in space that it is the closure of a braid word, and
`Braid.closureDiagram` is the diagram that one draws of it, with the orientation
`Braid.closureOrientation` down the braid.  The links with this oriented diagram are the closures
of the word.

## Main result

* `SharedLemmasB.WordClosures.isWordClosure_iff_isDiagramOf`
-/

open scoped Manifold

namespace SharedLemmasB.WordClosures

open Braid

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- **The closures of a braid word are the links drawn by the diagram of its closure.** -/
theorem isWordClosure_iff_isDiagramOf :
    IsWordClosure w L ↔ (closureDiagram w).IsDiagramOf (closureOrientation w) L := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := ClosedBraid.exists_isClosedBraid w
    have hc := ClosedBraid.isClosure_of_isClosedBraid hB
    obtain rfl := hc.card_eq.symm.trans h.card_eq
    obtain ⟨σ, hσ⟩ := hc.equivalent h
    exact (hB.isDiagramOf.reindex σ).of_isotopic hσ
  · intro h
    obtain ⟨B, hB⟩ := ClosedBraid.exists_isClosedBraid_of_card w h.toSphere.card_component
    exact (ClosedBraid.isClosure_of_isClosedBraid hB).of_equivalent (hB.isDiagramOf.equivalent h)

end SharedLemmasB.WordClosures

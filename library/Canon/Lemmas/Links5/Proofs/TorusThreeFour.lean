/-
The standard diagram of the torus knot T(3, 4) in two presentations.
-/
import Canon.Bridge.Proofs.LinkHomology.TorusKnotSquare
import Canon.Lemmas.Links5.Proofs.ClosureDiagrams
import Canon.Published5.TorusLinkDiagram

/-!
# The standard diagram of the torus knot `T(3, 4)`

`Published5.torusLinkDiagram 3 4` is the closure diagram of the braid `(σ₁ σ₂)⁴`, directed down
the braid; `Diagram.PD.torusThreeFour` is the code read from a table of the same closed braid.
They are relabellings of each other, with their orientations.

## Main results

* `Links5.isoCarrying_torusThreeFour`: the relabelling, with the directions.
-/

namespace Links5

open Diagram Diagram.PD

/-- The words of the torus braid `(σ₁ σ₂ ⋯ σ_n) ^ q` agree. -/
theorem torusWord_eq (n q : ℕ) :
    Canon.TorusKnotJones.torusWord n q = Published5.torusWord (n + 1) q := by
  unfold Canon.TorusKnotJones.torusWord Published5.torusWord
  rw [List.ofFn_eq_map]

/-- **The two codes of the standard diagram of `T(3, 4)` agree**: they are relabellings of each
other, and the relabelling carries the one orientation to the other. -/
theorem isoCarrying_torusThreeFour :
    (Published5.torusLinkDiagram 3 4).IsoCarrying torusThreeFour
      (Published5.torusLinkOrientation 3 4).out torusThreeFourOrientation.out := by
  have key : ∀ (L : Canon.LinkDiagram) (h : L.IsPlanar),
      L = Canon.BraidWord.closureDiagram (Published5.torusWord 3 4) →
      (Published5.torusLinkDiagram 3 4).IsoCarrying (ofUnoriented L.toUnorientedDiagram h)
        (Published5.torusLinkOrientation 3 4).out (ofLinkOrientation L h).out := by
    rintro _ h rfl
    exact ClosureDiagrams.isoCarrying _ h
  exact key _ _ (Canon.LinkDiagram.torusThreeFour_eq.trans
    (congrArg Canon.BraidWord.closureDiagram (torusWord_eq 2 4)))

end Links5

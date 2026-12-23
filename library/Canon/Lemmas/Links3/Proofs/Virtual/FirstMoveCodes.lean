import Canon.Lemmas.Links3.Proofs.Virtual.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes

/-!
# The first Reidemeister move of oriented codes

A code `Canon.LinkDiagram` has a Gauss diagram, whose official form has the tails of the arrows
marked by `false`.  A kink is taken out of a code exactly when an arrow with adjacent ends is
deleted from the Gauss diagram.

## Main results

* `Published3.Links.FirstMoveCodes.isReidemeisterOne_iff`
-/

namespace Published3.Links.FirstMoveCodes

open GaussDiagrams

/-- **The first move.** Two oriented codes, planar or not, differ by a first Reidemeister move
exactly when their official Gauss diagrams do. -/
theorem isReidemeisterOne_iff (D D' : Canon.LinkDiagram) :
    D.IsReidemeisterOne D' ↔ GaussDiagram.IsFirstMove (linkGaussEquiv.symm D.gaussDiagram)
      (linkGaussEquiv.symm D'.gaussDiagram) := by
  rw [← isFirstMove_linkGaussEquiv_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨Canon.LinkDiagram.isFirstMove_gaussDiagram,
    Canon.LinkDiagram.isReidemeisterOne_of_gaussDiagram⟩

end Published3.Links.FirstMoveCodes

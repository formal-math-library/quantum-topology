import Canon.Lemmas.Links3.Proofs.Tangle.SlicedOperations
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CircleEvaluation
import Canon.Published3.Tangle.StandardDiagrams

/-!
# Arcs, circles and kinks as sliced diagrams

The proof that coloured circles evaluate to dimensions and to traces of twists draws a minimum, a
maximum, a circle, a strand with a kink and a circle with a kink.  Along the correspondence
`Published3.Links.slicedTangleEquiv` they are the official cup, cap, circle, curl and curled circle
on a strand that runs upwards.

## Main results

* `Published3.Links.CircleDiagrams.slicedTangleEquiv_circleDiagram`: the circles agree.
* `Published3.Links.CircleDiagrams.slicedTangleEquiv_kinkDiagram`: the kinks agree, with the same
  signs.
* `Published3.Links.CircleDiagrams.slicedTangleEquiv_kinkCircleDiagram`: the circles with a kink
  agree.
-/

universe u

namespace Published3.Links.CircleDiagrams

variable {κ : Type u} (c : κ)

/-- The minimum is the official cup. -/
theorem slicedTangleEquiv_cupDiagram : slicedTangleEquiv (Canon.SlicedTangle.cupDiagram c) =
    SlicedTangle.ofElementary (.cup (c, true)) :=
  rfl

/-- The maximum is the official cap, which is named by its right end. -/
theorem slicedTangleEquiv_capDiagram : slicedTangleEquiv (Canon.SlicedTangle.capDiagram c) =
    SlicedTangle.ofElementary (.cap (c, false)) :=
  rfl

/-- **The circles agree.** -/
theorem slicedTangleEquiv_circleDiagram : slicedTangleEquiv (Canon.SlicedTangle.circleDiagram c) =
    SlicedTangle.circle (c, true) :=
  rfl

/-- **The kinks agree**: a strand with a kink is the official strand with the curl of the same
sign. -/
theorem slicedTangleEquiv_kinkDiagram (o : Bool) :
    slicedTangleEquiv (Canon.SlicedTangle.kinkDiagram c o) = SlicedTangle.curl (c, true) o :=
  rfl

/-- **The circles with a kink agree.** -/
theorem slicedTangleEquiv_kinkCircleDiagram (o : Bool) :
    slicedTangleEquiv (Canon.SlicedTangle.kinkCircleDiagram c o) =
      SlicedTangle.curledCircle (c, true) o :=
  rfl

end Published3.Links.CircleDiagrams

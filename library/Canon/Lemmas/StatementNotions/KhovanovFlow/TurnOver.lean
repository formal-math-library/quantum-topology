/-
The Khovanov spectra made with the left pair are those of the diagram turned over.
-/
import Canon.Lemmas.Khovanov.SpectrumTurnOver
import Canon.StatementNotions.FlowSpectrum

/-!
# The left pair and the diagram turned over

Lipshitz and Sarkar make a second Khovanov spectrum of a diagram, with the left pair of a ladybug
configuration in the place of the right pair.  Seen from the other side of the plane the left pair
is the right pair.  So the second spectrum is the first spectrum of the diagram turned over.

* `StatementNotions.isFlowSpectrumLeft_iff_turnOver`: this statement for the spectra made from framed
  flow categories.
-/

open KhovanovB

namespace StatementNotions

/-- **The Khovanov spectra made with the left pair** are the Khovanov spectra of the diagram turned
over. -/
theorem isFlowSpectrumLeft_iff_turnOver {D : Diagram.PD} {o : D.Orientation} {J : Set ℤ}
    {X : Topology.FormalSuspension.{0}} :
    IsFlowSpectrumLeft D o J X ↔ IsFlowSpectrum D.turnOver o.turnOver J X := by
  unfold IsFlowSpectrumLeft IsFlowSpectrum
  simp only [Diagram.PD.turnOver_sign]
  exact exists_congr fun F => exists_congr fun Y =>
    and_congr_left fun _ => isBurnsideFunctorLeft_iff_turnOver D o J F

end StatementNotions

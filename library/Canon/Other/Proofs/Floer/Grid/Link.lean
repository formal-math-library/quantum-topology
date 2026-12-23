import Canon.Other.Proofs.Floer.Grid.Curve
import Canon.Other.Proofs.Knot.Link.Basic

/-!
# The oriented link of a grid diagram

The link is drawn by the curves of `Canon.Floer.Grid.Curve`, one for each component.
-/

noncomputable section

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The planar grid diagram `G` presents the oriented link `L` with its components matched by
`e`: an ambient isotopy carries the component `c` of the link of `G` onto the component `e c` of
`L`, keeping its direction.


-/
def PresentsVia (L : Link) (e : G.Component ≃ Fin L.numComponents) : Prop :=
  ∃ (ψ : AmbientIsotopy) (h : G.Component → CircleReparam),
    ∀ c t, ψ.toFun 1 (G.componentCurve c t) = L.curve (e c) ((h c).toFun t)

/-- The planar grid diagram `G` is a grid presentation of the oriented link `L`: the oriented
link of `G` is ambient isotopic to `L`.


-/
def Presents (L : Link) : Prop :=
  ∃ e, G.PresentsVia L e

end Canon.GridDiagram

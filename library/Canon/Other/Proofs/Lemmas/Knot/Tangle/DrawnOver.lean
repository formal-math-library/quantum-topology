import Canon.Other.Proofs.Knot.Tangle.DrawnTangle

/-!
# Drawn tangles over a disc

What it says that a drawn tangle is the picture of a link over a disc: the link leaves the piece
and the points of the tangle there.

## Main results

* `DrawnTangle.IsOver.isPiece`, `DrawnTangle.IsOver.image_eq`;
* `DrawnDiagram.isOver_asTangle`: a drawn link diagram is the picture of its link.
-/

noncomputable section

namespace Canon

namespace DrawnTangle

variable {b : ℕ}

namespace IsOver

variable {W : DrawnTangle b} {L : Link} {c : ℝ × ℝ} {r : ℝ}

theorem isTangleIn (h : W.IsOver L c r) :
    L.IsTangleIn c r W.code W.point W.ends W.rim W.circle :=
  h.1

theorem image_eq (h : W.IsOver L c r) : W.image = L.imageOver c r := h.2

theorem isPiece (h : W.IsOver L c r) :
    L.IsPiece ⟨c, r, fun x => .crossing (W.point x)⟩ (fun x => W.ends x) W.rim W.circle
      fun x => (ArcCode.crossingPointEquiv _ b).symm
        (W.code.edge (ArcCode.crossingPointEquiv _ b x)) :=
  h.1.isPiece

theorem isPositive_eq (h : W.IsOver L c r) (x : Fin W.code.numCrossings) :
    W.code.isPositive x = (W.ends x 1).2 :=
  h.1.isPositive_eq x

theorem isInward_eq (h : W.IsOver L c r) (o : Fin b) : W.code.isInward o = !(W.rim o).2 :=
  h.1.isInward_eq o

end IsOver

end DrawnTangle

/-- A drawn link diagram is the picture of its link over every disc that holds the picture. -/
theorem DrawnDiagram.isOver_asTangle (X : DrawnDiagram) {c : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (h : ∀ i s, X.link.shadow i s ∈ openRoundDisc c r) : X.asTangle.IsOver X.link c r :=
  ⟨X.drawing.isTangleIn_ofLinkDiagram hr h, (Link.imageOver_eq_image h).symm⟩

end Canon

end

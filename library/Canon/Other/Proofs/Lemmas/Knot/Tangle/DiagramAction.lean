import Canon.Other.Proofs.Knot.Tangle.PlanarAlgebra
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CrossingHoles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.FillMoves

/-!
# The code of a diagram placed into an arc diagram

The operation of an oriented planar arc diagram on labelled tangle diagrams is, on their codes,
filling, so it respects relabelling of crossings and Reidemeister moves and descends to tangles.
-/

namespace Canon.OrientedPlanarArcDiagram

/-- The code of a diagram placed into an arc diagram is the filled code. -/
theorem code_actLabelled {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
    (D : OrientedPlanarArcDiagram s t) (T : ∀ i, VirtualTangleDiagram.LabelledDiagram (s i)) :
    (D.actLabelled T).code = D.toArcCode.orientedFill D.isDirected (fun i => (T i).code) fun _ => rfl :=
  ArcCode.orientedTangleCode_comp D.toArcCode D.isDirected (fun i => (T i).1.2)
    (fun i => (T i).2.toArcCode) (fun i => (T i).2.isDirected) _ (D.toArcCode_comp fun i => (T i).2) _

variable {d : ℕ} {k : Fin d → ℕ} {l : ℕ} {s : ∀ i, Fin (k i) → Bool} {t : Fin l → Bool}
  (D : OrientedPlanarArcDiagram s t) {T T' : ∀ i, VirtualTangleDiagram.LabelledDiagram (s i)}

/-- Diagrams with isomorphic codes in the holes give isomorphic codes. -/
theorem code_actLabelled_isIso (h : ∀ i, (T i).code.IsIso (T' i).code) :
    (D.actLabelled T).code.IsIso (D.actLabelled T').code := by
  rw [code_actLabelled, code_actLabelled]
  exact D.toArcCode.orientedFill_isIso D.isDirected _ _ h

/-- Diagrams of the same tangles in the holes give diagrams of one tangle. -/
theorem code_actLabelled_representsSameTangle
    (h : ∀ i, (T i).code.RepresentsSameTangle (T' i).code) :
    (D.actLabelled T).code.RepresentsSameTangle (D.actLabelled T').code := by
  rw [code_actLabelled, code_actLabelled]
  exact D.toArcCode.orientedFill_moveEquiv D.isDirected _ _ (fun i => (T i).isPlanar_code)
    (fun i => (T' i).isPlanar_code) h

/-- The operation on tangles is that on any diagrams of them. -/
theorem act_mk (T : ∀ i, VirtualTangleDiagram.LabelledDiagram (s i)) :
    (D.act fun i => Quotient.mk _ (T i)) = Quotient.mk _ (D.actLabelled T) :=
  Quotient.sound (D.code_actLabelled_representsSameTangle fun i =>
    Quotient.mk_out (s := VirtualTangleDiagram.tangleSetoid (s i)) (T i))

end Canon.OrientedPlanarArcDiagram

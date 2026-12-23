import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FilledHole

/-!
# The outside that mirrors a tangle code

Reflecting a tangle in the rim of its disc, the upper strands staying upper and every strand run
backwards, gives a diagram outside the disc with the same numbering of the ends on the rim, one
crossing of opposite sign for each crossing and the slots `0` and `2` exchanged.

## Main definitions

* `Canon.VirtualTangleDiagram.mirrorPlace`: the place outside of a place in the tangle;
* `Canon.VirtualTangleDiagram.IsMirrorAlong`: an arc diagram mirrors the code, the crossing in
  each hole being given;
* `Canon.VirtualTangleDiagram.IsMirrorOutside`: an arc diagram with crossings is that outside.
-/

namespace Canon.VirtualTangleDiagram

variable {b N : ℕ} (T : VirtualTangleDiagram b)

/-- The place in the outside of a slot or a numbered end of the tangle, for a renumbering of the
crossings. -/
def mirrorPlace (e : Fin T.numCrossings ≃ Fin N) :
    ArcCode.Point (fun _ : Fin T.numCrossings => 4) b →
      ArcCode.Point (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0 :=
  Sum.elim (fun y => .inl ⟨(e y.1).succ, Equiv.swap (0 : Fin 4) 2 y.2⟩)
    fun o => .inl ⟨0, o⟩

/-- The arc diagram is the mirror of the tangle in its rim, with the crossing that mirrors `x` in
the hole of `e x`. -/
structure IsMirrorAlong (e : Fin T.numCrossings ≃ Fin N)
    (A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0) : Prop where
  numFreeCircles_eq : A.numFreeCircles = T.numFreeCircles
  arc_mirrorPlace : ∀ z, A.arc (T.mirrorPlace e z) = T.mirrorPlace e (tangleArc T z)

/-- The arc diagram with crossings of the given signs is the mirror of the tangle in its rim. -/
def IsMirrorOutside (A : ArcCode (Fin.cons b fun _ => 4 : Fin (N + 1) → ℕ) 0)
    (positive : Fin N → Bool) : Prop :=
  ∃ e : Fin T.numCrossings ≃ Fin N, (∀ x, positive (e x) = !T.isPositive x) ∧ T.IsMirrorAlong e A

end Canon.VirtualTangleDiagram

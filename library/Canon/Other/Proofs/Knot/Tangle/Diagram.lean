import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Virtual and classical tangle diagrams as codes

A virtual tangle diagram with `b` ends is crossings wired together and to `b` numbered boundary
points in an arbitrary way, so it is recorded by a code: an involution joins the four slots of the
crossings and the boundary points in pairs. The codes of the classical diagrams, those drawn in a
disc with the boundary points in their order anticlockwise round the rim from a base point, are the
codes which satisfy `IsPlanar`; such a code forgets where split pieces lie and, when there are no
ends, which face is the outer one. For a tangle in a strip the bottom points come first, from left
to right, and then the top points from right to left. With `b = 0` these are the codes of link
diagrams.
-/

namespace Canon

/-- An unoriented virtual tangle diagram with `b` numbered ends, as a code: a pairing of the ends
and of the four slots of each classical crossing, with the number of circles that meet no
crossing. It is a wiring diagram that plugs crossings into the ends, and for `b = 0` it is the
code of an unoriented virtual link diagram. The codes which satisfy `IsPlanar` are those of
tangle diagrams in a disc: a code forgets where split pieces lie and, for `b = 0`, the outer face.

-/
structure UnorientedVirtualTangleDiagram (b : ℕ) where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The number of circles that meet no crossing. -/
  numFreeCircles : ℕ
  /-- The edges, as an involution of slots and boundary points. -/
  edge : Equiv.Perm ((Fin numCrossings × Fin 4) ⊕ Fin b)
  edge_edge : ∀ x, edge (edge x) = x
  edge_ne : ∀ x, edge x ≠ x

/-- An oriented virtual tangle diagram, as a code: a sign at each crossing and a direction at each
end, every edge running from a place where a strand leaves to one where a strand arrives. The
codes which satisfy `IsPlanar` are those of tangle diagrams in a disc, with the placement of split
pieces and, for `b = 0`, the outer face forgotten.

-/
structure VirtualTangleDiagram (b : ℕ) extends UnorientedVirtualTangleDiagram b where
  /-- Whether a crossing is positive. -/
  isPositive : Fin numCrossings → Bool
  /-- Whether the strand at a boundary point runs into the disc. -/
  isInward : Fin b → Bool
  edge_outgoing : ∀ x,
    Sum.elim (fun y => ![false, isPositive y.1, true, !isPositive y.1] y.2) isInward (edge x) =
      !Sum.elim (fun y => ![false, isPositive y.1, true, !isPositive y.1] y.2) isInward x

/-- The numbering of the ends of a tangle in a strip round the boundary of the strip: the bottom
points from left to right, then the top points from right to left.

-/
def stripBoundaryEquiv (n m : ℕ) : Fin n ⊕ Fin m ≃ Fin (n + m) :=
  (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv

namespace UnorientedVirtualTangleDiagram

variable {b : ℕ} (D : UnorientedVirtualTangleDiagram b)

/-- One step round a vertex: anticlockwise at a crossing, and from each boundary point to the one
before it, which is one step round the vertex that closes the disc to a sphere. -/
def turn : (Fin D.numCrossings × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b
  | .inl x => .inl (x.1, x.2 + 1)
  | .inr i => .inr ⟨(i + (b - 1)) % b, Nat.mod_lt _ i.pos⟩

/-- Passes straight through a crossing and stops at the boundary. -/
def opposite : (Fin D.numCrossings × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b
  | .inl x => .inl (x.1, x.2 + 2)
  | .inr i => .inr i

/-- The number of components of the tangle drawn, arcs and circles together.
-/
def numComponents : ℕ := numClassesUnder D.edge D.opposite + D.numFreeCircles

/-- The number of faces of the cellular surface of the code, with the disc closed up by one vertex
outside it that carries all boundary points. -/
def numFaces : ℕ := numClassesUnder (fun x => D.turn (D.edge x)) id

/-- A planar code, that is the code of a classical tangle diagram: some picture of it can be drawn
in the disc with the boundary points in their order on its rim, by Euler's formula on the closed-up
disc.

-/
def IsPlanar : Prop :=
  2 * D.numFaces + (if b = 0 then 0 else 2) =
    2 * D.numCrossings + b + 4 * numClassesUnder D.edge D.turn

/-- The two smoothings: the pairing of the slots at a crossing in a state, where `B` is the set
of crossings with the `B`-smoothing, the `1`-resolution. The `A`-smoothing, the `0`-resolution,
joins slot `0` to `1` and `2` to `3`. -/
def smoothPartner (B : Finset (Fin D.numCrossings)) :
    (Fin D.numCrossings × Fin 4) ⊕ Fin b → (Fin D.numCrossings × Fin 4) ⊕ Fin b
  | .inl x => .inl (x.1, if x.1 ∈ B then ![3, 2, 1, 0] x.2 else ![1, 0, 3, 2] x.2)
  | .inr i => .inr i

/-- The number of circles of a state: the closed circles in the resolution given by the set `B`
of `1`-resolved crossings, free circles included; arcs between boundary points are not counted.

-/
def stateCircles (B : Finset (Fin D.numCrossings)) : ℕ :=
  ((Finset.univ.image (closureUnder D.edge (D.smoothPartner B))).filter
    fun S => ∀ i, Sum.inr i ∉ S).card + D.numFreeCircles

/-- The pairing of the boundary points in a state: two of them are joined when they are the two
ends of one arc of the resolution given by `B`.

-/
def StateJoins (B : Finset (Fin D.numCrossings)) (i j : Fin b) : Prop :=
  i ≠ j ∧ Sum.inr j ∈ closureUnder D.edge (D.smoothPartner B) (Sum.inr i)

/-- Two codes are the same unoriented virtual tangle diagram: a renumbering of the crossings, with
some of them given a half turn (slots `0, 2` and `1, 3` exchanged), carries the edges of one to
those of the other and fixes every numbered end. It respects `IsPlanar`, so restricts to the
codes of classical tangle diagrams.

-/
def IsIso (D D' : UnorientedVirtualTangleDiagram b) : Prop :=
  D.numFreeCircles = D'.numFreeCircles ∧
    ∃ (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Bool),
      let φ := Sum.map (fun x : Fin D.numCrossings × Fin 4 => (e x.1, x.2 + if r x.1 then 2 else 0))
        (id : Fin b → Fin b)
      ∀ x, φ (D.edge x) = D'.edge (φ x)

/-- The diagram without crossings of `k` circles and no boundary point.
-/
def circles (k : ℕ) : UnorientedVirtualTangleDiagram 0 where
  numCrossings := 0
  numFreeCircles := k
  edge := Equiv.refl _
  edge_edge x := x.elim (fun y => y.1.elim0) fun i => i.elim0
  edge_ne x := by
    rcases x with y | i
    · exact y.1.elim0
    · exact i.elim0

/-- A code without boundary points is the code of a link diagram.
-/
def toUnorientedDiagram (D : UnorientedVirtualTangleDiagram 0) : UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := (Equiv.sumEmpty _ _).symm.trans (D.edge.trans (Equiv.sumEmpty _ _))
  edge_edge x := by simp [D.edge_edge]
  edge_ne x h := by
    have := D.edge_ne (Sum.inl x)
    cases hx : D.edge (Sum.inl x) with
    | inl y => simp_all
    | inr i => exact i.elim0

end UnorientedVirtualTangleDiagram

namespace VirtualTangleDiagram

variable {b : ℕ} (D : VirtualTangleDiagram b)

/-- The sign, or local writhe, of a crossing of an oriented tangle diagram, virtual or classical:
`+1` for a positive crossing and `-1` for a negative one.
-/
def sign (c : Fin D.numCrossings) : ℤ := if D.isPositive c then 1 else -1

/-- The number of positive crossings of a virtual tangle diagram, virtual crossings not counting;
on the planar codes, the tangle diagrams in a disc, the number of right-handed crossings. -/
def numPositive : ℕ := (Finset.univ.filter fun c => D.isPositive c = true).card

/-- The number of negative crossings of a virtual tangle diagram, virtual crossings not counting;
on the planar codes, the tangle diagrams in a disc, the number of left-handed crossings.
-/
def numNegative : ℕ := (Finset.univ.filter fun c => D.isPositive c = false).card

/-- Two codes are the same oriented virtual tangle diagram: a renumbering of the crossings keeps
the signs and carries the edges of one to those of the other, fixing every numbered end. It
respects `IsPlanar`, so restricts to the codes of classical tangle diagrams.

-/
def IsIso (D D' : VirtualTangleDiagram b) : Prop :=
  D.numFreeCircles = D'.numFreeCircles ∧ D.isInward = D'.isInward ∧
    ∃ e : Fin D.numCrossings ≃ Fin D'.numCrossings,
      (∀ c, D'.isPositive (e c) = D.isPositive c) ∧
      ∀ x, Sum.map (Prod.map e id) id (D.edge x) = D'.edge (Sum.map (Prod.map e id) id x)

/-- A link diagram, virtual or classical, is a tangle diagram without boundary points.
-/
def ofLinkDiagram (L : LinkDiagram) : VirtualTangleDiagram 0 where
  numCrossings := L.numCrossings
  numFreeCircles := L.numFreeCircles
  edge := Equiv.sumCongr L.edge (Equiv.refl _)
  edge_edge x := by cases x <;> simp [L.edge_edge]
  edge_ne x := by
    cases x with
    | inl x => simp [L.edge_ne x]
    | inr i => exact i.elim0
  isPositive := L.isPositive
  isInward i := i.elim0
  edge_outgoing x := by
    cases x with
    | inl x => simp [L.edge_outgoing x]
    | inr i => exact i.elim0

/-- A tangle diagram without boundary points is a link diagram.
-/
def toLinkDiagram (D : VirtualTangleDiagram 0) : LinkDiagram where
  toUnorientedDiagram := D.toUnorientedVirtualTangleDiagram.toUnorientedDiagram
  isPositive := D.isPositive
  edge_outgoing x := by
    have key : D.edge (Sum.inl x) =
        Sum.inl (D.toUnorientedVirtualTangleDiagram.toUnorientedDiagram.edge x) := by
      change D.edge (Sum.inl x) = Sum.inl (Equiv.sumEmpty _ _ (D.edge (Sum.inl x)))
      cases D.edge (Sum.inl x) with
      | inl y => rfl
      | inr i => exact i.elim0
    have h := D.edge_outgoing (Sum.inl x)
    rw [key] at h
    exact h

end VirtualTangleDiagram

end Canon

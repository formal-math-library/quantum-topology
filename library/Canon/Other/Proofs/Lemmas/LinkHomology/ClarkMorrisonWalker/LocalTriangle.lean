import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TriangleMatch

/-!
# The seams of the third move jump a triangle

An oriented triangle is told apart by the sense in which its corners run and by the directions of
its three strands. With two local states, of the triangle itself or of it and the slid one, this
says which corners carry marks. There a seam is to lead from an entry to an exit on one local
strand, with its fringe on faces of one colour of a shading at both ends; a finite check shows
that this pairs the marks.

## Main definitions

* `Triangle.Frame`, `Triangle.Frame.mate`: the orientations and the seams.
-/

namespace Canon.UnorientedVirtualTangleDiagram.Triangle

/-- A slot of one of two triangles, the second one being marked `true`. -/
abbrev Place : Type := Bool × Slot

/-- A possible mark: a corner of one of two triangles, and whether it is a sink. -/
abbrev Mark : Type := Bool × Fin 3 × Bool

/-- An oriented triangle: whether its corners run clockwise, and whether the strand of the side
that starts at each corner runs towards the next one. -/
structure Frame where
  /-- The corners run clockwise. -/
  clockwise : Bool
  /-- The strand runs from the corner to the next one. -/
  forward : Fin 3 → Bool
deriving DecidableEq

instance : Fintype Frame :=
  Fintype.ofEquiv (Bool × (Fin 3 → Bool))
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun f => (f.clockwise, f.forward) }

/-- Two local states, the second of the slid triangle if `slid` holds. -/
structure Pair where
  /-- The second triangle is the slid one. -/
  slid : Bool
  /-- The corners at which the first state joins a side to a way out. -/
  lower : Fin 3 → Bool
  /-- The corners at which the second state does. -/
  upper : Fin 3 → Bool

namespace Pair

/-- The pairs of the third move: from the middle state the step to the closed one in the retract,
those to the closed and the middle one of the slid triangle, and the four of the layer. -/
def ofMove : Fin 7 → Pair :=
  ![⟨false, corners false (true, false), corners false (false, true)⟩,
    ⟨true, corners false (true, false), corners false (false, true)⟩,
    ⟨true, corners false (true, false), corners false (true, false)⟩,
    ⟨true, corners true (true, true), corners true (true, true)⟩,
    ⟨true, corners true (true, false), corners true (false, true)⟩,
    ⟨true, corners true (false, true), corners true (true, false)⟩,
    ⟨true, corners true (false, false), corners true (false, false)⟩]

variable (π : Pair)

/-- The state of one of the two triangles. -/
def state : Bool → Fin 3 → Bool
  | false => π.lower
  | true => π.upper

/-- Where a way out of one triangle leads in the other. -/
def across (y : Slot) : Slot := if π.slid then slide y else y

/-- Places that lie on the local strand of a place. -/
def related (x : Place) : List Place :=
  let e : Place := (x.1, exit (π.state x.1) x.2)
  let next : Place → Place := fun z => (z.1, exit (π.state z.1) (partner (π.state z.1) z.2))
  let jump : Place → Place := fun z => if IsOut z.2 then (!z.1, π.across z.2) else z
  let ring : Place → Place := fun z =>
    if IsOut z.2 then z else (z.1, partner (π.state z.1) (side z.2))
  if IsOut e.2 then
    [e, next e, jump e, next (jump e), jump (next e), jump (next (jump e)),
      next (jump (next e)), next (jump (next (jump e)))]
  else [x, ring x, ring (ring x), (x.1, side x.2), ring (x.1, side x.2),
    ring (ring (x.1, side x.2))]

/-- The number of a place. -/
def index (x : Place) : Fin 24 :=
  ⟨(if x.1 then 12 else 0) + 4 * x.2.1.val + x.2.2.val, by split <;> omega⟩

/-- The least number of a place on the local strand. -/
def strand (x : Place) : Fin 24 :=
  (π.related x).foldl (fun n z => min n (index z)) (index (x.1, exit (π.state x.1) x.2))

end Pair

namespace Frame

variable (F : Frame) (π : Pair)

/-- Whether a slot of the triangle leads away from its corner. -/
def outgoing (x : Slot) : Bool :=
  ![!F.forward (x.1 - 1), F.forward x.1, F.forward (x.1 - 1), !F.forward x.1] x.2

/-- Whether a place leads away from its corner; the slid triangle is run the other way. -/
def outgoingAt (x : Place) : Bool :=
  xor (x.1 && π.slid) (F.outgoing x.2)

/-- The colour of the face on the left at a place, in a shading. -/
def colour (x : Place) : Bool :=
  xor (x.1 && π.slid) (xor (decide ((orientSlot F.clockwise x.2.2 : ℕ) % 2 = 1))
    (!F.outgoingAt π x))

/-- The corner has the disoriented resolution. -/
def IsDisoriented (h : Bool) (k : Fin 3) : Prop :=
  π.state h k = (F.forward (k - 1) == F.forward k)

instance (h : Bool) (k : Fin 3) : Decidable (F.IsDisoriented π h k) :=
  inferInstanceAs (Decidable (_ = _))

/-- The mark is there. -/
def IsMark (m : Mark) : Prop := F.IsDisoriented π m.1 m.2.1

instance (m : Mark) : Decidable (F.IsMark π m) :=
  inferInstanceAs (Decidable (F.IsDisoriented π m.1 m.2.1))

/-- The next slot anticlockwise, if `up`, and clockwise otherwise, as seen at the corner. -/
def turned (up : Bool) (x : Slot) : Slot := (x.1, if up = F.clockwise then x.2 - 1 else x.2 + 1)

/-- The slot on the side of a mark to which it points, or on the other one. -/
def markSide (m : Mark) (b : Bool) : Place :=
  let test : Fin 4 → Bool := fun r =>
    (F.outgoingAt π (m.1, m.2.1, r) == !m.2.2) &&
      ((F.outgoingAt π (m.1, F.turned (!m.2.2) (m.2.1, r)) == !m.2.2) == b)
  (m.1, m.2.1, if test 0 then 0 else if test 1 then 1 else if test 2 then 2 else 3)

/-- The seam enters at the mark. -/
def isEntry (m : Mark) : Bool := xor m.1 m.2.2

/-- The two marks may be joined by a seam. -/
def Joins (m m' : Mark) : Prop :=
  F.IsMark π m' ∧ isEntry m' = !isEntry m ∧
    π.strand (F.markSide π m true) = π.strand (F.markSide π m' true) ∧
    F.colour π (F.markSide π m true) = F.colour π (F.markSide π m' true)

instance (m m' : Mark) : Decidable (F.Joins π m m') :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The other end of the seam: the other mark of the crossing if that may be, else the first mark
that may be. -/
def mate (m : Mark) : Mark :=
  ((List.cons (m.1, m.2.1, !m.2.2)
    [(false, 0, false), (false, 0, true), (false, 1, false), (false, 1, true), (false, 2, false),
      (false, 2, true), (true, 0, false), (true, 0, true), (true, 1, false), (true, 1, true),
      (true, 2, false), (true, 2, true)]).find?
    fun m' => decide (F.Joins π m m')).getD m

/-- The seams of the third move pair the marks, entries with exits, on one local strand and one
colour at both sides of the fringe. -/
theorem mate_spec : ∀ (F : Frame) (i : Fin 7) (m : Mark), F.IsMark (Pair.ofMove i) m →
    F.Joins (Pair.ofMove i) m (F.mate (Pair.ofMove i) m) ∧
      F.mate (Pair.ofMove i) (F.mate (Pair.ofMove i) m) = m := by
  decide +kernel

end Frame

end Canon.UnorientedVirtualTangleDiagram.Triangle

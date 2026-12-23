/-
Signed Gauss codes in permutation form and the arcs they determine.
-/
import Canon.Diagram.Basic

/-!
# Signed Gauss codes and their arcs

Walking along the components of an oriented link diagram one meets every crossing twice, once on
the upper strand and once on the lower one.  A *signed Gauss code* keeps exactly this: for every
crossing `c` its two passages `(c, true)` (upper strand) and `(c, false)` (lower strand), the
permutation `nxt` sending a passage to the next one along its oriented component, the sign of
every crossing, and the number of components that meet no crossing.

The arcs `Reidemeister.GaussCode.edge` of a signed Gauss code join the four ends of strands at
its crossings in pairs, as the arcs of a diagram code `Diagram.PD` do: the lower strand arrives at
dart `0` and leaves at dart `2`; the upper strand leaves at dart `1` and arrives at dart `3` at a
positive crossing, and the other way round at a negative one.  This is the counterclockwise order
of the four ends when the sign of a crossing is the sign of the determinant of (direction of the
upper strand, direction of the lower strand).  The diagram code of a code whose arcs can be drawn
in the plane is built in `Canon.Lemmas.Reidemeister.GaussCodePD`.

These are auxiliary objects for proofs about diagrams read off curves in space; they are not
notions of their own.
-/

namespace Reidemeister

/-- A signed Gauss code on the set `C` of crossings.  The passages are the pairs `(c, b)`, where
`b = true` stands for the upper strand at the crossing `c` and `b = false` for the lower one. -/
structure GaussCode (C : Type*) where
  /-- The passage met next along the oriented component. -/
  nxt : Equiv.Perm (C × Bool)
  /-- The sign of a crossing: `true` for a positive crossing. -/
  sgn : C → Bool
  /-- The number of components without crossings. -/
  loops : ℕ

namespace GaussCode

variable {C C' : Type*}

/-- Two signed Gauss codes with the same data are equal. -/
@[ext] theorem ext {G G' : GaussCode C} (h1 : G.nxt = G'.nxt) (h2 : G.sgn = G'.sgn)
    (h3 : G.loops = G'.loops) : G = G' := by
  cases G; cases G'; simp_all

/-- Transport of a signed Gauss code along a bijection of the sets of crossings. -/
def map (G : GaussCode C) (e : C ≃ C') : GaussCode C' where
  nxt := ((e.prodCongr (Equiv.refl Bool)).symm.trans G.nxt).trans (e.prodCongr (Equiv.refl Bool))
  sgn c := G.sgn (e.symm c)
  loops := G.loops

/-- The successor of a passage in a renamed signed Gauss code. -/
@[simp] theorem map_nxt (G : GaussCode C) (e : C ≃ C') (p : C' × Bool) :
    (G.map e).nxt p = ((e (G.nxt (e.symm p.1, p.2)).1), (G.nxt (e.symm p.1, p.2)).2) := rfl

/-- The predecessor of a passage in a renamed signed Gauss code. -/
@[simp] theorem map_nxt_symm (G : GaussCode C) (e : C ≃ C') (p : C' × Bool) :
    (G.map e).nxt.symm p =
      ((e (G.nxt.symm (e.symm p.1, p.2)).1), (G.nxt.symm (e.symm p.1, p.2)).2) := rfl

/-- The sign of a crossing of a renamed signed Gauss code. -/
@[simp] theorem map_sgn (G : GaussCode C) (e : C ≃ C') (c : C') :
    (G.map e).sgn c = G.sgn (e.symm c) := rfl

/-- Renaming the crossings keeps the number of components without crossings. -/
@[simp] theorem map_loops (G : GaussCode C) (e : C ≃ C') : (G.map e).loops = G.loops := rfl

/-- Two signed Gauss codes that differ by a renaming of the crossings. -/
def Iso (G : GaussCode C) (G' : GaussCode C') : Prop := ∃ e : C ≃ C', G' = G.map e

/-! ### Darts of a crossing -/

/-- The dart at which a strand arrives at a crossing of sign `s`: dart `0` for the lower strand,
dart `3` (positive crossing) or `1` (negative crossing) for the upper strand. -/
def inSlot (s o : Bool) : ZMod 4 := if o then (if s then 3 else 1) else 0

/-- The dart at which a strand leaves a crossing of sign `s`: dart `2` for the lower strand,
dart `1` (positive crossing) or `3` (negative crossing) for the upper strand. -/
def outSlot (s o : Bool) : ZMod 4 := if o then (if s then 1 else 3) else 2

/-- Whether the dart `i` at a crossing of sign `s` lies on the upper strand. -/
def slotUpper (i : ZMod 4) : Bool := decide (i = 1 ∨ i = 3)

/-- Whether the strand leaves a crossing of sign `s` at the dart `i`. -/
def slotOut (s : Bool) (i : ZMod 4) : Bool :=
  if i = 0 then false else if i = 2 then true else if i = 1 then s else !s

/-- The arrival slot of a strand lies on that strand. -/
theorem slotUpper_inSlot (s o : Bool) : slotUpper (inSlot s o) = o := by
  revert s o; decide

/-- The departure slot of a strand lies on that strand. -/
theorem slotUpper_outSlot (s o : Bool) : slotUpper (outSlot s o) = o := by
  revert s o; decide

/-- The strand does not leave the crossing at its arrival slot. -/
theorem slotOut_inSlot (s o : Bool) : slotOut s (inSlot s o) = false := by
  revert s o; decide

/-- The strand leaves the crossing at its departure slot. -/
theorem slotOut_outSlot (s o : Bool) : slotOut s (outSlot s o) = true := by
  revert s o; decide

/-- A slot at which the strand arrives is the arrival slot of its strand. -/
theorem inSlot_slotUpper (s : Bool) (i : ZMod 4) (h : slotOut s i = false) :
    inSlot s (slotUpper i) = i := by
  revert s i; decide

/-- A slot at which the strand leaves is the departure slot of its strand. -/
theorem outSlot_slotUpper (s : Bool) (i : ZMod 4) (h : slotOut s i = true) :
    outSlot s (slotUpper i) = i := by
  revert s i; decide

/-- No slot is both an arrival slot and a departure slot. -/
theorem inSlot_ne_outSlot (s o o' : Bool) : inSlot s o ≠ outSlot s o' := by
  revert s o o'; decide

/-- The departure slot of a strand is opposite to its arrival slot. -/
theorem outSlot_add_two (s o : Bool) : outSlot s o = inSlot s o + 2 := by
  revert s o; decide

/-- The arrival slot of a strand is opposite to its departure slot. -/
theorem inSlot_add_two (s o : Bool) : inSlot s o = outSlot s o + 2 := by
  revert s o; decide

/-! ### The arcs of a signed Gauss code -/

variable {n : ℕ}

/-- The dart at which the passage `p` arrives at its crossing. -/
def inDart (G : GaussCode (Fin n)) (p : Fin n × Bool) : Fin n × ZMod 4 :=
  (p.1, inSlot (G.sgn p.1) p.2)

/-- The dart at which the passage `p` leaves its crossing. -/
def outDart (G : GaussCode (Fin n)) (p : Fin n × Bool) : Fin n × ZMod 4 :=
  (p.1, outSlot (G.sgn p.1) p.2)

/-- The passage on which a dart lies. -/
def dartPassage (d : Fin n × ZMod 4) : Fin n × Bool := (d.1, slotUpper d.2)

/-- Whether the strand leaves its crossing at the dart `d`. -/
def dartOut (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : Bool := slotOut (G.sgn d.1) d.2

/-- The arcs of the diagram of a signed Gauss code: the dart at which a passage leaves its crossing
is joined to the dart at which the next passage arrives at its crossing. -/
def edge (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : Fin n × ZMod 4 :=
  if G.dartOut d then G.inDart (G.nxt (dartPassage d)) else G.outDart (G.nxt.symm (dartPassage d))

/-- The arrival dart of a passage belongs to this passage. -/
@[simp] theorem dartPassage_inDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    dartPassage (G.inDart p) = p := by
  simp [dartPassage, inDart, slotUpper_inSlot]

/-- The departure dart of a passage belongs to this passage. -/
@[simp] theorem dartPassage_outDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    dartPassage (G.outDart p) = p := by
  simp [dartPassage, outDart, slotUpper_outSlot]

/-- The strand does not leave the crossing at the arrival dart of a passage. -/
@[simp] theorem dartOut_inDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.dartOut (G.inDart p) = false := by
  simp [dartOut, inDart, slotOut_inSlot]

/-- The strand leaves the crossing at the departure dart of a passage. -/
@[simp] theorem dartOut_outDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.dartOut (G.outDart p) = true := by
  simp [dartOut, outDart, slotOut_outSlot]

/-- A dart at which the strand arrives is the arrival dart of its passage. -/
theorem inDart_dartPassage (G : GaussCode (Fin n)) (d : Fin n × ZMod 4)
    (h : G.dartOut d = false) : G.inDart (dartPassage d) = d := by
  obtain ⟨c, i⟩ := d
  simp only [inDart, dartPassage]
  exact congrArg (Prod.mk c) (inSlot_slotUpper _ _ h)

/-- A dart at which the strand leaves is the departure dart of its passage. -/
theorem outDart_dartPassage (G : GaussCode (Fin n)) (d : Fin n × ZMod 4)
    (h : G.dartOut d = true) : G.outDart (dartPassage d) = d := by
  obtain ⟨c, i⟩ := d
  simp only [outDart, dartPassage]
  exact congrArg (Prod.mk c) (outSlot_slotUpper _ _ h)

/-- The arc leaving a crossing along the passage `p` arrives at the next passage. -/
@[simp] theorem edge_outDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.edge (G.outDart p) = G.inDart (G.nxt p) := by
  simp [edge]

/-- The arc arriving at a crossing along the passage `p` comes from the previous passage. -/
@[simp] theorem edge_inDart (G : GaussCode (Fin n)) (p : Fin n × Bool) :
    G.edge (G.inDart p) = G.outDart (G.nxt.symm p) := by
  simp [edge]

/-- The arc that starts at the far end of an arc leads back. -/
theorem edge_edge (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : G.edge (G.edge d) = d := by
  cases h : G.dartOut d
  · rw [← G.inDart_dartPassage d h]
    simp
  · rw [← G.outDart_dartPassage d h]
    simp

/-- An arrival dart is never a departure dart. -/
theorem inDart_ne_outDart (G : GaussCode (Fin n)) (p q : Fin n × Bool) :
    G.inDart p ≠ G.outDart q := by
  intro h
  have h1 : (G.inDart p).1 = (G.outDart q).1 := congrArg Prod.fst h
  have h2 : (G.inDart p).2 = (G.outDart q).2 := congrArg Prod.snd h
  simp only [inDart, outDart] at h1 h2
  rw [← h1] at h2
  exact inSlot_ne_outSlot _ _ _ h2

/-- The two ends of an arc are different darts. -/
theorem edge_ne (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) : G.edge d ≠ d := by
  cases h : G.dartOut d
  · rw [← G.inDart_dartPassage d h, edge_inDart]
    exact (G.inDart_ne_outDart _ _).symm
  · rw [← G.outDart_dartPassage d h, edge_outDart]
    exact G.inDart_ne_outDart _ _

/-- An arc leaves one of its ends and arrives at the other. -/
theorem dartOut_edge (G : GaussCode (Fin n)) (d : Fin n × ZMod 4) :
    G.dartOut (G.edge d) = !G.dartOut d := by
  cases h : G.dartOut d
  · rw [← G.inDart_dartPassage d h]
    simp
  · rw [← G.outDart_dartPassage d h]
    simp

end GaussCode

end Reidemeister

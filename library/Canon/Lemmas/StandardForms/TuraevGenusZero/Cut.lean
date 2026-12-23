/-
Two-cuts of a diagram code and the code with one side of a cut turned over.
-/
import Canon.Lemmas.Diagram.Iso

/-!
# Two-cuts and turning one side over

A set of crossings of a code, given by its indicator `S`, is a two-cut when exactly two arcs join
it to the other crossings.  The side `S` is then a tangle with two ends, and the diagram is a
connected sum along it.  Turning this side over about the line through its two ends reflects the
cyclic order of the four darts at each of its crossings and exchanges over and under there.

* `StandardForms.TuraevGenusZero.IsTwoCut`: a set of crossings with two boundary arcs.
* `StandardForms.TuraevGenusZero.flipDart`, `flipEdge`, `flipOver`: darts, arcs and over strands
  after the crossings with `X c = true` have been turned over.
* `StandardForms.TuraevGenusZero.flipped`: the code with these data, when it is planar.
* `StandardForms.TuraevGenusZero.flipOrientation`: the directions carried over.
-/

open Diagram

namespace StandardForms.TuraevGenusZero

/-- The crossings `c` with `S c = true` form a two-cut of `D`: the arcs between them and the
other crossings are the two arcs from the darts `p` and `q`, which lie outside. -/
structure IsTwoCut (D : PD) (S : D.Crossing → Bool) (p q : D.Dart) : Prop where
  /-- The dart `p` lies outside. -/
  outside_left : S p.1 = false
  /-- The dart `q` lies outside. -/
  outside_right : S q.1 = false
  /-- The arc from `p` ends inside. -/
  inside_left : S (D.edge p).1 = true
  /-- The arc from `q` ends inside. -/
  inside_right : S (D.edge q).1 = true
  /-- The two arcs are different. -/
  ne : p ≠ q
  /-- No other arc crosses the boundary. -/
  boundary : ∀ d : D.Dart, S d.1 = false → S (D.edge d).1 = true → d = p ∨ d = q

variable {D : PD}

/-- The dart in the position of `d` after the crossings with `X c = true` have been turned over:
there the cyclic order is reversed, the dart `0` being kept. -/
def flipDart (X : D.Crossing → Bool) (d : D.Dart) : D.Dart :=
  (d.1, if X d.1 then -d.2 else d.2)

/-- The arcs after the crossings with `X c = true` have been turned over. -/
def flipEdge (D : PD) (X : D.Crossing → Bool) (d : D.Dart) : D.Dart :=
  flipDart X (D.edge (flipDart X d))

/-- Over and under after the crossings with `X c = true` have been turned over: they are
exchanged at these crossings. -/
def flipOver (D : PD) (X : D.Crossing → Bool) (d : D.Dart) : Bool :=
  D.isOver (flipDart X d) ^^ X d.1

/-- Turning over twice gives the dart back. -/
theorem flipDart_flipDart (X : D.Crossing → Bool) (d : D.Dart) :
    flipDart X (flipDart X d) = d := by
  obtain ⟨c, i⟩ := d
  simp only [flipDart]
  cases X c <;> simp

/-- Turning over is injective. -/
theorem flipDart_injective (X : D.Crossing → Bool) : Function.Injective (flipDart X) :=
  Function.LeftInverse.injective (flipDart_flipDart X)

/-- Turning over two sets of crossings in turn turns over their symmetric difference. -/
theorem flipDart_comp (X Y : D.Crossing → Bool) (d : D.Dart) :
    flipDart X (flipDart Y d) = flipDart (fun c => X c ^^ Y c) d := by
  obtain ⟨c, i⟩ := d
  simp only [flipDart]
  cases X c <;> cases Y c <;> simp

/-- The arcs after turning over pair the darts. -/
theorem flipEdge_flipEdge (X : D.Crossing → Bool) (d : D.Dart) :
    flipEdge D X (flipEdge D X d) = d := by
  simp [flipEdge, flipDart_flipDart, D.edge_edge]

/-- An arc after turning over has two different ends. -/
theorem flipEdge_ne (X : D.Crossing → Bool) (d : D.Dart) : flipEdge D X d ≠ d := by
  intro h
  refine D.edge_ne (flipDart X d) ?_
  conv_rhs => rw [← h]
  rw [flipEdge, flipDart_flipDart]

/-- Over and under still alternate around a crossing. -/
theorem flipOver_rot (X : D.Crossing → Bool) (c : D.Crossing) (i : ZMod 4) :
    flipOver D X (c, i + 1) = !flipOver D X (c, i) := by
  simp only [flipOver, flipDart]
  cases X c
  · simp [D.isOver_rot c i]
  · have h : -(i + 1) = -i - 1 := by ring
    simp [h, D.isOver_sub_one c (-i)]

/-- The code `D` with the crossings `X c = true` turned over, when it is planar. -/
def flipped (D : PD) (X : D.Crossing → Bool) (h : IsPlanarPairing (flipEdge D X)) : PD where
  numCrossings := D.numCrossings
  edge := flipEdge D X
  edge_edge := flipEdge_flipEdge X
  edge_ne := flipEdge_ne X
  isOver := flipOver D X
  isOver_rot := flipOver_rot X
  loops := D.loops
  planar := ⟨h⟩

/-- The directions of the strands carried over to the code with crossings turned over. -/
def flipOrientation (o : D.Orientation) (X : D.Crossing → Bool)
    (h : IsPlanarPairing (flipEdge D X)) : (flipped D X h).Orientation where
  out d := o.out (flipDart X d)
  out_edge d := by
    show o.out (flipDart X (flipDart X (D.edge (flipDart X d)))) = !o.out (flipDart X d)
    rw [flipDart_flipDart, o.out_edge]
  out_opp d := by
    show o.out (flipDart X (d.1, d.2 + 2)) = !o.out (flipDart X d)
    have key : ∀ i : ZMod 4, -(i + 2) = -i + 2 := by decide
    have e : flipDart X (d.1, d.2 + 2) = D.opp (flipDart X d) := by
      obtain ⟨c, i⟩ := d
      simp only [flipDart, Diagram.PD.opp]
      cases X c <;> simp [key]
    rw [e, o.out_opp]
  loopDir := o.loopDir

/-- A two-cut seen from the other side. -/
theorem IsTwoCut.compl {S : D.Crossing → Bool} {p q : D.Dart} (h : IsTwoCut D S p q) :
    IsTwoCut D (fun c => !S c) (D.edge q) (D.edge p) where
  outside_left := by simp [h.inside_right]
  outside_right := by simp [h.inside_left]
  inside_left := by simp [D.edge_edge, h.outside_right]
  inside_right := by simp [D.edge_edge, h.outside_left]
  ne e := h.ne (by simpa [D.edge_edge] using (congrArg D.edge e).symm)
  boundary d h₁ h₂ := by
    simp only [Bool.not_eq_false', Bool.not_eq_true'] at h₁ h₂
    rcases h.boundary (D.edge d) h₂ (by rw [D.edge_edge]; exact h₁) with e | e
    · exact Or.inr (by rw [← e, D.edge_edge])
    · exact Or.inl (by rw [← e, D.edge_edge])

/-- The two ends of a two-cut may be exchanged. -/
theorem IsTwoCut.symm {S : D.Crossing → Bool} {p q : D.Dart} (h : IsTwoCut D S p q) :
    IsTwoCut D S q p :=
  ⟨h.outside_right, h.outside_left, h.inside_right, h.inside_left, h.ne.symm,
    fun d h₁ h₂ => (h.boundary d h₁ h₂).symm⟩

end StandardForms.TuraevGenusZero

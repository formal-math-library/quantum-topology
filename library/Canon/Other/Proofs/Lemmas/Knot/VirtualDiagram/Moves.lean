import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation

/-!
# Moves of paired points

All points and circles stay fixed along the moves. Two moves erase crossings, two move crossings
to neighbouring points: a crossing slides onto a neighbouring point on no crossing, or the three
crossings of a triangle change places along its three strands.
-/

noncomputable section

open Equiv (swap)

namespace Canon.PairedPoints

variable {Q : Type*} [DecidableEq Q] (G G' : PairedPoints Q) (τ : Equiv.Perm Q)

/-- The same crossings, the two diagrams differing at most in what they record at the points on no
crossing. -/
structure SameCrossings : Prop where
  mate_eq : G'.mate = G.mate
  over_eq : ∀ q, G.mate q ≠ q → G'.over q = G.over q
  positive_eq : ∀ q, G.mate q ≠ q → G'.positive q = G.positive q

/-- `G'` is `G` with the crossings of the visits in `S` erased. -/
structure ErasesVisits (S : Finset Q) : Prop where
  mate_mem : ∀ q, G.mate q ∈ S ↔ q ∈ S
  mate_eq : ∀ q, G'.mate q = if q ∈ S then q else G.mate q
  over_eq : G'.over = G.over
  positive_eq : G'.positive = G.positive

/-- `G'` is `G` with its crossings moved by an involution of the points. -/
structure MovedBy (s : Q → Q) : Prop where
  involutive : Function.Involutive s
  mate_eq : ∀ q, G'.mate q = s (G.mate (s q))
  over_eq : ∀ q, G'.over q = G.over (s q)
  positive_eq : ∀ q, G'.positive q = G.positive (s q)

/-- The diagram with its crossings moved by an involution of the points. -/
def moved (A : PairedPoints Q) (s : Q → Q) (hs : Function.Involutive s) : PairedPoints Q :=
  ⟨fun q => s (A.mate (s q)), fun q => A.over (s q), fun q => A.positive (s q),
    fun q => by rw [hs, A.mate_mate, hs],
    fun q hq => by rw [hs]; exact A.over_mate _ fun h => hq (by rw [h, hs]),
    fun q => by rw [hs, A.positive_mate]⟩

omit [DecidableEq Q] in
/-- The moved diagram is moved by the involution. -/
lemma movedBy_moved (A : PairedPoints Q) {s : Q → Q} (hs : Function.Involutive s) :
    A.MovedBy (A.moved s hs) s :=
  ⟨hs, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- The first move, in its reducing direction, at the visit `t`: the next point is its mate. -/
structure KinkData (t : Q) : Prop where
  next_ne : τ t ≠ t
  mate_eq : G.mate t = τ t
  erases : G.ErasesVisits G' {t, τ t}

/-- The second move, in its reducing direction, at two neighbouring upper visits with opposite
signs whose lower visits are neighbours in either order. -/
structure BigonData (t : Q) : Prop where
  mate_ne : G.mate t ≠ t
  mate_next_ne : G.mate (τ t) ≠ τ t
  over_eq : G.over t = true
  over_next : G.over (τ t) = true
  positive_ne : G.positive (τ t) ≠ G.positive t
  lower : τ (G.mate t) = G.mate (τ t) ∨ τ (G.mate (τ t)) = G.mate t
  erases : G.ErasesVisits G' {t, τ t, G.mate t, G.mate (τ t)}

/-- A crossing slides from the visit `q` to the next point, which lies on no crossing. -/
structure SlideData (q : Q) : Prop where
  mate_ne : G.mate q ≠ q
  mate_next : G.mate (τ q) = τ q
  moved : G.MovedBy G' (swap q (τ q))

/-- Whether the first of two points is followed by the second, or the second by the first,
according to the Boolean. -/
def InOrder (o : Bool) (a b : Q) : Prop := if o then τ a = b else τ b = a

/-- The third move at three upper visits: `x` of the top strand over the middle one, `y` of the
top over the bottom one and `z` of the middle over the bottom one, in neighbouring pairs along the
three strands in the orders `oT`, `oM`, `oB`, with the signs of three straight strands. -/
structure TriangleData (x y z : Q) (oT oM oB : Bool) : Prop where
  over_x : G.over x = true
  over_y : G.over y = true
  over_z : G.over z = true
  mate_x : G.mate x ≠ x
  mate_y : G.mate y ≠ y
  mate_z : G.mate z ≠ z
  ne_xy : x ≠ y
  ne_xz : x ≠ z
  ne_yz : y ≠ z
  top : InOrder τ oT x y
  middle : InOrder τ oM (G.mate x) z
  bottom : InOrder τ oB (G.mate y) (G.mate z)
  sign_top : oM = oB ↔ G.positive x = G.positive y
  sign_middle : oT = oM ↔ G.positive y = G.positive z
  moved : G.MovedBy G' (swap x y * swap (G.mate x) z * swap (G.mate y) (G.mate z) : Equiv.Perm Q)

/-- One step between paired points on the same circles. -/
def Step : Prop :=
  G.SameCrossings G' ∨ (∃ t, G.KinkData G' τ t) ∨ (∃ t, G.BigonData G' τ t) ∨
    (∃ q, G.SlideData G' τ q) ∨ ∃ x y z oT oM oB, G.TriangleData G' τ x y z oT oM oB

/-- A step in either direction. -/
def Adjacent : Prop := G.Step G' τ ∨ G'.Step G τ

end Canon.PairedPoints

/-
Reidemeister moves on tangle diagram codes.
-/
import Canon.Lemmas.Tangle.Raw.Basic
import Canon.Diagram.Reidemeister

/-!
# Reidemeister moves on tangle diagram codes

The three Reidemeister moves for the codes `TangleB.RawPD a b` of tangle diagrams, with the
directions of the strands carried along.  They are the moves of `Canon.Diagram.Reidemeister` for
link diagram codes, with end points added: an end point is never moved, renamed or erased.

A move is recognised by a small face of the larger diagram: a face with one side (a curl), a face
with two sides at whose two crossings the same strand is in front (a bigon), or a face with three
sides whose three strands lie in three layers (a triangle).  Removing a curl or a bigon pulls the
strands straight through the crossings involved; moving a strand across a triangle exchanges,
along each of the three strands, its two crossings.

## Main definitions

* `TangleB.RawPD.straightened`, `TangleB.RawPD.closedStrands`, `TangleB.RawPD.ErasesVia`: a code
  with some crossings erased.
* `TangleB.RawPD.IsoCarrying`: two codes with directions differ by a relabelling.
* `TangleB.RawPD.AddsOrientedCurl`, `TangleB.RawPD.AddsOrientedBigon`,
  `TangleB.RawPD.FlipsOrientedTriangle`: the three moves between oriented codes.
* `TangleB.RawPD.IsCodeMove`: a relabelling or one move.
* `TangleB.RawPD.Orientation.flipTriangle`: the directions of an oriented code are directions of
  the code with a triangle flipped.
-/

namespace TangleB

namespace RawPD

variable {a b : ℕ}

/-- The next end counterclockwise at the same crossing. -/
def rot (D : RawPD a b) (x : D.Crossing × ZMod 4) : D.Crossing × ZMod 4 := (x.1, x.2 + 1)

/-- The arcs of `D` after the strands through the crossings of the list `cs` have been pulled
straight: at each crossing `c` of the list the two ends of each strand, `(c, 0)` with `(c, 2)` and
`(c, 1)` with `(c, 3)`, are paired with each other, and the arcs that ended there are joined into
one arc.  The list is worked off from its last entry to its first. -/
def straightened (D : RawPD a b) : List D.Crossing → D.Dart → D.Dart
  | [] => D.edge
  | c :: cs => Diagram.detach
      (Diagram.detach (D.straightened cs) (Sum.inl (c, 0)) (Sum.inl (c, 2)))
      (Sum.inl (c, 1)) (Sum.inl (c, 3))

/-- The number of strands that close up into a circle without crossings when the strands through
the crossings of the list `cs` are pulled straight. -/
def closedStrands (D : RawPD a b) : List D.Crossing → ℕ
  | [] => 0
  | c :: cs => D.closedStrands cs
      + (if D.straightened cs (Sum.inl (c, 0)) = Sum.inl (c, 2) then 1 else 0)
      + (if Diagram.detach (D.straightened cs) (Sum.inl (c, 0)) (Sum.inl (c, 2)) (Sum.inl (c, 1)) =
          Sum.inl (c, 3) then 1 else 0)

/-- Nothing straightened closes no strand. -/
theorem closedStrands_nil (D : RawPD a b) : D.closedStrands [] = 0 := by
  rw [closedStrands]

/-- The map of darts given by a map `f` of crossings and a rotation `r x` of the labels of the
four ends at each crossing `x`; the end points of the diagram are kept. -/
def dartMap {D D' : RawPD a b} (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) :
    D.Dart → D'.Dart
  | Sum.inl x => Sum.inl (f x.1, x.2 + r x.1)
  | Sum.inr p => Sum.inr p

/-- The diagram `D` is the diagram `D'` with the crossings of the list `cs` erased, every strand
being pulled straight through them, by the relabelling `f`, `r`: the crossings of `D` are matched
by `f` with the crossings of `D'` outside the list, the labels of the four ends at each crossing
being rotated by `r`, and the end points with themselves; arcs of `D` correspond to the arcs of
`D'` pulled straight, strands in front to strands in front; and each strand of `D'` that closes
up gives a component of `D` without crossings. -/
def ErasesVia (D' : RawPD a b) (cs : List D'.Crossing) (D : RawPD a b)
    (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4) : Prop :=
  D.loops = D'.loops + D'.closedStrands cs ∧
    Function.Injective f ∧ (∀ c, c ∈ cs ↔ ∀ x, f x ≠ c) ∧
    (∀ d, D'.straightened cs (dartMap f r d) = dartMap f r (D.edge d)) ∧
    ∀ x : D.Crossing × ZMod 4, D'.isOver (f x.1, x.2 + r x.1) = D.isOver x

/-- The diagram `D` with the directions `dir` on its darts is the diagram `D'` with the
directions `dir'` and with the crossings of the list `cs` erased: the relabelling which matches
the crossings of `D` with the remaining crossings of `D'` carries directions to directions. -/
def ErasesCarrying (D' : RawPD a b) (cs : List D'.Crossing) (D : RawPD a b) (dir' : D'.Dart → Bool)
    (dir : D.Dart → Bool) : Prop :=
  ∃ (f : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4),
    D'.ErasesVia cs D f r ∧ ∀ d, dir' (dartMap f r d) = dir d

/-- The diagrams `D` and `D'`, with directions `dir` and `dir'` on their darts, differ by a
relabelling: a bijection `e` of the crossings together with a rotation `r c` of the labels of the
four ends at each crossing, the end points being kept, which carries arcs to arcs, strands in
front to strands in front and directions to directions; and the two diagrams have the same number
of components without crossings. -/
def IsoCarrying (D D' : RawPD a b) (dir : D.Dart → Bool) (dir' : D'.Dart → Bool) : Prop :=
  D.loops = D'.loops ∧ ∃ (e : D.Crossing ≃ D'.Crossing) (r : D.Crossing → ZMod 4),
    (∀ d, D'.edge (dartMap e r d) = dartMap e r (D.edge d)) ∧
    (∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + r x.1) = D.isOver x) ∧
    ∀ d, dir' (dartMap e r d) = dir d

/-- The oriented diagram `Y` is the oriented diagram `X` with a curl added, the directions of the
strands being kept: an arc of `Y` joins the end `d` at a crossing to the next end counterclockwise
at the same crossing, so that it bounds a face with one side, and `X` is `Y` with this crossing
erased.  The loop is passed counterclockwise when the strand leaves the crossing at `d`. -/
def AddsOrientedCurl (X Y : Σ D : RawPD a b, D.Orientation) : Prop :=
  ∃ d : Y.1.Crossing × ZMod 4, Y.1.edge (Sum.inl d) = Sum.inl (Y.1.rot d) ∧
    Y.1.ErasesCarrying [d.1] X.1 Y.2.out X.2.out

/-- The oriented diagram `X` is the oriented diagram `Y` with a bigon removed, the directions of
the strands being kept: two different crossings of `Y` are joined by two arcs which bound a face
with two sides (the arc leaving at the end after `p` ends at `q`, and the arc leaving at the end
after `q` ends at `p`), the strand along the side that ends at `p` is in front at both crossings,
and `X` is `Y` with the two crossings erased. -/
def AddsOrientedBigon (X Y : Σ D : RawPD a b, D.Orientation) : Prop :=
  ∃ p q : Y.1.Crossing × ZMod 4, p.1 ≠ q.1 ∧
    Y.1.edge (Sum.inl (Y.1.rot p)) = Sum.inl q ∧ Y.1.edge (Sum.inl (Y.1.rot q)) = Sum.inl p ∧
    Y.1.isOver p = true ∧ Y.1.isOver q = false ∧
    Y.1.ErasesCarrying [p.1, q.1] X.1 Y.2.out X.2.out

/-- The exchange of passages at a triangle with corners at the ends `p`, `q`, `s`: for each of
the three strands bounding the triangle, an end of the strand at one of its two crossings is
exchanged with the end of the same strand that points the same way at the other crossing. -/
def trianglePerm (D : RawPD a b) (p q s : D.Crossing × ZMod 4) : Equiv.Perm D.Dart :=
  Equiv.swap (Sum.inl (D.rot p)) (Sum.inl (D.opp q)) *
    Equiv.swap (Sum.inl (D.opp (D.rot p))) (Sum.inl q) *
    Equiv.swap (Sum.inl (D.rot q)) (Sum.inl (D.opp s)) *
    Equiv.swap (Sum.inl (D.opp (D.rot q))) (Sum.inl s) *
    Equiv.swap (Sum.inl (D.rot s)) (Sum.inl (D.opp p)) *
    Equiv.swap (Sum.inl (D.opp (D.rot s))) (Sum.inl p)

/-- The diagram `D` with a strand moved across the triangle with corners at the ends `p`, `q`,
`s`: along each of the three strands that bound the triangle, the passages through its two
crossings are exchanged.  The crossings keep their labels and their strands in front. -/
@[reducible]
def flipTriangle (D : RawPD a b) (p q s : D.Crossing × ZMod 4) : RawPD a b :=
  { D with
    edge := fun d => D.trianglePerm p q s (D.edge ((D.trianglePerm p q s).symm d))
    edge_edge := fun d => by
      rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
    edge_ne := fun d h =>
      D.edge_ne _ ((D.trianglePerm p q s).eq_symm_apply.mpr h) }

/-- The oriented diagram `Y` is the oriented diagram `X` with a strand moved across a crossing,
the directions of the strands being kept: three different crossings of `X` are joined by three
arcs which bound a face with three sides (the arc leaving at the end after `p` ends at `q`, the
one leaving at the end after `q` ends at `s`, and the one leaving at the end after `s` ends at
`p`), the strand along the side that ends at `p` is in front of the other two, and `Y` is, up to
a relabelling, `X` with the triangle flipped. -/
def FlipsOrientedTriangle (X Y : Σ D : RawPD a b, D.Orientation) : Prop :=
  ∃ p q s : X.1.Crossing × ZMod 4, p.1 ≠ q.1 ∧ q.1 ≠ s.1 ∧ p.1 ≠ s.1 ∧
    X.1.edge (Sum.inl (X.1.rot p)) = Sum.inl q ∧ X.1.edge (Sum.inl (X.1.rot q)) = Sum.inl s ∧
    X.1.edge (Sum.inl (X.1.rot s)) = Sum.inl p ∧
    X.1.isOver p = true ∧ X.1.isOver s = false ∧
    IsoCarrying (X.1.flipTriangle p q s) Y.1 X.2.out Y.2.out

/-- The oriented diagrams `X` and `Y` differ by a relabelling, or `Y` is `X` with a curl added,
with one strand pushed over another, or with a strand moved across a crossing; the directions of
the strands are kept, and those of the components without crossings play no role. -/
def IsCodeMove (X Y : Σ D : RawPD a b, D.Orientation) : Prop :=
  IsoCarrying X.1 Y.1 X.2.out Y.2.out ∨ AddsOrientedCurl X Y ∨ AddsOrientedBigon X Y ∨
    FlipsOrientedTriangle X Y

/-- A relabelling, and each of the three moves, keeps the directions at the end points. -/
theorem IsCodeMove.out_inr {X Y : Σ D : RawPD a b, D.Orientation} (h : IsCodeMove X Y)
    (p : Fin a ⊕ Fin b) : Y.2.out (Sum.inr p) = X.2.out (Sum.inr p) := by
  rcases h with ⟨-, e, r, -, -, h⟩ | ⟨d, -, f, r, -, h⟩ | ⟨p', q, -, -, -, -, -, f, r, -, h⟩ |
    ⟨p', q, s, -, -, -, -, -, -, -, -, -, e, r, -, -, h⟩
  · exact h (Sum.inr p)
  · exact h (Sum.inr p)
  · exact h (Sum.inr p)
  · exact h (Sum.inr p)

/-- Exchanging two darts with the same direction keeps the directions. -/
theorem Orientation.out_swap {D : RawPD a b} (o : D.Orientation) {d e : D.Dart}
    (h : o.out d = o.out e) (f : D.Dart) : o.out (Equiv.swap d e f) = o.out f := by
  rw [Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- The exchange of passages at a triangle keeps the directions. -/
theorem Orientation.out_trianglePerm {D : RawPD a b} (o : D.Orientation)
    {p q s : D.Crossing × ZMod 4} (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl s) (h₃ : D.edge (Sum.inl (D.rot s)) = Sum.inl p)
    (d : D.Dart) : o.out (D.trianglePerm p q s d) = o.out d := by
  have key : ∀ {x y : D.Crossing × ZMod 4}, D.edge (Sum.inl (D.rot x)) = Sum.inl y →
      o.out (Sum.inl (D.rot x)) = o.out (Sum.inl (D.opp y)) ∧
        o.out (Sum.inl (D.opp (D.rot x))) = o.out (Sum.inl y) := by
    intro x y h
    have h' := o.out_edge (Sum.inl (D.rot x))
    rw [h] at h'
    rw [o.out_opp, o.out_opp, h']
    simp
  simp only [trianglePerm, Equiv.Perm.mul_apply]
  rw [o.out_swap (key h₁).1, o.out_swap (key h₁).2, o.out_swap (key h₂).1, o.out_swap (key h₂).2,
    o.out_swap (key h₃).1, o.out_swap (key h₃).2]

/-- The directions of an oriented diagram are directions of the diagram with a strand moved
across a triangle. -/
def Orientation.flipTriangle {D : RawPD a b} (o : D.Orientation) {p q s : D.Crossing × ZMod 4}
    (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q) (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl s)
    (h₃ : D.edge (Sum.inl (D.rot s)) = Sum.inl p) : (D.flipTriangle p q s).Orientation where
  out := o.out
  out_edge d := by
    change o.out (D.trianglePerm p q s (D.edge ((D.trianglePerm p q s).symm d))) = !o.out d
    rw [o.out_trianglePerm h₁ h₂ h₃, o.out_edge]
    conv_rhs => rw [← (D.trianglePerm p q s).apply_symm_apply d, o.out_trianglePerm h₁ h₂ h₃]
  out_opp := o.out_opp
  loopDir := o.loopDir

end RawPD

end TangleB

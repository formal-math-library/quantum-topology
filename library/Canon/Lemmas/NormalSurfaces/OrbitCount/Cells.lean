/-
The pieces of a surface in partially glued tetrahedra, as counted by orbits.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.GroupTheory.Perm.Sign

/-!
# Pieces, their arcs and their weights

The coordinates `x` count the pieces of ten types in each tetrahedron of a partial gluing; a piece
is `(t, k, j)` with `j < x (t, k)`, and `NormalSurface.pieceLayer` numbers its arcs as for gluings
of all faces.  Two pieces are adjacent when they share an arc on a pair of glued faces.  The Euler
characteristic of a component is a sum of weights that are constant on each type: every edge
class is read in one chosen edge of a tetrahedron, every arc on a pair of glued faces in the
first face of the pair.  A component is orientable when its pieces can be given signs that change
across an arc as `flips` says.

## Main definitions

* `OrbitCount.Adjacent`, `OrbitCount.SameComponent`: pieces that share an arc, and components.
* `OrbitCount.IsEdgeChoice`: one oriented edge for each edge class, up to reversal.
* `OrbitCount.eulerWeight`, `OrbitCount.componentEuler`: the Euler characteristic.
* `OrbitCount.IsOrientableComponent`: the signs exist.
-/

namespace NormalSurfaces.OrbitCount

open NormalSurface

variable {n : ℕ} (G : PartialGluing n) (x : Fin n × Fin 10 → ℕ)

/-- A piece: a tetrahedron, a type and a number. -/
abbrev Piece (n : ℕ) : Type := Fin n × Fin 10 × ℕ

/-- All pieces of the coordinates. -/
def allPieces : Finset (Piece n) :=
  (Finset.univ : Finset (Fin n × Fin 10)).biUnion fun p =>
    (Finset.range (x p)).image fun j => (p.1, p.2, j)

/-- The corner `b` of a tetrahedron is off the marked side of the type `k`: the marked side of a
triangle is its corner, that of a square holds the corner `0`, and that of an octagon the ends of
the edge through `0` that it meets twice. -/
def offSide (k : Fin 10) (b : Fin 4) : Bool :=
  !decide (k.val = b.val ∨ (4 ≤ k.val ∧ b.val = 0) ∨ (4 ≤ k.val ∧ k.val < 7 ∧ b.val = k.val - 3) ∨
    (7 ≤ k.val ∧ b.val = k.val - 6))

/-- The pieces `p` and `q` share an arc: the arc numbered `i` at the corner `b` of the glued face
`a` of the tetrahedron of `p`. -/
def SharesArc (p q : Piece n) (a b : Fin 4) (i : ℕ) : Prop :=
  ∃ (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)),
    G.pairing (p.1, a) = some (f, σ) ∧ b ≠ a ∧ IsPieceArc x p a b i ∧ q.1 = f.1 ∧
      IsPieceArc x q f.2 (σ b) i

variable {x} in
/-- The pieces of the coordinates are those numbered below their coordinate. -/
theorem mem_allPieces {p : Piece n} : p ∈ allPieces x ↔ p.2.2 < x (p.1, p.2.1) := by
  obtain ⟨t, k, j⟩ := p
  simp [allPieces]

variable {G x} in
/-- A shared arc joins pieces of the coordinates. -/
theorem SharesArc.mem {p q : Piece n} {a b : Fin 4} {i : ℕ} (h : SharesArc G x p q a b i) :
    p ∈ allPieces x ∧ q ∈ allPieces x := by
  obtain ⟨f, σ, -, -, hp, -, hq⟩ := h
  exact ⟨mem_allPieces.2 hp.1, mem_allPieces.2 hq.1⟩

/-- The pieces share some arc. -/
def Adjacent (p q : Piece n) : Prop := ∃ a b i, SharesArc G x p q a b i

/-- The pieces lie in one component. -/
def SameComponent : Piece n → Piece n → Prop := Relation.EqvGen (Adjacent G x)

/-- Signs read from the marked sides change across an arc at the corner `b`, which the gluing
`σ` carries to `σ b`, between pieces of the types `k` and `l`.  The orientations of the labelled
tetrahedra agree exactly for an odd `σ`. -/
def flips (σ : Equiv.Perm (Fin 4)) (k l : Fin 10) (b : Fin 4) : Bool :=
  (decide (Equiv.Perm.sign σ = 1) ^^ offSide k b) ^^ offSide l (σ b)

/-- The component of `p` has signs that change across every arc as `flips` says. -/
def IsOrientableComponent (p : Piece n) : Prop :=
  ∃ ε : Piece n → Bool, ∀ q r a b i, SameComponent G x p q → SharesArc G x q r a b i →
    ∀ f σ, G.pairing (q.1, a) = some (f, σ) → ε r = (ε q ^^ flips σ q.2.1 r.2.1 b)

/-- An oriented edge of a tetrahedron: the tetrahedron and two different corners. -/
abbrev Edge (n : ℕ) : Type := Fin n × Fin 4 × Fin 4

/-- The gluing of a face carries the edge `e` to the edge `e'`. -/
def EdgeGlued (e e' : Edge n) : Prop :=
  ∃ (a : Fin 4) (f : Fin n × Fin 4) (σ : Equiv.Perm (Fin 4)),
    G.pairing (e.1, a) = some (f, σ) ∧ a ≠ e.2.1 ∧ a ≠ e.2.2 ∧
      e' = (f.1, σ e.2.1, σ e.2.2)

/-- The two oriented edges name the same edge of the glued space, in either direction. -/
def SameEdge (e e' : Edge n) : Prop :=
  Relation.EqvGen (EdgeGlued G) e e' ∨ Relation.EqvGen (EdgeGlued G) e (e'.1, e'.2.2, e'.2.1)

/-- A set of edges of tetrahedra with exactly one for each edge of the glued space. -/
def IsEdgeChoice (E : Finset (Edge n)) : Prop :=
  (∀ e ∈ E, e.2.1 ≠ e.2.2) ∧ (∀ e : Edge n, e.2.1 ≠ e.2.2 → ∃ e' ∈ E, SameEdge G e e') ∧
    ∀ e ∈ E, ∀ e' ∈ E, SameEdge G e e' → e = e'

/-- The number of times that a piece of the type `k` crosses the edge between the corners `b` and
`c`, read in the least face at that edge. -/
def crossings (k : Fin 10) (b c : Fin 4) : ℕ :=
  match (List.finRange 4).find? fun a => decide (a ≠ b ∧ a ≠ c) with
  | some a => arcNumber k a b + arcNumber k a c
  | none => 0

/-- The arcs in the face `(t, a)` are counted there: the face is free, or comes before its
partner. -/
def ownsFace (t : Fin n) (a : Fin 4) : Bool :=
  match G.pairing (t, a) with
  | none => true
  | some (f, _) => decide (4 * t.val + a.val < 4 * f.1.val + f.2.val)

/-- The share of a piece of the type `k` in the tetrahedron `t` in the Euler characteristic: one,
plus the crossings of the chosen edges, less the arcs counted in `t`. -/
def eulerWeight (E : Finset (Edge n)) (t : Fin n) (k : Fin 10) : ℤ :=
  1 + (∑ e ∈ E.filter fun e => e.1 = t, (crossings k e.2.1 e.2.2 : ℤ)) -
    ∑ a : Fin 4, if ownsFace G t a then ∑ b : Fin 4, (arcNumber k a b : ℤ) else 0

open scoped Classical in
/-- The Euler characteristic of the component of `p`. -/
noncomputable def componentEuler (E : Finset (Edge n)) (p : Piece n) : ℤ :=
  ∑ q ∈ (allPieces x).filter (SameComponent G x p), eulerWeight G E q.1 q.2.1

end NormalSurfaces.OrbitCount

/-
The cells of the surface that piece coordinates describe.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateWeight

/-!
# The cells of given piece coordinates

Coordinates `x` describe a surface cell by cell.  The arcs in a face that cut off the corner `b`
are numbered from that corner, `i < arcSum x (t, a) b`, and glued arcs have equal numbers.  The
points on an oriented edge are numbered from its first end.  The triangles at a corner are
nearest to it and numbered from it; the squares are numbered from the side of the corner `0`; an
octagon is alone in its tetrahedron.

## Main definitions

* `NormalSurface.pieceLayer`: the number, in a face, of an arc of a piece.
* `NormalSurface.IsPieceArc`: an arc is on the boundary of a piece.
* `TetrahedralGluing.IsConnectedCoordinates`: the pieces are joined through arcs.
* `TetrahedralGluing.eulerTwice`: twice the Euler characteristic, given the weight.
-/

namespace NormalSurface

variable {τ : Type}

/-- The number, counted from the corner `b`, of the arc at `b` of the piece `j` of the type `k`
in the tetrahedron `t`: triangles come first, squares are counted from the side of the corner
`0`. An octagon is taken to be alone in its tetrahedron. Parallel octagons are nested as squares
are, but this number counts them from every corner, so that for two or more of them the numbers
from the two ends of an edge do not fit together. -/
def pieceLayer (x : τ × Fin 10 → ℕ) (t : τ) (k : Fin 10) (j : ℕ) (b : Fin 4) : ℕ :=
  if k.val = b.val then j
  else if k.val < 7 ∧ ¬(b.val = 0 ∨ b.val = k.val - 3) then
    x (t, b.castLE (by norm_num)) + (x (t, k) - 1 - j)
  else x (t, b.castLE (by norm_num)) + j

/-- The arc numbered `i` at the corner `b` of the face `a` is on the boundary of the piece `j` of
the type `k`. -/
def IsPieceArc (x : τ × Fin 10 → ℕ) (p : τ × Fin 10 × ℕ) (a b : Fin 4) (i : ℕ) : Prop :=
  p.2.2 < x (p.1, p.2.1) ∧ arcNumber p.2.1 a b = 1 ∧ pieceLayer x p.1 p.2.1 p.2.2 b = i

/-- The number counted from the other end of an edge with `w` points. -/
def oppositeIndex (w i : ℕ) : ℕ := w - 1 - i

/-- The type is a square or an octagon. -/
def IsMiddleType (k : Fin 10) : Prop := 4 ≤ k.val

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ) (x : τ × Fin 10 → ℕ)

/-- In every tetrahedron at most one type of square or octagon occurs. -/
def IsCompatible (x : τ × Fin 10 → ℕ) : Prop :=
  ∀ t k l, IsMiddleType k → IsMiddleType l → k ≠ l → x (t, k) = 0 ∨ x (t, l) = 0

/-- Two pieces share an arc. -/
def PiecesAdjacent (p q : τ × Fin 10 × ℕ) : Prop :=
  ∃ a b i, a ≠ b ∧ IsPieceArc x p a b i ∧ q.1 = (g.partner (p.1, a)).1 ∧
    IsPieceArc x q (g.partner (p.1, a)).2 (g.vertexMap (p.1, a) b) i

/-- There is a piece and any two are joined through shared arcs. -/
def IsConnectedCoordinates : Prop :=
  (∃ p, 0 < x p) ∧ ∀ p q : τ × Fin 10 × ℕ, p.2.2 < x (p.1, p.2.1) → q.2.2 < x (q.1, q.2.1) →
    Relation.ReflTransGen (g.PiecesAdjacent x) p q

/-- Twice the Euler characteristic of the cells, for the number `w` of points: every arc is
counted from both sides. -/
def eulerTwice [Fintype τ] (x : τ × Fin 10 → ℕ) (w : ℕ) : ℤ :=
  2 * (w : ℤ) - ∑ t, ∑ a, ∑ b, (arcSum x (t, a) b : ℤ) + 2 * ∑ p, (x p : ℤ)

/-- The weight: the number of points on the edges, each counted once. -/
noncomputable def coordinateWeight [Fintype τ] (x : τ × Fin 10 → ℕ) : ℕ :=
  letI := Fintype.ofFinite g.EdgeClass
  (∑ C : g.EdgeClass, edgeCount x (g.exists_edgeClass C).choose) / 2

/-- The cells of the coordinates have the Euler characteristic `χ`. -/
def HasEulerCharacteristic [Fintype τ] (x : τ × Fin 10 → ℕ) (χ : ℤ) : Prop :=
  eulerTwice x (g.coordinateWeight x) = 2 * χ

end TetrahedralGluing

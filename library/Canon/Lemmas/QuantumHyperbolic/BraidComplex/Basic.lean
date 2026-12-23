/-
The tetrahedra that a braid word puts around the crossings of its closure.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Roots
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.DeriveFintype

/-!
# The complex of tetrahedra of a closed braid

A braid word of length `L` on `n` strands has `L` crossings, each with four ends of edges of the
closed diagram, and the diagram cuts the 2-sphere into faces.  With one point above and one below
the sphere and two points `U c`, `O c` on the strands at the crossing `c` this gives `8 L`
tetrahedra, all with the edge between the two poles: one for each corner at a crossing, with the
vertices poles, `U c`, `O c`, and one for each edge of the diagram and each of its two sides, with
the vertices poles and the ends of the edge.  This is D. Thurston's decomposition with the knot
kept as edges.

The link of the complex is the closed braid with the edge at the slot `0` that passes the level `0`
replaced by the path through the two poles.  The charges put `2` on the pole edge in the corner
after each crossing and move `2` across the diagram at the level `0`, so that all faces but the
outer one get `2`.

## Main definitions

* `QuantumHyperbolic.BraidComplex.Tet`, `Face`: the tetrahedra and their faces.
* `QuantumHyperbolic.BraidComplex.code`, `face`, `isPos`, `charge`: the vertices in increasing
  order, the gluing, the signs and the charges.
* `QuantumHyperbolic.BraidComplex.value`: the contraction of the dilogarithms of the complex for
  real parameters of the vertices, over `N` to the number of vertices.
-/

noncomputable section

open SpineCalculus.Dilogarithm
open scoped Classical

namespace QuantumHyperbolic.BraidComplex

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The outer slot of the crossing `c`; the other one is the next. -/
def gen (c : Fin w.length) : ℕ := (w.get c).1.val

/-- Whether the crossing `c` is positive. -/
def sgn (c : Fin w.length) : Bool := (w.get c).2

/-- An end of an edge at a crossing: whether it leaves and whether it is in the inner slot. -/
abbrev End : Type := Fin w.length × Bool × Bool

/-- The slot of an end. -/
def slot (h : End w) : ℕ := gen w h.1 + h.2.2.toNat

/-- Whether an end is on the strand that passes over. -/
def isOver (h : End w) : Bool := (xor h.2.1 h.2.2) == sgn w h.1

/-- An edge of the diagram, named by its first crossing and whether it leaves in the inner slot. -/
abbrev Edge : Type := Fin w.length × Bool

/-- The first end of an edge. -/
def source (e : Edge w) : End w := (e.1, true, e.2)

/-- The slot of an edge is met again. -/
theorem exists_offset (e : Edge w) : ∃ d : ℕ, 0 < d ∧
    (gen w ⟨(e.1.val + d) % w.length, Nat.mod_lt _ e.1.pos⟩ = slot w (source w e) ∨
      gen w ⟨(e.1.val + d) % w.length, Nat.mod_lt _ e.1.pos⟩ + 1 = slot w (source w e)) := by
  refine ⟨w.length, e.1.pos, ?_⟩
  have : (e.1.val + w.length) % w.length = e.1.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt e.1.isLt]
  simp only [this, Fin.eta, slot, source]
  cases e.2 <;> simp

/-- The number of letters from the first crossing of an edge to its last. -/
def offset (e : Edge w) : ℕ := Nat.find (exists_offset w e)

/-- The last end of an edge. -/
def target (e : Edge w) : End w :=
  let c : Fin w.length := ⟨(e.1.val + offset w e) % w.length, Nat.mod_lt _ e.1.pos⟩
  (c, false, gen w c != slot w (source w e))

/-- Whether an edge passes the level `0`, before the first letter. -/
def wraps (e : Edge w) : Bool := decide (w.length ≤ e.1.val + offset w e)

/-- The edge that is replaced by the path through the poles. -/
def isCut (e : Edge w) : Bool := wraps w e && slot w (source w e) == 0

/-- The tetrahedra: corners `(c, b, v)`, with the two ends that share their leaving bit `v`, for
`b` false, or their inner bit `v`, for `b` true; and pairs of an edge and a side, inner or outer. -/
abbrev Tet : Type := (Fin w.length × Bool × Bool) ⊕ (Edge w × Bool)

/-- The end of a corner on the strand over or under. -/
def cornerEnd (k : Fin w.length × Bool × Bool) (over : Bool) : End w :=
  let o := if over then xor k.2.2 (sgn w k.1) else !(xor k.2.2 (sgn w k.1))
  if k.2.1 then (k.1, o, k.2.2) else (k.1, k.2.2, o)

/-- The side, inner or outer, of a corner seen from one of its ends. -/
def cornerSide (k : Fin w.length × Bool × Bool) (h : End w) : Bool :=
  if k.2.1 then h.2.2 else !h.2.2

/-- The faces: the triangles of a pole and the two points of a crossing at an end, which is the
lower pole at an end over and the upper at an end under; the triangles of the poles and the point
of an end, on each side; the triangles of a pole, upper for `true`, and an edge. -/
inductive Face : Type where
  /-- A pole and the two points of the crossing of an end. -/
  | atCrossing (h : End w)
  /-- The poles and the point of an end, on a side. -/
  | atPoles (h : End w) (inner : Bool)
  /-- A pole and an edge. -/
  | atEdge (e : Edge w) (upper : Bool)
  deriving DecidableEq, Fintype

/-- The number of the point of an end among the vertices: the poles are `0` and `1`. -/
def endCode (h : End w) : ℕ := 2 + 2 * h.1.val + (isOver w h).toNat

/-- Whether the point at the first end of an edge is the later one. -/
def reversed (e : Edge w) : Bool := decide (endCode w (target w e) < endCode w (source w e))

/-- The vertices of a tetrahedron in increasing order. -/
def code : Tet w → Fin 4 → ℕ
  | .inl k => ![0, 1, 2 + 2 * k.1.val, 3 + 2 * k.1.val]
  | .inr (e, _) => bif reversed w e then ![0, 1, endCode w (target w e), endCode w (source w e)]
      else ![0, 1, endCode w (source w e), endCode w (target w e)]

/-- The face opposite to a place. -/
def face : Tet w → Fin 4 → Face w
  | .inl k => ![.atCrossing (cornerEnd w k true), .atCrossing (cornerEnd w k false),
      .atPoles (cornerEnd w k true) (cornerSide w k (cornerEnd w k true)),
      .atPoles (cornerEnd w k false) (cornerSide w k (cornerEnd w k false))]
  | .inr (e, s) =>
      bif reversed w e then
        ![.atEdge e false, .atEdge e true, .atPoles (source w e) s, .atPoles (target w e) s]
      else ![.atEdge e false, .atEdge e true, .atPoles (target w e) s,
        .atPoles (source w e) s]

/-- Whether the order of the vertices is positive, for the orientation of the 3-sphere opposite
to the one with outward normal first. -/
def isPos : Tet w → Bool
  | .inl k => xor (sgn w k.1) k.2.1
  | .inr (e, s) => xor s (reversed w e)

/-- The charges of the edges `v₀ v₁`, `v₁ v₂` and `v₀ v₂`. -/
def charge : Tet w → Fin 3 → ℤ
  | .inl k =>
      let c₀ : ℤ := if k.2.1 = false ∧ k.2.2 = true then 2 else 0
      let c₂ : ℤ := if k.2.1 = true then 1 else 0
      ![c₀, 1 - c₀ - c₂, c₂]
  | .inr (e, s) =>
      let c₀ : ℤ := if isCut w e then (if s then 2 else 0)
        else if wraps w e then (if s then 2 else -2) else 0
      let cX : ℤ := if isCut w e then (if s then -1 else 0) else if s then 0 else 1
      bif reversed w e then ![c₀, cX, 1 - c₀ - cX] else ![c₀, 1 - c₀ - cX, cX]

/-- The roots of the numerators for real parameters of the vertices. -/
def roots (N : ℕ) (a : ℕ → ℝ) (t : Tet w) : Fin 3 → ℂ :=
  let r : Fin 4 → Fin 4 → ℂ := fun j k => edgeRoot N ((a (code w t k) - a (code w t j) : ℝ) : ℂ)
  ![r 0 1 * r 2 3, r 1 2 * r 0 3, -(r 0 2 * r 1 3)]

/-- The entry of a tetrahedron at states of the faces. -/
def weight (N : ℕ) [NeZero N] (a : ℕ → ℝ) (σ : Face w → ZMod N) (t : Tet w) : ℂ :=
  dilogEntry N (isPos w t = true) (roots w N a t) (charge w t 0) (charge w t 1)
    (σ (face w t 3)) (σ (face w t 1)) (σ (face w t 2)) (σ (face w t 0))

/-- The contraction of the entries over the states of the faces, over `N` to the number of
vertices. -/
def value (N : ℕ) [NeZero N] (a : ℕ → ℝ) : ℂ :=
  ((N : ℂ) ^ (2 + 2 * w.length))⁻¹ * ∑ σ : Face w → ZMod N, ∏ t, weight w N a σ t

/-- The parameters with which the poles come together: `0` and `ε` at the poles, the number of
the vertex at the others. -/
def degenerating (ε : ℝ) (v : ℕ) : ℝ := if v = 1 then ε else v

end QuantumHyperbolic.BraidComplex

end

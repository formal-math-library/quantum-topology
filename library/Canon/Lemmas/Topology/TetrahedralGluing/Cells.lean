/-
Vertices and edges of a gluing with marked corners, and sums over colourings of its edges.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MarkedMoves
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sums over the colourings of a marked gluing

The cells of dimension at most one of a gluing are the classes of unordered pairs of corners of
one tetrahedron, equal ones allowed.  A colouring gives a colour to the classes of two different
corners.  Weights of edges, triangles and tetrahedra give a sum over the colourings, and a marked
gluing has that sum times a power of a vertex factor, one for each vertex without a marked corner.
-/

noncomputable section

namespace TetrahedralGluing

variable {σ ι R : Type} (K : TetrahedralGluing σ)

/-- Two pairs of corners are identified across a face that contains the first. -/
def CellGlued (x y : σ × Sym2 (Fin 4)) : Prop :=
  ∃ a, a ∉ x.2 ∧ ((K.partner (x.1, a)).1, x.2.map (K.vertexMap (x.1, a))) = y

/-- The vertices and edges: the classes of pairs of corners. -/
def Cell : Type :=
  Quot K.CellGlued

/-- The class of a pair of corners. -/
def cell (x : σ × Sym2 (Fin 4)) : K.Cell :=
  Quot.mk _ x

/-- The class is one of equal corners: a vertex. -/
def IsVertexCell : K.Cell → Prop :=
  Quot.lift (fun x => x.2.IsDiag) fun x _ ⟨a, _, h⟩ => by
    subst h
    exact propext (Sym2.isDiag_map (K.vertexMap (x.1, a)).injective).symm

/-- A class of pairs of equal corners is a vertex. -/
@[simp]
theorem isVertexCell_cell (x : σ × Sym2 (Fin 4)) : K.IsVertexCell (K.cell x) ↔ x.2.IsDiag :=
  Iff.rfl

/-- The edges. -/
abbrev EdgeCell : Type :=
  {c : K.Cell // ¬K.IsVertexCell c}

instance [Finite σ] : Finite K.Cell :=
  Finite.of_surjective K.cell Quot.exists_rep

/-- The colour of the edge between two labels of a tetrahedron; for one label twice it is that of
the edge of the labels `0`, `1`. -/
def colourAt (c : K.EdgeCell → ι) (t : σ) (i j : Fin 4) : ι :=
  c (if h : i = j then ⟨K.cell (t, s(0, 1)), by simp⟩ else ⟨K.cell (t, s(i, j)), by simpa using h⟩)

/-- The weight of a tetrahedron from a table of colours of its edges, in the order `01`, `02`,
`12`, `23`, `13`, `03`. -/
def tetTerm (t : ι → ι → ι → ι → ι → ι → R) (e : Fin 4 → Fin 4 → ι) : R :=
  t (e 0 1) (e 0 2) (e 1 2) (e 2 3) (e 1 3) (e 0 3)

/-- The weight of the triangle opposite to a label from a table of colours. -/
def faceTerm (h : ι → ι → ι → R) (e : Fin 4 → Fin 4 → ι) (a : Fin 4) : R :=
  h (e (a.succAbove 0) (a.succAbove 1)) (e (a.succAbove 0) (a.succAbove 2))
    (e (a.succAbove 1) (a.succAbove 2))

variable [CommRing R] (w : ι → R) (h : ι → ι → ι → R) (t : ι → ι → ι → ι → ι → ι → R)

/-- The product of the weights of the edges, tetrahedra and triangles of a colouring. -/
def colouringWeight (c : K.EdgeCell → ι) : R :=
  (∏ᶠ e, w (c e)) * (∏ᶠ s, tetTerm t (K.colourAt c s)) *
    ∏ᶠ f : Quot (fun f g => K.partner f = g), faceTerm h (K.colourAt c f.out.1) f.out.2

/-- The vertices without a marked corner. -/
abbrev UnmarkedVertex (m : σ × Fin 4 → Prop) : Type :=
  {v : K.Cell // K.IsVertexCell v ∧ ∀ c, m c → K.cell (c.1, s(c.2, c.2)) ≠ v}

/-- The sum over the colourings, with the factor `η` for each vertex without a marked corner. -/
def MarkedGluing.colouringSum (η : R) (X : MarkedGluing) : R :=
  η ^ Nat.card (X.gluing.UnmarkedVertex X.mark) *
    ∑ᶠ c : X.gluing.EdgeCell → ι, X.gluing.colouringWeight w h t c

end TetrahedralGluing

end

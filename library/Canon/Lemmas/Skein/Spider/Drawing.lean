/-
Planar webs drawn in the lower half plane.
-/
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Analysis.Complex.Convex

/-!
# Planar webs drawn in the lower half plane

A web without lower ends, given by its layers, is drawn in the lower half plane: its ends are the
points `0, 1, 2, …` of the real line, and each further layer is put on top of the web below it,
which moves down by two.

## Main definitions

* `Skein.PlanarWebSignature.drawing`: the drawing of a list of layers.
* `Skein.PlanarWebSignature.nodes`: its vertices.
-/

open Complex

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature}

/-- The point of the piece of a layer, at the height `-1` and in the middle of its ends. -/
noncomputable def piecePoint (x : S.Layer) : ℂ :=
  x.1.length + (x.2.1.dom.length + x.2.1.cod.length - 1) / 2 - I

/-- A layer drawn between the heights `-2` and `0`: the strands on the two sides of the piece are
straight, and the ends of the piece are joined to its point. -/
def drawLayer (x : S.Layer) : Set ℂ :=
  (⋃ i < x.1.length, segment ℝ (i - 2 * I) i) ∪
  (⋃ i < x.2.2.length, segment ℝ
    (x.1.length + x.2.1.dom.length + i - 2 * I) (x.1.length + x.2.1.cod.length + i)) ∪
  (⋃ i < x.2.1.dom.length, segment ℝ (x.1.length + i - 2 * I) (piecePoint x)) ∪
  (⋃ i < x.2.1.cod.length, segment ℝ (piecePoint x) (x.1.length + i)) ∪ {piecePoint x}

/-- The drawing of a list of layers, the lowest first: each layer is put on top of those before,
which move down. -/
def drawing (d : List S.Layer) : Set ℂ :=
  d.foldl (fun G x => (fun z => z - 2 * I) '' G ∪ drawLayer x) ∅

/-- The vertices of the drawing. -/
def nodes (d : List S.Layer) : Set ℂ :=
  d.foldl (fun V x => (fun z => z - 2 * I) '' V ∪ {z | (∃ v, x.2.1 = .vertex v) ∧ z = piecePoint x})
    ∅

/-- Nothing is drawn without layers. -/
@[simp] theorem drawing_nil : drawing ([] : List S.Layer) = ∅ := rfl

/-- A new layer is drawn on top. -/
@[simp] theorem drawing_concat (d : List S.Layer) (x : S.Layer) :
    drawing (d ++ [x]) = (fun z => z - 2 * I) '' drawing d ∪ drawLayer x := by
  simp [drawing]

/-- The drawing written out. A layer with the piece `p` between the strands `l` and `r` is put on
top of the drawing below, which moves down by two. The strands are straight, and the lower and the
upper ends of the piece are joined to its point `c`. -/
theorem drawing_concat_eq (d : List S.Layer) (l : List S.Colour) (p : S.Piece)
    (r : List S.Colour) {c : ℂ} (hc : c = l.length + (p.dom.length + p.cod.length - 1) / 2 - I) :
    drawing (d ++ [(l, p, r)]) = (fun z => z - 2 * I) '' drawing d ∪
      ((⋃ i < l.length, segment ℝ (i - 2 * I) i) ∪
        (⋃ i < r.length, segment ℝ
          (l.length + p.dom.length + i - 2 * I) (l.length + p.cod.length + i)) ∪
        (⋃ i < p.dom.length, segment ℝ (l.length + i - 2 * I) c) ∪
        (⋃ i < p.cod.length, segment ℝ c (l.length + i)) ∪ {c}) := by
  rw [drawing_concat, hc]
  rfl

/-- There are no vertices without layers. -/
@[simp] theorem nodes_nil : nodes ([] : List S.Layer) = ∅ := rfl

/-- A new layer is drawn on top. -/
@[simp] theorem nodes_concat (d : List S.Layer) (x : S.Layer) :
    nodes (d ++ [x]) = (fun z => z - 2 * I) '' nodes d ∪
      {z | (∃ v, x.2.1 = .vertex v) ∧ z = piecePoint x} := by
  simp [nodes]

end Skein.PlanarWebSignature

/-
The foldings from which the surface of a stretched map is glued.
-/
import Canon.Lemmas.Surface.FatGraph.Gluing.Contour
import Canon.Lemmas.Surface.FatGraph.Represents

/-!
# Foldings of the rectangles of a fat map

Every dart `d` has a rectangle of points `(d, x, y)`, `x` running along the dart up to its length
and `y` across it from its left side up to its width; the rectangle of the reversed dart is the
same one, turned.  The short sides at the vertices are folded by contours along the rotation,
the long left sides by contours along the boundary cycles.  The start of the short side of `d`
and the start of its long side are the corner of `d`: at a leaf the short sides are folded there,
at a cusp the long ones, and at a link neither, the corner then being at the puncture of the
boundary cycle.

These are auxiliary definitions for the proof of the classification of mapping classes; none of
them is a notion of a source.

* `Surface.FatGraph.FatMap.Folding`: the foldings, invariant under the map.
* `Surface.FatGraph.FatMap.Folding.Related`: the identifications of the glued surface.
* `Surface.FatGraph.FatMap.Folding.IsImage`: the stretched map, as a relation.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {G H : FatGraph}

/-- The boundary cycles, as a permutation of the darts. -/
def nextPerm (G : FatGraph) : Equiv.Perm G.Dart :=
  (Function.Involutive.toPerm G.τ G.τ_τ).trans G.σ

namespace FatMap

variable (g : FatMap G H)

/-- The left side of a strand in the rectangle under it, when widths shrink by `r`. -/
def widthBefore (v : G.Dart → ℝ) (r : ℝ) (s : g.Strands) : ℝ :=
  (∑ t ∈ Finset.univ.filter (fun t => g.lt t s), v t.1) / r

/-- The length of the image of a dart before a strand. -/
def before (w : H.Dart → ℝ) (s : g.Strands) : ℝ :=
  (((g.word s.1).take s.2).map w).sum

variable {g : FatMap G G}

/-- A point of the rectangles. -/
abbrev RectPoint (G : FatGraph) : Type := G.Dart × ℝ × ℝ

/-- The foldings of the rectangles of a fat map of a graph to itself, with the conditions which
make the stretched map well defined on the glued surface. -/
structure Rectangles (g : FatMap G G) where
  /-- The stretch factor. -/
  r : ℝ
  one_lt : 1 < r
  /-- The lengths of the rectangles. -/
  len : G.Dart → ℝ
  /-- The widths of the rectangles. -/
  wid : G.Dart → ℝ
  isLength_len : G.IsLength len
  isLength_wid : G.IsLength wid
  /-- The images are stretched by the factor. -/
  stretch_len : ∀ d, g.stretch len d = r * len d
  /-- The shrunk strands fill every rectangle. -/
  sum_over : ∀ e, ∑ s ∈ Finset.univ.filter (fun s : g.Strands => s.over = e), wid s.1 =
    r * wid e
  /-- The folding of the short sides. -/
  cross : Contour G.σ wid
  /-- The folding of the long left sides. -/
  along : Contour G.nextPerm len

namespace Rectangles

variable (R : g.Rectangles)

/-- The point lies in the rectangle of its dart. -/
def InRect (p : RectPoint G) : Prop :=
  p.2.1 ∈ Set.Icc 0 (R.len p.1) ∧ p.2.2 ∈ Set.Icc 0 (R.wid p.1)

/-- The generating identifications. -/
inductive Glued : RectPoint G → RectPoint G → Prop
  | turn (d : G.Dart) (x y : ℝ) : R.InRect (d, x, y) →
      Glued (d, x, y) (G.τ d, R.len d - x, R.wid d - y)
  | short (d d' : G.Dart) (t t' : ℝ) : t ∈ Set.Icc 0 (R.wid d) → t' ∈ Set.Icc 0 (R.wid d') →
      R.cross.Rel (d, t) (d', t') → Glued (d, 0, t) (d', 0, t')
  | long (d d' : G.Dart) (t t' : ℝ) : t ∈ Set.Icc 0 (R.len d) → t' ∈ Set.Icc 0 (R.len d') →
      R.along.Rel (d, t) (d', t') → Glued (d, t, 0) (d', t', 0)

/-- The two points are one point of the glued surface. -/
def Related : RectPoint G → RectPoint G → Prop :=
  Relation.EqvGen R.Glued

/-- The second point is the image of the first one under the stretched map. -/
def IsImage (p q : RectPoint G) : Prop :=
  ∃ s : g.Strands, s.1 = p.1 ∧
    R.r * p.2.1 - g.before R.len s ∈ Set.Icc 0 (R.len s.over) ∧
    q = (s.over, R.r * p.2.1 - g.before R.len s, g.widthBefore R.wid R.r s + p.2.2 / R.r)

/-- The image of a point of the short side at the tail. -/
def tailImage (p : G.Dart × ℝ) : G.Dart × ℝ :=
  ((g.first p.1).over, g.widthBefore R.wid R.r (g.first p.1) + p.2 / R.r)

/-- The corner of the dart is neither a leaf nor a cusp. -/
def IsLink (d : G.Dart) : Prop :=
  ¬ R.cross.IsPeak d ∧ ¬ R.along.IsPeak d

end Rectangles

/-- Rectangles whose foldings are invariant and in which no two punctures are pinched
together. -/
structure Folding (g : FatMap G G) extends g.Rectangles where
  /-- Short sides are folded back only at corners. -/
  cross_noPeak : ∀ d, ∀ t ∈ Set.Ioo 0 (wid d), ¬ IsLocalMax (cross.height d) t
  /-- Long sides are folded back only at corners. -/
  along_noPeak : ∀ d, ∀ t ∈ Set.Ioo 0 (len d), ¬ IsLocalMax (along.height d) t
  /-- No corner is folded in both ways. -/
  not_peak : ∀ d, ¬ (cross.IsPeak d ∧ along.IsPeak d)
  /-- A link is at the puncture of its boundary cycle. -/
  height_link : ∀ d, toRectangles.IsLink d → along.height d 0 = 0
  /-- A node of a short-side tree has one corner at most. -/
  corner_unique : ∀ d d', cross.Rel (d, 0) (d', 0) → d = d'
  /-- No corner is at the puncture of a marked vertex. -/
  corner_ne_zero : ∀ d ∈ G.marked, cross.height d 0 ≠ 0
  /-- The root is no link, so no puncture on the graph is pinched to one off it. -/
  link_ne_zero : ∀ d, toRectangles.IsLink d → cross.height d 0 ≠ 0
  /-- At an unmarked vertex the root is no end of the tree. -/
  two_zeros : ∀ d ∉ G.marked, ∃ t u : ℝ, t < u ∧ u < t + arcSum G.σ wid d (G.steps d d) ∧
    cross.height d t = 0 ∧ cross.height d u = 0
  /-- Successive strands of an image are glued to each other. -/
  junction : ∀ s t : g.Strands, t.1 = s.1 → (t.2 : ℕ) = s.2 + 1 → ∀ y ∈ Set.Icc 0 (wid s.1),
    cross.Rel (G.τ s.over, wid s.over - (g.widthBefore wid r s + y / r))
      (t.over, g.widthBefore wid r t + y / r)
  /-- Glued points of the short sides have glued images. -/
  cross_invariant : ∀ d d', ∀ t ∈ Set.Icc 0 (wid d), ∀ t' ∈ Set.Icc 0 (wid d'),
    cross.Rel (d, t) (d', t') →
      cross.Rel (toRectangles.tailImage (d, t)) (toRectangles.tailImage (d', t'))
  /-- Glued points of the long sides have glued images. -/
  along_invariant : ∀ d d', ∀ t ∈ Set.Icc 0 (len d), ∀ t' ∈ Set.Icc 0 (len d'),
    along.Rel (d, t) (d', t') → ∀ p q, toRectangles.IsImage (d, t, 0) p →
      toRectangles.IsImage (d', t', 0) q → toRectangles.Related p q
  /-- The heights at a marked vertex shrink by the factor. -/
  height_marked : ∀ d ∈ G.marked, ∀ t ∈ Set.Icc 0 (wid d),
    cross.height (toRectangles.tailImage (d, t)).1 (toRectangles.tailImage (d, t)).2 =
      cross.height d t / r
  /-- Punctures of boundary cycles go to punctures of boundary cycles. -/
  along_zero : ∀ d, ∀ t ∈ Set.Icc 0 (len d), along.height d t = 0 →
    ∀ p, toRectangles.IsImage (d, t, 0) p → ∃ d' t', t' ∈ Set.Icc 0 (len d') ∧
      along.height d' t' = 0 ∧ toRectangles.Related p (d', t', 0)

end FatMap

end FatGraph

end Surface

end

/-
Product parts of a patterned complex.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Complex
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Image

/-!
# Product parts

A product part consists of cells that are prisms over polygons with two lakes as their ends, glued
along their sides so that the edges joining the ends, the verticals, go to verticals. The cells
between parallel discs of a cut complex are of this kind, and so are prisms over old lakes and
plates. A product part is given by its verticals. Its base has a vertex for each class of verticals
along the flip and the gluing, an edge for each side up to gluing and a face for each cell.

## Main definitions

* `PatternedComplex.IsProductSet`: the verticals of a product part.
* `PatternedComplex.productDarts`: the darts of its cells.
* `PatternedComplex.baseEuler`: the Euler characteristic of the base.
* `PatternedComplex.verticalMarks`: the marked verticals seen from lakes.
* `PatternedComplex.HasFullEnds`: the rims at the ends are marked exactly at lakes.
* `PatternedComplex.IsUsefulBase`: the test that a product part must pass to be dropped.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable (C : PatternedComplex) (V : Finset (Fin C.size))

/-- The darts at the tails of the verticals: those of the cells of the product part. -/
def productDarts : Finset (Fin C.size) :=
  V ∪ V.image C.rot ∪ V.image fun d => C.rot (C.rot d)

/-- The verticals of a product part. -/
structure IsProductSet : Prop where
  /-- A vertical is one from both its ends. -/
  flip_mem : ∀ d ∈ V, C.flip d ∈ V
  /-- The sides have four edges. -/
  rim : ∀ d ∈ V, C.next (C.next (C.next (C.next d))) = d
  /-- Opposite edges of a side are verticals together. -/
  next_next_mem : ∀ d ∈ V, C.next (C.next d) ∈ V
  /-- The two verticals of a side are different. -/
  next_next_ne : ∀ d ∈ V, C.next (C.next d) ≠ d
  /-- The other two edges of a side are no verticals. -/
  next_not_mem : ∀ d ∈ V, C.next d ∉ V
  /-- The ends are lakes. -/
  kind_end : ∀ d ∈ V, C.kind (C.flip (C.next d)) = .lake
  /-- Within the part verticals are glued to verticals. -/
  glue_mem : ∀ d ∈ V, C.glue d ∈ C.productDarts V → C.glue d ∈ V

namespace IsProductSet

variable {C V} (h : C.IsProductSet V)

/-- The flip on the verticals. -/
def endPerm : Perm V :=
  Function.Involutive.toPerm (fun d => ⟨C.flip d, h.flip_mem d d.2⟩)
    fun d => Subtype.ext (C.flip_flip d)

/-- The vertical at the other end of the side. -/
def sidePerm : Perm V :=
  Function.Involutive.toPerm (fun d => ⟨C.next (C.next d), h.next_next_mem d d.2⟩)
    fun d => Subtype.ext (h.rim d d.2)

/-- The gluing on the verticals; those glued outside the part stay. -/
def gluePerm (_h : C.IsProductSet V) : Perm V :=
  Function.Involutive.toPerm
    (fun d => if hd : C.glue d ∈ V then ⟨C.glue d, hd⟩ else d) fun d => by
      by_cases hd : C.glue d ∈ V
      · simp [hd, C.glue_glue]
      · simp [hd]

end IsProductSet

variable {C V}

/-- The Euler characteristic of the base: vertices less edges plus cells. -/
noncomputable def baseEuler (h : C.IsProductSet V) : ℤ :=
  (numCircles h.endPerm h.gluePerm : ℤ) - numCircles h.sidePerm h.gluePerm +
    numCircles h.endPerm h.sidePerm

variable (C V)

/-- The verticals that are marked, counted at their lake darts. -/
def verticalMarks : ℕ :=
  {d ∈ V | C.kind d = .lake ∧ C.mark d = true}.card

/-- Two verticals of the part are next to each other in the base: they are the two ends of one
vertical, or the two verticals of a side, or glued to each other. -/
def BaseStep (x y : Fin C.size) : Prop :=
  x ∈ V ∧ y ∈ V ∧ (y = C.flip x ∨ y = C.next (C.next x) ∨ y = C.glue x)

/-- The base is connected: any two verticals are joined through verticals of the part. -/
def IsBaseConnected : Prop :=
  ∀ d ∈ V, ∀ e ∈ V, Relation.EqvGen (C.BaseStep V) d e

/-- The rims at the ends are marked exactly along the sides that are lakes. -/
def HasFullEnds : Prop :=
  ∀ d ∈ V, C.mark (C.next d) = decide (C.kind d = .lake)

/-- The product part may be dropped: its base is connected, its ends are full, and its base is
neither a sphere nor a disc with fewer than four marked verticals. Each marked vertical is counted
twice. -/
structure IsUsefulBase (h : C.IsProductSet V) : Prop where
  /-- The base is connected. -/
  connected : C.IsBaseConnected V
  /-- The ends are full. -/
  fullEnds : C.HasFullEnds V
  /-- A disc has four marked verticals, and the base is no sphere. -/
  disc : baseEuler h ≤ 0 ∨ (baseEuler h = 1 ∧ 8 ≤ C.verticalMarks V)

end NormalSurfaces.Knottedness.PatternedComplex

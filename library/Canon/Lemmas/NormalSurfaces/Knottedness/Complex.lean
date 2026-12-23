/-
Three-manifolds glued from balls whose boundaries carry trivalent maps, with a boundary pattern.
-/
import Canon.Lemmas.StateCircles.Basic
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Patterned cell complexes

A patterned cell complex is a finite set of balls, the cells, with a trivalent map drawn on the
sphere of each, given by darts with a rotation about their tails and a flip along their edges.
The regions of these maps are of three kinds: some are glued in pairs, reversing the darts, some
lie in the boundary (lakes), and some are caps, the links of inner vertices, which surfaces avoid.
Some edges of the complex in the boundary are marked: they make up the boundary pattern. Such an
edge has exactly two darts of lakes, one on each side.

The complexes serve as the stages of a hierarchy in the certificate of knottedness.

## Main definitions

* `NormalSurfaces.Knottedness.PatternedComplex`: the data with its local laws.
* `PatternedComplex.next`: the next dart along the rim of a region.
* `PatternedComplex.IsSpherical`: every cell is bounded by a sphere.
* `PatternedComplex.IsVertexCapped`: every corner of a cell is on a lake or on a cap.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

/-- The kinds of a region of a cell. -/
inductive RegionKind
  /-- A region glued to a region of a cell. -/
  | glued
  /-- A region in the boundary. -/
  | lake
  /-- The link of an inner vertex, which surfaces avoid. -/
  | cap
  deriving DecidableEq

/-- A finite complex of cells with trivalent maps on their spheres, glued along regions, with
marked edges between lakes. A dart stands for an edge of a cell seen from one of its two regions. -/
structure PatternedComplex where
  /-- The number of darts. -/
  size : ℕ
  /-- The next dart at the same tail. -/
  rot : Perm (Fin size)
  /-- The same edge of the cell from the other end, in the other region. -/
  flip : Perm (Fin size)
  /-- The kind of the region of a dart. -/
  kind : Fin size → RegionKind
  /-- The same edge of the complex seen from the region glued to that of the dart; darts of lakes
  and caps are fixed. -/
  glue : Perm (Fin size)
  /-- The edges of the boundary pattern. -/
  mark : Fin size → Bool
  /-- The maps are trivalent. -/
  rot_rot_rot : ∀ d, rot (rot (rot d)) = d
  /-- No dart is alone at its tail. -/
  rot_ne : ∀ d, rot d ≠ d
  /-- Flipping twice does nothing. -/
  flip_flip : ∀ d, flip (flip d) = d
  /-- An edge has two ends. -/
  flip_ne : ∀ d, flip d ≠ d
  /-- A region has one kind. -/
  kind_next : ∀ d, kind (rot (flip d)) = kind d
  /-- Gluing twice does nothing. -/
  glue_glue : ∀ d, glue (glue d) = d
  /-- Only darts of glued regions are moved, and all of them are. -/
  glue_ne_iff : ∀ d, glue d ≠ d ↔ kind d = .glued
  /-- Glued regions are glued to glued regions. -/
  kind_glue : ∀ d, kind (glue d) = kind d
  /-- The gluing reverses the rims of the glued regions. -/
  next_glue_next : ∀ d, kind d = .glued → rot (flip (glue (rot (flip d)))) = glue d
  /-- No region is glued to itself. -/
  glue_not_sameCycle : ∀ d, kind d = .glued → ¬ (rot * flip).SameCycle d (glue d)
  /-- A mark belongs to an edge. -/
  mark_flip : ∀ d, mark (flip d) = mark d
  /-- A mark belongs to an edge of the complex. -/
  mark_glue : ∀ d, mark (glue d) = mark d
  /-- Marked edges avoid the caps. -/
  kind_ne_cap_of_mark : ∀ d, mark d = true → kind d ≠ .cap

namespace PatternedComplex

variable (C : PatternedComplex)

/-- The next dart along the rim of a region. -/
def next : Perm (Fin C.size) :=
  C.rot * C.flip

/-- The next dart along a rim, written out. -/
@[simp]
theorem next_apply (d : Fin C.size) : C.next d = C.rot (C.flip d) :=
  rfl

/-- Two darts are of one region. -/
def SameRegion (d e : Fin C.size) : Prop :=
  C.next.SameCycle d e

/-- Two darts are of one cell. -/
def cellSetoid : Setoid (Fin C.size) :=
  circleSetoid C.rot C.flip

/-- Every cell is bounded by a sphere: corners less edges plus regions are twice the cells. As a
cell contributes at most two, this is one condition on each cell. -/
def IsSpherical : Prop :=
  (Nat.card (Quotient (Perm.SameCycle.setoid C.rot)) : ℤ) +
      Nat.card (Quotient (Perm.SameCycle.setoid C.next)) =
    2 * numCircles C.rot C.flip + numCircles C.flip C.flip

/-- Every corner of a cell is on a lake or a cap. -/
def IsVertexCapped : Prop :=
  ∀ d, C.kind d ≠ .glued ∨ C.kind (C.rot d) ≠ .glued ∨ C.kind (C.rot (C.rot d)) ≠ .glued

/-- A region has one kind, said along its rim. -/
theorem kind_eq_of_sameRegion {d e : Fin C.size} (h : C.SameRegion d e) :
    C.kind e = C.kind d := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, next_apply, C.kind_next, ih ⟨n, by simp⟩]

/-- The next dart at the tail follows the flipped dart along the rim of its region. -/
theorem next_flip (d : Fin C.size) : C.next (C.flip d) = C.rot d := by
  rw [next_apply, C.flip_flip]

/-- Darts of lakes and caps are fixed by the gluing. -/
theorem glue_eq_self {d : Fin C.size} (h : C.kind d ≠ .glued) : C.glue d = d :=
  not_not.1 fun hne => h ((C.glue_ne_iff d).1 hne)

end PatternedComplex

end NormalSurfaces.Knottedness

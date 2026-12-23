import Canon.Other.Proofs.Knot.Diagram.PlaneMoves

/-!
# Regions of the plane picture of a link

A region is an open round disc less some places, each a closed round disc or a point over which two
strands cross.

## Main definitions

* `PictureHole`, `PictureRegion`: the places left out and the regions;
* `PictureRegion.IsProper`: the places lie apart in the disc and the radii are positive.
-/

noncomputable section

open Set

namespace Canon

/-- An auxiliary description of a place left out of a part of the picture: a round disc, given by
centre and radius, or a double point. -/
inductive PictureHole
  /-- A closed round disc. -/
  | disc (centre : ℝ × ℝ) (radius : ℝ)
  /-- A crossing, as a point of the plane. -/
  | crossing (point : ℝ × ℝ)

/-- The points of the plane that such a place takes away. -/
def PictureHole.carrier : PictureHole → Set (ℝ × ℝ)
  | .disc c r => roundDisc c r
  | .crossing P => {P}

/-- An auxiliary record of a part of the picture: the centre and radius of a disc and numbered
places to be left out of it. Whether they fit is `PictureRegion.IsProper`. -/
abbrev PictureRegion (d : ℕ) : Type := (ℝ × ℝ) × ℝ × (Fin d → PictureHole)

namespace PictureRegion

variable {d : ℕ}

/-- The record with the given centre, radius and places. -/
@[match_pattern] abbrev mk (centre : ℝ × ℝ) (radius : ℝ) (hole : Fin d → PictureHole) :
    PictureRegion d :=
  (centre, radius, hole)

/-- The centre of the disc. -/
abbrev centre (R : PictureRegion d) : ℝ × ℝ := R.1

/-- The radius of the disc. -/
abbrev radius (R : PictureRegion d) : ℝ := R.2.1

/-- The places left out. -/
abbrev hole (R : PictureRegion d) : Fin d → PictureHole := R.2.2

@[simp] theorem centre_mk (c : ℝ × ℝ) (r : ℝ) (h : Fin d → PictureHole) :
    centre (c, r, h) = c := rfl

@[simp] theorem radius_mk (c : ℝ × ℝ) (r : ℝ) (h : Fin d → PictureHole) :
    radius (c, r, h) = r := rfl

@[simp] theorem hole_mk (c : ℝ × ℝ) (r : ℝ) (h : Fin d → PictureHole) :
    hole (c, r, h) = h := rfl

end PictureRegion

/-- The open disc less the places left out. -/
def PictureRegion.interior {d : ℕ} (R : PictureRegion d) : Set (ℝ × ℝ) :=
  openRoundDisc R.centre R.radius \ ⋃ i, (R.hole i).carrier

/-- The discs have positive radii, and the places left out lie apart in the open disc. -/
def PictureRegion.IsProper {d : ℕ} (R : PictureRegion d) : Prop :=
  0 < R.radius ∧ (∀ i c r, R.hole i = .disc c r → 0 < r) ∧
    (∀ i, (R.hole i).carrier ⊆ openRoundDisc R.centre R.radius) ∧
    Pairwise fun i j => Disjoint (R.hole i).carrier (R.hole j).carrier

namespace PictureRegion.IsProper

variable {d : ℕ} {R : PictureRegion d}

theorem radius_pos (h : R.IsProper) : 0 < R.radius := h.1

theorem hole_radius_pos (h : R.IsProper) : ∀ i c r, R.hole i = .disc c r → 0 < r := h.2.1

theorem subset (h : R.IsProper) : ∀ i, (R.hole i).carrier ⊆ openRoundDisc R.centre R.radius :=
  h.2.2.1

theorem disjoint (h : R.IsProper) :
    Pairwise fun i j => Disjoint (R.hole i).carrier (R.hole j).carrier :=
  h.2.2.2

end PictureRegion.IsProper

end Canon

end

import Canon.Lemmas.Supplements.CobordismAction.CutCore
import Canon.Lemmas.Supplements.CobordismAction.GapDatum
import Canon.Lemmas.Supplements.CobordismAction.RegionGraph

/-!
# The strand region cut open along its strands and beads

The strand region of a standard cell, cut open along the lines through the centres of its gaps, as
a manifold with singularities.  Its strata are relations between positions in `ℝ⁷` and points of
the strand region: the regular points with the position `cutPosition`, the strands with the radial
coordinate and the height of this position, and the beads at the origin.  The point of the strand
region that belongs to a point is its image under `regionCollapse 1`, so that the strands lie over
the lines and the beads over the centres of the gaps.

## Main definitions

* `Supplements.cutRegion`, `Supplements.cutStrand`, `Supplements.cutBead`: the doubles of the
  strata.
* `Supplements.cutFrame`: the framing.
* `Supplements.cutGraphs`: the framed strata.
-/

open CobordismSingularities HigherBord HigherFusion

noncomputable section

namespace Supplements

variable {a l : ℕ} {len : Fin 3 → ℕ}

/-- The points at which the lines through the centres of the gaps belong to the strands of the
cell: the strand region of the cell, and everything outside of the core. -/
def labelledRegion (len : Fin 3 → ℕ) : Set (Fin 3 → ℝ) :=
  {q | q ∈ cutCore → (∃ σ : Fin (len 0) × Fin (len 1),
    |q 0 - 4 * ((σ.1 : ℕ) : ℝ)| < 1 ∧ |q 1 - 4 * ((σ.2 : ℕ) : ℝ)| < 1) ∧
      -3 < q 2 ∧ q 2 < 4 * (len 2 : ℝ) - 1}

/-! ### The doubles of the strata -/

/-- The positions of the points of the strand region, together with the images of the points under
the collapse. -/
def positionRelation : Set ((Fin 7 → ℝ) × (Fin 3 → ℝ)) :=
  Set.range fun q => (cutPosition q, regionCollapse 1 q)

/-- The double of the regular part of the cut region. -/
def cutRegion : Set ((Fin 7 → ℝ) × (Fin 3 → ℝ)) :=
  doubleAlong 0 (doubleAlong 1 (doubleAlong 2 positionRelation))

/-- The point of a strand at the height `t` over its middle. -/
def strandPoint (v : GapStrand len) (t : ℝ) : Fin 3 → ℝ :=
  ![4 * ((v.1.1 : ℕ) : ℝ), 4 * ((v.1.2 : ℕ) : ℝ), 4 * ((v.2 : ℕ) : ℝ) - 2 + t]

/-- The double of a strand between two beads. -/
def cutStrand (v : GapStrand len) : Set ((Fin 7 → ℝ) × (Fin 3 → ℝ)) :=
  doubleAlong 0 ((fun t => (![cutPosition (strandPoint v t) 0, 0, 0, 0, 0, 0,
    cutPosition (strandPoint v t) 6], regionCollapse 1 (strandPoint v t))) '' Set.Ioo (-2) 2)

/-- The place of a bead. -/
def beadPoint (e : GapBead len) : Fin 3 → ℝ :=
  ![4 * ((e.1.1 : ℕ) : ℝ), 4 * ((e.1.2 : ℕ) : ℝ), 4 * ((e.2 : ℕ) : ℝ)]

/-- A bead. -/
def cutBead (e : GapBead len) : Set ((Fin 7 → ℝ) × (Fin 3 → ℝ)) :=
  {(0, beadPoint e)}

/-! ### The framings -/

/-- The part of the framing of the cut region near the strands. -/
def strandWeight (q : Fin 3 → ℝ) : ℝ :=
  Real.smoothTransition (5 - 8 * (gapOffset (q 0) ^ 2 + gapOffset (q 1) ^ 2))

/-- The part of the framing of a strand near the beads. -/
def beadWeight (q : Fin 3 → ℝ) : ℝ :=
  Real.smoothTransition (17 - 32 * gapOffset (q 2) ^ 2)

/-- The value of the framing of the cut region at the vector `u` at the position `y` over the point
`q`: near the strands the framing of the links, away from them the component of `u` in space. -/
def cutFrame (y : Fin 7 → ℝ) (q : Fin 3 → ℝ) :
    (Fin 7 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun u := !₂[
    (1 - strandWeight q) * u.2 0 +
      strandWeight q * (u.1 3 + (u.1 1 + upperRise (y 1) * u.1 0) * y 3),
    (1 - strandWeight q) * u.2 1 +
      strandWeight q * (u.1 4 + (u.1 1 + upperRise (y 1) * u.1 0) * y 4),
    (1 - strandWeight q * beadWeight q) * u.2 2 +
      strandWeight q * beadWeight q * (u.1 6 + u.1 0 * y 6)]
  map_add' u w := by
    ext d
    fin_cases d <;> simp <;> ring
  map_smul' s u := by
    ext d
    fin_cases d <;> simp <;> ring

/-- The value of the framing of a strand. -/
def strandRegionFrame (y : Fin 7 → ℝ) (q : Fin 3 → ℝ) :
    (Fin 7 → ℝ) × (Fin 3 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := !₂[cutFrame y q u 2]
  map_add' u w := by
    ext d
    fin_cases d
    simp
  map_smul' s u := by
    ext d
    fin_cases d
    simp

/-- The framed strata of the cut region. -/
def cutGraphs (len : Fin 3 → ℕ) (l : ℕ) : ∀ j : Fin 4, Set ((gapDatum len).toShape.Graph j l)
  | 0 => regionGraph (constantRelation l cutRegion) 3 PUnit.unit cutFrame
  | 1 => ∅
  | 2 => ⋃ v : GapStrand len, regionGraph (constantRelation l (cutStrand v)) 1 v strandRegionFrame
  | 3 => ⋃ e : GapBead len, regionGraph (constantRelation l (cutBead e)) 0 e fun _ _ => 0

end Supplements

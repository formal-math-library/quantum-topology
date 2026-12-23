import Canon.Lemmas.RibbonDiagram.Sweep.Region

/-!
# First invariants of a sweep

The pictures drawn by events that fit keep the pairing of the ends of arcs, have no circle
without crossings, and number their regions soundly.  Names of arcs and of regions only merge.
-/

universe u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The arc that ends at the dart `d`, under the number it got when it was drawn. -/
def LinkState.rawArc (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) : ℕ :=
  quad ((s.crossings.get d.1).1.1, (s.crossings.get d.1).2.1.1,
    (s.crossings.get d.1).2.2.1, (s.crossings.get d.1).2.2.2.1) d.2

/-- The arc at a dart is the name of the arc that was drawn there. -/
theorem LinkState.arcAt_eq (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) :
    s.arcAt d = s.name (s.rawArc d) := rfl

/-- The region at the corner `i` of the crossing number `c`. -/
def RegionState.corner (r : RegionState) (c : ℕ) (i : ZMod 4) : ℕ :=
  quad (r.corners.getD c (0, 0, 0, 0)) i

/-- The region seen by a dart, under the number by which it is known. -/
def RegionState.kappa (r : RegionState) {n : ℕ} (d : Fin n × ZMod 4) : ℕ :=
  r.name (r.corner d.1 d.2)

/-! ### Runs -/

/-- Events that fit keep the picture and its regions reachable. -/
theorem reach_drawAll {x : List (LinkStrand C) × LinkState C} {r : RegionState}
    (h : Reach x r) (es : List (SweepEvent C)) (hes : AllFit es x) :
    Reach (drawAll es x) (regionRun es x r) := by
  induction es generalizing x r with
  | nil => exact h
  | cons e es ih => exact ih (Reach.step e h hes.1) hes.2

/-- The events of two lists, one after the other, fit when those of the first list fit and
those of the second fit the picture drawn by the first. -/
theorem allFit_append {es es' : List (SweepEvent C)} {x : List (LinkStrand C) × LinkState C} :
    AllFit (es ++ es') x ↔ AllFit es x ∧ AllFit es' (drawAll es x) := by
  induction es generalizing x with
  | nil => simp [AllFit]
  | cons e es ih => simp [AllFit, ih, and_assoc]

/-- The regions after two lists of events, one after the other. -/
theorem regionRun_append (es es' : List (SweepEvent C)) (x : List (LinkStrand C) × LinkState C)
    (r : RegionState) :
    regionRun (es ++ es') x r = regionRun es' (drawAll es x) (regionRun es x r) := by
  induction es generalizing x r with
  | nil => rfl
  | cons e es ih => exact ih _ _

/-- The empty picture. -/
abbrev emptyPicture : List (LinkStrand C) × LinkState C := ([], (0, [], fun a => a, [], true))

end RibbonDiagramB

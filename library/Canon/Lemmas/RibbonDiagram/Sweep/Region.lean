import Canon.Lemmas.RibbonDiagram.Sweep.Label

/-!
# The regions of a sweep

While a picture is swept from the bottom, the intervals between the open strands lie in regions
of the plane below the sweeping line.  This file numbers the regions: a cup and a crossing open a
new region, a cap joins the regions on its two sides, and the two parts of an interval split by
a cup lie in one region.  For every crossing the regions at its four corners are recorded, and
for every arc the regions on its two sides.

## Main definitions

* `RibbonDiagramB.RegionState`: the regions of an unfinished picture.
* `RibbonDiagramB.SweepEvent.regionStep`: the effect of an event on the regions.
* `RibbonDiagramB.SweepEvent.Fits`: the event can be performed on a row of strands.
* `RibbonDiagramB.Reach`: the pictures, with their regions, drawn by events that fit.
* `RibbonDiagramB.RegionState.Balanced`: every region has exactly one token or marker.
-/

universe u

namespace RibbonDiagramB

/-- The regions of an unfinished picture: the regions of the intervals of the row of open
strands, from left to right; the function that sends the number of a region to the number under
which it is known, two regions joined by a cap being one region; the number of regions numbered
so far; for each crossing the regions at its four corners (left, bottom, right, top: the corner
at the place `i` is the one seen by the dart `i`); for each arc the regions on its left and on
its right, for the direction of the strand; and the number of caps whose two sides were already
one region. -/
structure RegionState where
  /-- The regions of the intervals of the row. -/
  row : List ℕ
  /-- The number under which a region is known. -/
  name : ℕ → ℕ
  /-- The number of regions numbered so far. -/
  fresh : ℕ
  /-- The regions at the four corners of the crossings. -/
  corners : List (ℕ × ℕ × ℕ × ℕ)
  /-- The regions on the left and on the right of the arcs. -/
  side : ℕ → ℕ × ℕ
  /-- The number of caps that joined a region to itself. -/
  selfMerges : ℕ

namespace RegionState

/-- The regions of the empty picture: one region, the whole plane. -/
def init : RegionState := ⟨[0], fun a => a, 1, [], fun _ => (0, 0), 0⟩

/-- The number of intervals marked `true` by the labelling `l` that lie in the region `a`. -/
def tokens (r : RegionState) (l : List Bool) (a : ℕ) : ℕ :=
  (r.row.zip l).countP fun x => x.2 && decide (r.name x.1 = r.name a)

/-- The number of crossings whose corner used in `s` lies in the region `a`. -/
def marks (r : RegionState) (s : List (ZMod 4)) (a : ℕ) : ℕ :=
  (r.corners.zip s).countP fun x => decide (r.name (quad x.1 x.2) = r.name a)

/-- The number of the regions of the list `cuts` that are the region `a`. -/
def cutMarks (r : RegionState) (cuts : List ℕ) (a : ℕ) : ℕ :=
  cuts.countP fun c => decide (r.name c = r.name a)

/-- A history is balanced, for the regions `cuts` next to a cut strand, when it labels the
intervals of the row, uses a corner at every crossing, and every region contains exactly one
interval marked `true`, used corner or side of the cut strand. -/
def Balanced (r : RegionState) (cuts : List ℕ) (h : SweepEvent.LabelHist) : Prop :=
  h.1.length = r.row.length ∧ h.2.length = r.corners.length ∧
    ∀ a < r.fresh, r.tokens h.1 a + r.marks h.2 a + r.cutMarks cuts a = 1

instance (r : RegionState) (cuts : List ℕ) (h : SweepEvent.LabelHist) :
    Decidable (r.Balanced cuts h) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- A list of histories is exact when it contains the balanced histories, once each. -/
def Exact (r : RegionState) (cuts : List ℕ) (st : List SweepEvent.LabelHist) : Prop :=
  ∀ h, st.count h = if r.Balanced cuts h then 1 else 0

/-- The numbering of the regions is sound: the regions in sight are numbered, a region is known
under the number of a numbered region, names are stable, and the two unbounded intervals lie
in one region. -/
structure WF (r : RegionState) : Prop where
  row_lt : ∀ a ∈ r.row, a < r.fresh
  corners_lt : ∀ k ∈ r.corners, ∀ i : ZMod 4, quad k i < r.fresh
  name_lt : ∀ a < r.fresh, r.name a < r.fresh
  name_name : ∀ a, r.name (r.name a) = r.name a
  name_ge : ∀ a, r.fresh ≤ a → r.name a = a
  outer : ∃ a b, r.row.head? = some a ∧ r.row.getLast? = some b ∧ r.name a = r.name b

end RegionState

namespace SweepEvent

variable {C : Type u}

/-- The effect of an event on the regions, for the row of strands and the picture `x` on which
the event is performed.

* `cup p V` opens a new region between its two strands, on the right of the arc; the two parts
  of the interval `p` keep its region.
* `cross p o` opens a new region above the crossing; the corners are the regions of the
  intervals `p`, `p + 1`, `p + 2` and the new one.
* `curl p o` opens a new region inside the loop.
* `cap p` joins the regions of the intervals `p` and `p + 2`: the second is known from now on
  by the number of the first. -/
def regionStep : SweepEvent C → List (LinkStrand C) × LinkState C → RegionState → RegionState
  | cup p _, x, r =>
    match r.row.drop p with
    | y :: post =>
      { r with
        row := r.row.take p ++ y :: r.fresh :: y :: post
        fresh := r.fresh + 1
        side := Function.update r.side x.2.fresh (y, r.fresh) }
    | [] => r
  | cross p _, x, r =>
    match r.row.drop p, x.1.drop p with
    | y :: m :: z :: post, a :: b :: _ =>
      { r with
        row := r.row.take p ++ y :: r.fresh :: z :: post
        fresh := r.fresh + 1
        corners := r.corners ++ [(y, m, z, r.fresh)]
        side := Function.update
          (Function.update r.side x.2.fresh (if a.2.2 then (r.fresh, z) else (z, r.fresh)))
          (x.2.fresh + 1) (if b.2.2 then (y, r.fresh) else (r.fresh, y)) }
    | _, _ => r
  | curl p _, x, r =>
    match r.row.drop p, x.1.drop p with
    | y :: z :: _, a :: _ =>
      { r with
        fresh := r.fresh + 1
        corners := r.corners ++ [(y, z, r.fresh, z)]
        side := Function.update
          (Function.update r.side x.2.fresh (if a.2.2 then (z, r.fresh) else (r.fresh, z)))
          (x.2.fresh + 1) (if a.2.2 then (y, z) else (z, y)) }
    | _, _ => r
  | cap p, _, r =>
    match r.row.drop p with
    | y :: _ :: z :: post =>
      if r.name y = r.name z then
        { r with
          row := r.row.take p ++ y :: post
          selfMerges := r.selfMerges + 1 }
      else
        { r with
          row := r.row.take p ++ y :: post
          name := fun a => if r.name a = r.name z then r.name y else r.name a }
    | _ => r

/-- The regions after a list of events. -/
def regionRun : List (SweepEvent C) → List (LinkStrand C) × LinkState C → RegionState →
    RegionState
  | [], _, r => r
  | e :: es, x, r => regionRun es (e.draw x) (e.regionStep x r)

/-- The event can be performed on the row `l` of open strands: the strands it acts on are
there, and a cap finds a strand directed downwards followed by a strand directed upwards. -/
def Fits : SweepEvent C → List (LinkStrand C) → Prop
  | cross p _, l => p + 1 < l.length
  | curl p _, l => p < l.length
  | cup p _, l => p ≤ l.length
  | cap p, l => ∃ a b, l[p]? = some a ∧ l[p + 1]? = some b ∧ a.2.2 = false ∧ b.2.2 = true

/-- Every event of the list fits the row on which it is performed. -/
def AllFit : List (SweepEvent C) → List (LinkStrand C) × LinkState C → Prop
  | [], _ => True
  | e :: es, x => e.Fits x.1 ∧ AllFit es (e.draw x)

end SweepEvent

/-- The pictures, with their regions, that are drawn from the empty picture by events that
fit. -/
inductive Reach {C : Type u} : List (LinkStrand C) × LinkState C → RegionState → Prop
  | init : Reach ([], (0, [], fun a => a, [], true)) RegionState.init
  | step {x : List (LinkStrand C) × LinkState C} {r : RegionState} (e : SweepEvent C) :
      Reach x r → e.Fits x.1 → Reach (e.draw x) (e.regionStep x r)

end RibbonDiagramB

import Canon.Lemmas.RibbonDiagram.Sweep.Events

/-!
# The label model of a sweep

A row of `n` open strands cuts the line of the sweep into `n + 1` intervals, numbered from `0`
on the left.  A labelling marks every interval `true` or `false`; an event of the sweep sends a
labelling to a list of labellings, and a crossing records which of its four corners was used.
-/

universe u

namespace RibbonDiagramB

namespace SweepEvent

variable {C : Type u}

/-- The labellings that follow a labelling `l` of the intervals under an event, each with the
corner used at the crossing the event draws, if it draws one (`0` left, `1` bottom, `2` right,
`3` top, the numbers of the darts of the crossing that see these corners).

* `cup p V`, in the interval `p`: the new inner interval is `true`, and the label of the split
  interval goes to one of its two parts.
* `cross p o`, the intervals `p`, `p + 1`, `p + 2` being on the left, between and on the right
  of the two strands: the bottom corner is used if the middle label is `true`, and the new
  middle label is `true`; otherwise the top corner is used and the new middle label is `false`,
  or a `true` side label becomes `false`, its corner is used, and the new middle label is `true`.
* `curl p o`: the labels are kept and the corner inside the loop is used.
* `cap p`: the middle label must be `false` and one side label `true`; the merged interval is
  `true` when both are. -/
def labelSucc : SweepEvent C → List Bool → List (List Bool × Option (ZMod 4))
  | cup p _, l =>
    match l.drop p with
    | true :: post =>
      [(l.take p ++ true :: true :: false :: post, none),
        (l.take p ++ false :: true :: true :: post, none)]
    | false :: post => [(l.take p ++ false :: true :: false :: post, none)]
    | [] => []
  | cross p _, l =>
    match l.drop p with
    | x :: true :: y :: post => [(l.take p ++ x :: true :: y :: post, some 1)]
    | x :: false :: y :: post =>
      (l.take p ++ x :: false :: y :: post, some 3) ::
        ((if x then [(l.take p ++ false :: true :: y :: post, some 0)] else []) ++
          if y then [(l.take p ++ x :: true :: false :: post, some 2)] else [])
    | _ => []
  | curl _ _, l => [(l, some 2)]
  | cap p, l =>
    match l.drop p with
    | x :: false :: y :: post => if x || y then [(l.take p ++ (x && y) :: post, none)] else []
    | _ => []

/-- A history of the label model: a labelling of the intervals of the current row, and the
corners used at the crossings drawn so far, in the order of the crossings. -/
abbrev LabelHist : Type := List Bool × List (ZMod 4)

/-- One event of the label model on a list of histories. -/
def labelStep (e : SweepEvent C) (st : List LabelHist) : List LabelHist :=
  st.flatMap fun x => (e.labelSucc x.1).map fun y =>
    (y.1, match y.2 with
      | some i => x.2 ++ [i]
      | none => x.2)

/-- The events of a list, one after the other, on a list of histories. -/
def labelRun (es : List (SweepEvent C)) (st : List LabelHist) : List LabelHist :=
  es.foldl (fun st e => e.labelStep st) st

/-- The cut of the strand at the position `q`: the two intervals next to it must be `true` and
become `false`. -/
def labelCut (q : ℕ) (st : List LabelHist) : List LabelHist :=
  st.flatMap fun x =>
    match x.1.drop q with
    | true :: true :: post => [(x.1.take q ++ false :: false :: post, x.2)]
    | _ => []

variable {R : Type*} [CommRing R]

/-- The weight of a history: the product of the weights `wt c i` of the corner `i` used at the
crossing number `c`. -/
def histWeight (wt : ℕ → ZMod 4 → R) (s : List (ZMod 4)) : R :=
  (s.zipIdx.map fun x => wt x.2 x.1).prod

/-- The read-out of the label model for the events `es` (a sweep of a closed picture without its
last cap), cut after `t` events on the strand at the position `q`: the sum of the weights of the
histories that end with all three labels `false`. -/
def readout (wt : ℕ → ZMod 4 → R) (es : List (SweepEvent C)) (t q : ℕ) : R :=
  (((labelRun (es.drop t) (labelCut q (labelRun (es.take t) [([true], [])]))).filter
    fun x => x.1 = [false, false, false]).map fun x => histWeight wt x.2).sum

end SweepEvent

end RibbonDiagramB

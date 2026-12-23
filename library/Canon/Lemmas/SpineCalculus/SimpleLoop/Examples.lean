/-
Loops on the cusp of the figure-eight knot.
-/
import Canon.Lemmas.KnotResurgence.FigureEightCusp
import Canon.Lemmas.TuraevViro.IdealExamples
import Canon.ThreeDIndex.NormalMulticurve

/-!
# Loops on the figure-eight cusp

`longLoop` runs through every triangle once, `shortLoopReversed` and `shortLoopTwice` run along
`shortLoop` backwards and twice.  `nestedLoop` runs along the simple curve `nestedCurve`, which
passes two corners twice; its first step is the outer of the two arcs there.  `curledLoop` has the
class of `shortLoop` and crosses itself, passing each corner at most once.
-/

noncomputable section

open Equiv

namespace SpineCalculus.LoopExamples

open TuraevViro TuraevViro.GluedTetrahedra

open IdealExamples FigureEightCusp

/-- A loop of eight steps, through each triangle of the figure-eight cusp once. -/
@[reducible] def longLoop : figureEight.CuspLoop where
  n := 7
  step := ![(false, ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)),
    (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
    (true, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (false, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)),
    (true, ofValues ![3, 0, 2, 1] ![1, 3, 2, 0] (by decide) (by decide)),
    (false, ofValues ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)),
    (true, ofValues ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The short loop run backwards. -/
@[reducible] def shortLoopReversed : figureEight.CuspLoop where
  n := 1
  step := ![(true, ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)),
    (false, Equiv.swap 2 3)]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The short loop run twice. -/
@[reducible] def shortLoopTwice : figureEight.CuspLoop where
  n := 3
  step := ![(false, 1), (true, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide)),
    (false, 1), (true, ofValues ![2, 0, 3, 1] ![1, 3, 0, 2] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- A loop of ten steps that passes two corners twice, first on the outer arc. -/
@[reducible] def nestedLoop : figureEight.CuspLoop where
  n := 9
  step := ![(true, ofValues ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)),
    (false, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (true, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
    (false, ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)),
    (true, ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)),
    (true, ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)),
    (false, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

/-- The simple curve along which `nestedLoop` runs. -/
abbrev nestedCurve : figureEight.NormalMulticurve where
  arcs t a c := if (t, a, c) = (true, 0, 2) ∨ (t, a, c) = (false, 3, 1) then [true, false]
    else if (t, a, c) = (false, 2, 1) ∨ (t, a, c) = (true, 3, 1) ∨ (t, a, c) = (false, 2, 0) ∨
      (t, a, c) = (true, 2, 3) ∨ (t, a, c) = (false, 0, 1) ∨ (t, a, c) = (true, 2, 1) then [true]
    else []
  arcs_self := by decide
  arcs_ideal _ _ _ h := absurd trivial h
  sign_perm := by decide
  glue := by unfold sideCrossings; decide +kernel

/-- A loop in the class of `shortLoop` that crosses itself: no two of its ten steps share a
corner. -/
@[reducible] def curledLoop : figureEight.CuspLoop where
  n := 9
  step := ![(false, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (true, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (false, ofValues ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)),
    (true, ofValues ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide)),
    (false, ofValues ![2, 1, 3, 0] ![3, 1, 0, 2] (by decide) (by decide)),
    (true, ofValues ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)),
    (false, ofValues ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)),
    (true, ofValues ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)),
    (false, ofValues ![3, 1, 2, 0] ![3, 1, 2, 0] (by decide) (by decide)),
    (true, ofValues ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide))]
  ideal_step _ := trivial
  tet_step_succ := by decide +kernel
  vertex_step_succ := by decide +kernel

end SpineCalculus.LoopExamples

end

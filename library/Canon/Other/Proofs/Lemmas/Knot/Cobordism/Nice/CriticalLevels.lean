import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Degenerations

/-!
# The systems excluded at critical levels

A generic surface has finitely many critical points, non-degenerate, nowhere vertical, at different
times and alone over their places, and the rest of each critical slice has a projection in general
position. Each failure is a system with more equations than its points and unknowns have freedom.

## Main definitions

* `SurfaceDegeneration.IsExcludedAtCriticalLevels`: the systems;
* `SurfaceDegeneration.numUnknowns_lt_of_isExcludedAtCriticalLevels`: their count.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon.SurfaceDegeneration

/-- A critical point with a null direction of the Hessian. -/
def degenerateCritical (b : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 1
  numEquations := 4
  shape z _ := curveShape b (z 0) 0 0
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 3, timeEntry 0 4]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective _ y := ⟨planeTimeJet 0 0 ![![0, y 0, y 1, y 2, y 3, 0, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A critical point with a vertical tangent vector. -/
def verticalCritical (b : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 1
  numEquations := 4
  shape z _ := curveShape b (z 0) 0 0
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 1 0, spaceEntry 0 1 1]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective _ y := ⟨planeTimeJet ![![0, y 2, 0, 0, 0, 0, 0]] ![![0, y 3, 0, 0, 0, 0, 0]]
      ![![0, y 0, y 1, 0, 0, 0, 0]], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- Two critical points at one time. -/
def twoCriticalAtTime : SurfaceDegeneration 2 where
  numUnknowns := 0
  numEquations := 5
  shape _ _ := straightShape
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 1 1, timeEntry 1 2,
    timeEntry 0 0 - timeEntry 1 0]
  contDiff_shape := contDiff_const
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_straightShape
  surjective _ y := ⟨planeTimeJet 0 0 ![![y 4, y 0, y 1, 0, 0, 0, 0], ![0, y 2, y 3, 0, 0, 0, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A point over a critical point. -/
def overCritical : SurfaceDegeneration 2 where
  numUnknowns := 0
  numEquations := 5
  shape _ _ := straightShape
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 0 0 - spaceEntry 1 0 0,
    spaceEntry 0 0 1 - spaceEntry 1 0 1, timeEntry 0 0 - timeEntry 1 0]
  contDiff_shape := contDiff_const
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_straightShape
  surjective _ y := ⟨planeTimeJet ![![y 2, 0, 0, 0, 0, 0, 0], 0] ![![y 3, 0, 0, 0, 0, 0, 0], 0]
      ![![y 4, y 0, y 1, 0, 0, 0, 0], 0], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A vertical tangent of a slice at a critical time. -/
def verticalAtCriticalTime (b : Bool) : SurfaceDegeneration 2 where
  numUnknowns := 1
  numEquations := 6
  shape z := ![straightShape, curveShape b (z 0) 0 0]
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 0 - timeEntry 1 0, timeEntry 1 1,
    spaceEntry 1 1 0, spaceEntry 1 1 1]
  contDiff_shape := contDiff_pi.2 fun l => contDiff_pi.2 fun j => by
    cases b <;> fin_cases l <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne z l := by
    fin_cases l <;> simp [bendArea_curveShape, bendArea_straightShape]
  surjective _ y := ⟨planeTimeJet ![0, ![0, y 4, 0, 0, 0, 0, 0]] ![0, ![0, y 5, 0, 0, 0, 0, 0]]
      ![![y 2, y 0, y 1, 0, 0, 0, 0], ![0, y 3, 0, 0, 0, 0, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A tangency of projected slices at a critical time. -/
def tangencyAtCriticalTime (b b' : Bool) : SurfaceDegeneration 3 where
  numUnknowns := 3
  numEquations := 10
  shape z := ![straightShape, curveShape b (z 0) 0 0, curveShape b' (z 1) 0 0]
  eqs z := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 0 - timeEntry 1 0,
    timeEntry 0 0 - timeEntry 2 0, spaceEntry 1 0 0 - spaceEntry 2 0 0,
    spaceEntry 1 0 1 - spaceEntry 2 0 1, timeEntry 1 1, timeEntry 2 1,
    spaceEntry 2 1 0 - z 2 • spaceEntry 1 1 0, spaceEntry 2 1 1 - z 2 • spaceEntry 1 1 1]
  contDiff_shape := contDiff_pi.2 fun l => contDiff_pi.2 fun j => by
    cases b <;> cases b' <;> fin_cases l <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs r J := by fin_cases r <;> simp <;> fun_prop
  bendArea_ne z l := by
    fin_cases l <;> simp [bendArea_curveShape, bendArea_straightShape]
  surjective _ y := ⟨planeTimeJet ![0, ![y 4, 0, 0, 0, 0, 0, 0], ![0, y 8, 0, 0, 0, 0, 0]]
      ![0, ![y 5, 0, 0, 0, 0, 0, 0], ![0, y 9, 0, 0, 0, 0, 0]]
      ![![0, y 0, y 1, 0, 0, 0, 0], ![-y 2, y 6, 0, 0, 0, 0, 0], ![-y 3, y 7, 0, 0, 0, 0, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A triple point of projected slices at a critical time. -/
def tripleAtCriticalTime : SurfaceDegeneration 4 where
  numUnknowns := 0
  numEquations := 9
  shape _ _ := straightShape
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 0 - timeEntry 1 0,
    timeEntry 0 0 - timeEntry 2 0, timeEntry 0 0 - timeEntry 3 0,
    spaceEntry 1 0 0 - spaceEntry 2 0 0, spaceEntry 1 0 1 - spaceEntry 2 0 1,
    spaceEntry 1 0 0 - spaceEntry 3 0 0, spaceEntry 1 0 1 - spaceEntry 3 0 1]
  contDiff_shape := contDiff_const
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_straightShape
  surjective _ y := ⟨planeTimeJet ![0, 0, ![-y 5, 0, 0, 0, 0, 0, 0], ![-y 7, 0, 0, 0, 0, 0, 0]]
      ![0, 0, ![-y 6, 0, 0, 0, 0, 0, 0], ![-y 8, 0, 0, 0, 0, 0, 0]]
      ![![0, y 0, y 1, 0, 0, 0, 0], ![-y 2, 0, 0, 0, 0, 0, 0], ![-y 3, 0, 0, 0, 0, 0, 0],
        ![-y 4, 0, 0, 0, 0, 0, 0]], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- The systems that a generic surface avoids at its critical times. -/
inductive IsExcludedAtCriticalLevels : ∀ {k : ℕ}, SurfaceDegeneration k → Prop
  | degenerateCritical (b : Bool) : IsExcludedAtCriticalLevels (degenerateCritical b)
  | verticalCritical (b : Bool) : IsExcludedAtCriticalLevels (verticalCritical b)
  | twoCriticalAtTime : IsExcludedAtCriticalLevels twoCriticalAtTime
  | overCritical : IsExcludedAtCriticalLevels overCritical
  | verticalAtCriticalTime (b : Bool) : IsExcludedAtCriticalLevels (verticalAtCriticalTime b)
  | tangencyAtCriticalTime (b b' : Bool) :
      IsExcludedAtCriticalLevels (tangencyAtCriticalTime b b')
  | tripleAtCriticalTime : IsExcludedAtCriticalLevels tripleAtCriticalTime

/-- Each of these systems has more equations than the points and unknowns have freedom. -/
lemma numUnknowns_lt_of_isExcludedAtCriticalLevels {k : ℕ} {D : SurfaceDegeneration k}
    (h : D.IsExcludedAtCriticalLevels) : k ≤ 4 ∧ 2 * k + D.numUnknowns < D.numEquations := by
  cases h <;> exact ⟨by norm_num, by decide +revert⟩

end Canon.SurfaceDegeneration

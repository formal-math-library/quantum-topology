import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.Avoid
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-!
# The degenerations that nice surfaces lack

Each is a system of equations on the jets at one or two points of a surface that has more equations
than the points, the further unknowns and one parameter of a path of surfaces together.

## Main definitions

* `SurfaceDegeneration.IsExcludedInPaths`: the systems;
* `SurfaceDegeneration.IsExcludedInPaths.numUnknowns_lt`: their count.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Canon

/-- The time in the entry of order `i` of the jet at the point `l`. -/
def timeEntry {k : ℕ} (l : Fin k) (i : Fin 7) : (Fin k → Fin 7 → SpaceTime) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin 7 → SpaceTime) l))

/-- The coordinate `j` of space in the entry of order `i` of the jet at the point `l`. -/
def spaceEntry {k : ℕ} (l : Fin k) (i : Fin 7) (j : Fin 3) :
    (Fin k → Fin 7 → SpaceTime) →L[ℝ] ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).comp
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)).comp
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin 7 → SpaceTime) l))

/-- The time of an entry. -/
@[simp] lemma timeEntry_apply {k : ℕ} (l : Fin k) (i : Fin 7) (J : Fin k → Fin 7 → SpaceTime) :
    timeEntry l i J = (J l i).2 := rfl

/-- A coordinate of an entry. -/
@[simp] lemma spaceEntry_apply {k : ℕ} (l : Fin k) (i : Fin 7) (j : Fin 3)
    (J : Fin k → Fin 7 → SpaceTime) : spaceEntry l i j J = (J l i).1 j := rfl

/-- The shape that leaves the parameters straight. -/
def straightShape : Fin 4 → ℝ × ℝ := ![(0, 1), (1, 0), 0, 0]

/-- A curve through a point as a graph over one of the two axes: `μ`, `α`, `β` are its first three
derivatives. -/
def curveShape (b : Bool) (μ α β : ℝ) : Fin 4 → ℝ × ℝ :=
  if b then ![(1, μ), (0, 1), (0, α), (0, β)] else ![(μ, 1), (1, 0), (α, 0), (β, 0)]

/-- A curve through a point with any speed and any two further derivatives. -/
def scaledShape (b pos : Bool) (μ ν : ℝ) (a a' : ℝ × ℝ) : Fin 4 → ℝ × ℝ :=
  ![(if pos then Real.exp ν else -Real.exp ν) • (if b then (1, μ) else (μ, 1)),
    if b then (0, 1) else (1, 0), a, a']

/-- The straight shape is immersed. -/
lemma bendArea_straightShape : bendArea straightShape ≠ 0 := by simp [bendArea, straightShape]

/-- The shapes of curves are immersed. -/
lemma bendArea_curveShape (b : Bool) (μ α β : ℝ) : bendArea (curveShape b μ α β) ≠ 0 := by
  cases b <;> simp [bendArea, curveShape]

/-- The shapes of curves with a speed are immersed. -/
lemma bendArea_scaledShape (b pos : Bool) (μ ν : ℝ) (a a' : ℝ × ℝ) :
    bendArea (scaledShape b pos μ ν a a') ≠ 0 := by
  cases b <;> cases pos <;> simp [bendArea, scaledShape]

/-- The jet with prescribed times and plane coordinates. -/
def planeTimeJet {k : ℕ} (x y t : Fin k → Fin 7 → ℝ) (l : Fin k) (i : Fin 7) : SpaceTime :=
  (!₂[x l i, y l i, 0], t l i)

namespace SurfaceDegeneration

/-- A critical point with a degenerate direction and no cubic term along it. -/
def flatCritical (b : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 1
  numEquations := 5
  shape z _ := curveShape b (z 0) 0 0
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 3, timeEntry 0 4, timeEntry 0 6]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective _ y := ⟨planeTimeJet 0 0 ![![0, y 0, y 1, y 2, y 3, 0, y 4]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A critical point with Hessian zero. -/
def flatHessian : SurfaceDegeneration 1 where
  numUnknowns := 0
  numEquations := 5
  shape _ _ := straightShape
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 3, timeEntry 0 4, timeEntry 0 5]
  contDiff_shape := contDiff_const
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_straightShape
  surjective _ y := ⟨planeTimeJet 0 0 ![![0, y 0, y 1, y 2, y 3, y 4, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A critical point with a vertical tangent vector along which the time is flat. -/
def flatVerticalCritical (b : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 1
  numEquations := 5
  shape z _ := curveShape b (z 0) 0 0
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 1 0, spaceEntry 0 1 1, timeEntry 0 3]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective _ y := ⟨planeTimeJet ![![0, y 2, 0, 0, 0, 0, 0]] ![![0, y 3, 0, 0, 0, 0, 0]]
      ![![0, y 0, y 1, y 4, 0, 0, 0]], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A degenerate critical point with a vertical tangent vector, the null direction having slope
`z 1` over that vector. -/
def degenerateVerticalCritical (b : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 2
  numEquations := 6
  shape z _ := curveShape b (z 0) 0 0
  eqs z := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 1 0, spaceEntry 0 1 1,
    timeEntry 0 5 + z 1 • timeEntry 0 4, timeEntry 0 4 + z 1 • timeEntry 0 3]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs r J := by fin_cases r <;> simp <;> fun_prop
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective z y := ⟨planeTimeJet ![![0, y 2, 0, 0, 0, 0, 0]] ![![0, y 3, 0, 0, 0, 0, 0]]
      ![![0, y 0, y 1, 0, y 5, y 4 - z 1 * y 5, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A critical point whose tangent plane is seen as a point. -/
def blindCritical : SurfaceDegeneration 1 where
  numUnknowns := 0
  numEquations := 6
  shape _ _ := straightShape
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 1 0, spaceEntry 0 1 1, spaceEntry 0 2 0,
    spaceEntry 0 2 1]
  contDiff_shape := contDiff_const
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_straightShape
  surjective _ y := ⟨planeTimeJet ![![0, y 2, y 4, 0, 0, 0, 0]] ![![0, y 3, y 5, 0, 0, 0, 0]]
      ![![0, y 0, y 1, 0, 0, 0, 0]], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A value at the first point of a functional of the plane coordinates and the time of an entry,
one coefficient of the plane coordinates being one. -/
def obliqueEntry (c : Bool) (η ρ : ℝ) (i : Fin 7) : (Fin 1 → Fin 7 → SpaceTime) →L[ℝ] ℝ :=
  (if c then spaceEntry 0 i 0 + η • spaceEntry 0 i 1
    else η • spaceEntry 0 i 0 + spaceEntry 0 i 1) + ρ • timeEntry 0 i

/-- A critical point with a vertical tangent vector that is not a cross-cap of the map to place
and time. -/
def flatCrossCap (b c : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 3
  numEquations := 7
  shape z _ := curveShape b (z 0) 0 0
  eqs z := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 1 0, spaceEntry 0 1 1,
    obliqueEntry c (z 1) (z 2) 2, obliqueEntry c (z 1) (z 2) 3, obliqueEntry c (z 1) (z 2) 4]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs r J := by fin_cases r <;> cases c <;> simp [obliqueEntry] <;> fun_prop
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective z y := by
    cases c
    · exact ⟨planeTimeJet ![![0, y 2, 0, 0, 0, 0, 0]]
        ![![0, y 3, y 4 - z 2 * y 1, y 5, y 6, 0, 0]] ![![0, y 0, y 1, 0, 0, 0, 0]],
        fun r => by fin_cases r <;> simp [planeTimeJet, obliqueEntry]⟩
    · exact ⟨planeTimeJet ![![0, y 2, y 4 - z 2 * y 1, y 5, y 6, 0, 0]]
        ![![0, y 3, 0, 0, 0, 0, 0]] ![![0, y 0, y 1, 0, 0, 0, 0]],
        fun r => by fin_cases r <;> simp [planeTimeJet, obliqueEntry]⟩

/-- A point over a critical point with a vertical tangent vector. -/
def overVerticalCritical (b : Bool) : SurfaceDegeneration 2 where
  numUnknowns := 1
  numEquations := 7
  shape z := ![curveShape b (z 0) 0 0, straightShape]
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, spaceEntry 0 1 0, spaceEntry 0 1 1,
    spaceEntry 0 0 0 - spaceEntry 1 0 0, spaceEntry 0 0 1 - spaceEntry 1 0 1,
    timeEntry 0 0 - timeEntry 1 0]
  contDiff_shape := contDiff_pi.2 fun l => contDiff_pi.2 fun j => by
    cases b <;> fin_cases l <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne z l := by
    fin_cases l <;> simp [bendArea_curveShape, bendArea_straightShape]
  surjective _ y := ⟨planeTimeJet ![![y 4, y 2, 0, 0, 0, 0, 0], 0] ![![y 5, y 3, 0, 0, 0, 0, 0], 0]
      ![![y 6, y 0, y 1, 0, 0, 0, 0], 0], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A point over a degenerate critical point. -/
def overDegenerateCritical (b : Bool) : SurfaceDegeneration 2 where
  numUnknowns := 1
  numEquations := 7
  shape z := ![curveShape b (z 0) 0 0, straightShape]
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 0 3, timeEntry 0 4,
    spaceEntry 0 0 0 - spaceEntry 1 0 0, spaceEntry 0 0 1 - spaceEntry 1 0 1,
    timeEntry 0 0 - timeEntry 1 0]
  contDiff_shape := contDiff_pi.2 fun l => contDiff_pi.2 fun j => by
    cases b <;> fin_cases l <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne z l := by
    fin_cases l <;> simp [bendArea_curveShape, bendArea_straightShape]
  surjective _ y := ⟨planeTimeJet ![![y 4, 0, 0, 0, 0, 0, 0], 0] ![![y 5, 0, 0, 0, 0, 0, 0], 0]
      ![![y 6, y 0, y 1, y 2, y 3, 0, 0], 0], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- Two critical points one over the other. -/
def criticalOverCritical : SurfaceDegeneration 2 where
  numUnknowns := 0
  numEquations := 7
  shape _ _ := straightShape
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 1 1, timeEntry 1 2,
    spaceEntry 0 0 0 - spaceEntry 1 0 0, spaceEntry 0 0 1 - spaceEntry 1 0 1,
    timeEntry 0 0 - timeEntry 1 0]
  contDiff_shape := contDiff_const
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_straightShape
  surjective _ y := ⟨planeTimeJet ![![y 4, 0, 0, 0, 0, 0, 0], 0] ![![y 5, 0, 0, 0, 0, 0, 0], 0]
      ![![y 6, y 0, y 1, 0, 0, 0, 0], ![0, y 2, y 3, 0, 0, 0, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A vertical horizontal tangent vector over a critical point. -/
def verticalOverCritical (b : Bool) : SurfaceDegeneration 2 where
  numUnknowns := 1
  numEquations := 8
  shape z := ![straightShape, curveShape b (z 0) 0 0]
  eqs _ := ![timeEntry 0 1, timeEntry 0 2, timeEntry 1 1, spaceEntry 1 1 0, spaceEntry 1 1 1,
    spaceEntry 0 0 0 - spaceEntry 1 0 0, spaceEntry 0 0 1 - spaceEntry 1 0 1,
    timeEntry 0 0 - timeEntry 1 0]
  contDiff_shape := contDiff_pi.2 fun l => contDiff_pi.2 fun j => by
    cases b <;> fin_cases l <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne z l := by
    fin_cases l <;> simp [bendArea_curveShape, bendArea_straightShape]
  surjective _ y := ⟨planeTimeJet ![![y 5, 0, 0, 0, 0, 0, 0], ![0, y 3, 0, 0, 0, 0, 0]]
      ![![y 6, 0, 0, 0, 0, 0, 0], ![0, y 4, 0, 0, 0, 0, 0]]
      ![![y 7, y 0, y 1, 0, 0, 0, 0], ![0, y 2, 0, 0, 0, 0, 0]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- A projected slice that stops without turning back. -/
def stoppedSlice (b : Bool) : SurfaceDegeneration 1 where
  numUnknowns := 2
  numEquations := 6
  shape z _ := curveShape b (z 0) (z 1) 0
  eqs _ := ![timeEntry 0 1, timeEntry 0 3, spaceEntry 0 1 0, spaceEntry 0 1 1, spaceEntry 0 3 0,
    spaceEntry 0 3 1]
  contDiff_shape := contDiff_pi.2 fun _ => contDiff_pi.2 fun j => by
    cases b <;> fin_cases j <;> simp [curveShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne _ _ := bendArea_curveShape b _ _ _
  surjective _ y := ⟨planeTimeJet ![![0, y 2, 0, y 4, 0, 0, 0]] ![![0, y 3, 0, y 5, 0, 0, 0]]
      ![![0, y 0, 0, y 1, 0, 0, 0]], fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- Two branches of a projected slice with contact of order three. -/
def osculatingSlices (b b' pos : Bool) : SurfaceDegeneration 2 where
  numUnknowns := 9
  numEquations := 15
  shape z := ![curveShape b (z 0) (z 1) (z 2),
    scaledShape b' pos (z 3) (z 4) (z 5, z 6) (z 7, z 8)]
  eqs _ := ![timeEntry 0 1, timeEntry 0 3, timeEntry 0 6, timeEntry 1 1, timeEntry 1 3,
    timeEntry 1 6, spaceEntry 0 0 0 - spaceEntry 1 0 0, spaceEntry 0 0 1 - spaceEntry 1 0 1,
    timeEntry 0 0 - timeEntry 1 0, spaceEntry 0 1 0 - spaceEntry 1 1 0,
    spaceEntry 0 1 1 - spaceEntry 1 1 1, spaceEntry 0 3 0 - spaceEntry 1 3 0,
    spaceEntry 0 3 1 - spaceEntry 1 3 1, spaceEntry 0 6 0 - spaceEntry 1 6 0,
    spaceEntry 0 6 1 - spaceEntry 1 6 1]
  contDiff_shape := contDiff_pi.2 fun l => contDiff_pi.2 fun j => by
    cases b <;> cases b' <;> cases pos <;> fin_cases l <;> fin_cases j <;>
      simp [curveShape, scaledShape] <;> fun_prop
  contDiff_eqs _ _ := contDiff_const
  bendArea_ne z l := by
    fin_cases l <;> simp [bendArea_curveShape, bendArea_scaledShape]
  surjective _ y := ⟨planeTimeJet ![![y 6, y 9, 0, y 11, 0, 0, y 13], 0]
      ![![y 7, y 10, 0, y 12, 0, 0, y 14], 0]
      ![![y 8, y 0, 0, y 1, 0, 0, y 2], ![0, y 3, 0, y 4, 0, 0, y 5]],
    fun r => by fin_cases r <;> simp [planeTimeJet]⟩

/-- The systems that no surface of a good path may solve. -/
inductive IsExcludedInPaths : ∀ {k : ℕ}, SurfaceDegeneration k → Prop
  | flatCritical (b : Bool) : IsExcludedInPaths (flatCritical b)
  | flatHessian : IsExcludedInPaths flatHessian
  | flatVerticalCritical (b : Bool) : IsExcludedInPaths (flatVerticalCritical b)
  | degenerateVerticalCritical (b : Bool) : IsExcludedInPaths (degenerateVerticalCritical b)
  | blindCritical : IsExcludedInPaths blindCritical
  | flatCrossCap (b c : Bool) : IsExcludedInPaths (flatCrossCap b c)
  | overVerticalCritical (b : Bool) : IsExcludedInPaths (overVerticalCritical b)
  | overDegenerateCritical (b : Bool) : IsExcludedInPaths (overDegenerateCritical b)
  | criticalOverCritical : IsExcludedInPaths criticalOverCritical
  | verticalOverCritical (b : Bool) : IsExcludedInPaths (verticalOverCritical b)
  | stoppedSlice (b : Bool) : IsExcludedInPaths (stoppedSlice b)
  | osculatingSlices (b b' pos : Bool) : IsExcludedInPaths (osculatingSlices b b' pos)

/-- Each excluded system has more equations than a path of surfaces has unknowns. -/
lemma IsExcludedInPaths.numUnknowns_lt {k : ℕ} {D : SurfaceDegeneration k}
    (h : D.IsExcludedInPaths) :
    k ≤ 2 ∧ 1 + 2 * k + D.numUnknowns < D.numEquations := by
  cases h <;> exact ⟨by norm_num, by decide +revert⟩

end SurfaceDegeneration

end Canon

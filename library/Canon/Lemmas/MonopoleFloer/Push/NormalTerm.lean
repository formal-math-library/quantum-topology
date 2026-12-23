/-
The linearised equation over the cylinder near a hill.
-/
import Canon.Lemmas.MonopoleFloer.Signs.PointLine

/-!
# The linearised equation near a hill

A hill changes the linearised equation in the direction normal to the boundary of the blow-up only.
The paths for a hill are near those without it after gauge transformations which depend slowly on
the time.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.hillRate k`: the change of the equation for the radius.
* `FurtherProofs.MonopoleKnot.SliceDatum.normalTerm`: the projection to the normal direction.
* `FurtherProofs.MonopoleKnot.SliceDatum.pathLp`: paths as square integrable sections.
* `FurtherProofs.MonopoleKnot.SliceDatum.Phase`: phases over the cylinder.
-/

open scoped Manifold ContDiff
open Filter Manifold MeasureTheory MonopoleFloer UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot

attribute [local instance] normedSections innerSections

/-- The rate at which a hill of the profile `k` changes small variations of the radius, where the
square of the radius is `s` on the scale of the hill. -/
def hillRate (k : ℝ → ℝ) (s : ℝ) : ℝ := k s + 2 * s * deriv k s

variable (D : SliceDatum)

open Classical in
/-- The projection to the line of the spinor of the point `c`: the direction normal to the boundary
of the blow-up. -/
def normalTerm (c : BlownUp D.Slice) : D.ZeroTerm :=
  if h : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞
      (extendedSection (0, ((0 : D.Slice → Fin 3 → ℝ), c.spinor))) then
    let v : Completion (SmoothSection D.pairs) := D.sectionEquiv (.mk D.isLocalFrameOn _ h)
    (innerSL ℝ v).smulRight v
  else 0

open Classical in
/-- The path `v` as a square integrable section over the cylinder, if it decays. -/
def pathLp (v : ExtendedPath D.Slice) : Lp PairSpace 2 D.metric.cylinder.volume :=
  if h : v ∈ decayingPaths D.Slice then D.pairLp.symm (D.decayingSpaces.value ⟨v, h⟩) else 0

/-- Phases over the cylinder: functions which do not depend on the time far out. -/
structure Phase where
  /-- The function. -/
  toFun : ℝ → D.Slice → ℝ
  /-- The function at early times. -/
  early : D.Slice → ℝ
  /-- The function at late times. -/
  late : D.Slice → ℝ
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × D.Slice => toFun p.1 p.2
  eventually_early : ∀ᶠ t in atBot, toFun t = early
  eventually_late : ∀ᶠ t in atTop, toFun t = late

variable {D}

/-- The gauge transformation `exp (i f)` of a point of the blow-up. -/
abbrev turnPhase (f : D.Slice → ℝ) (c : BlownUp D.Slice) : BlownUp D.Slice :=
  c.gauge (e := D.frame) D.isLocalFrameOn D.field fun y => Complex.exp (f y * Complex.I)

end FurtherProofs.MonopoleKnot.SliceDatum

/-
The integral of a form on configurations in a half space over one point.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceForms
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrating one bulk point out in a half space

A form on configurations of one point more, with a weight supported in a compact set, gives by
integration over the new point in the open half space a form on the configurations of the other
points: the new arguments stand last and are filled with the standard frame.

## Main definitions

* `QuantisationTheory.BVBFV.insertPoint`: the configuration with one point more.
* `QuantisationTheory.BVBFV.fibreIntegrand`: the form contracted with the frame of the new point.
* `QuantisationTheory.BVBFV.halfSpaceFibre`: its integral.

This file contains auxiliary definitions only.
-/

open Set MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {P : Type} [Fintype P] [DecidableEq P] {n q : ℕ}

/-- The configuration `X` with the new point at `u`. -/
def insertPoint (u : EuclideanSpace ℝ (Fin (n + 1))) (X : P → EuclideanSpace ℝ (Fin (n + 1)))
    (o : Option P) : EuclideanSpace ℝ (Fin (n + 1)) :=
  o.elim u X

/-- Velocities of the old points as velocities of all points. -/
def oldPointsInclusion (P : Type) (n : ℕ) :
    (P → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] (Option P → EuclideanSpace ℝ (Fin (n + 1))) :=
  ContinuousLinearMap.pi fun o => o.elim 0 fun i => ContinuousLinearMap.proj i

/-- The standard frame of the new point. -/
def newPointFrame (P : Type) (n : ℕ) (l : Fin (n + 1)) :
    Option P → EuclideanSpace ℝ (Fin (n + 1)) :=
  fun o => o.elim (EuclideanSpace.single l 1) fun _ => 0

/-- The weighted form with the frame of the new point in the last arguments, on the other
points. -/
def fibreIntegrand (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
      (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (X : P → EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ :=
  ρ u • (_root_.BVBFV.frameContraction (newPointFrame P n)
    (Ω (insertPoint u X))).compContinuousLinearMap (oldPointsInclusion P n)

/-- The integral over the new point in the open half space. -/
def halfSpaceFibre (ρ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (Ω : (Option P → EuclideanSpace ℝ (Fin (n + 1))) →
      (Option P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin (q + (n + 1))]→L[ℝ] ℝ)
    (X : P → EuclideanSpace ℝ (Fin (n + 1))) :
    (P → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ :=
  ∫ u in {u | 0 < u 0}, fibreIntegrand ρ Ω X u

end QuantisationTheory.BVBFV

end

/-
The sign of the last crossing of a generator does not depend on the marked surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.CornerTypes
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CrossingMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.ImageParities

/-!
# The sign of the last crossing over marked surfaces

The sign with which the last crossing of a generator is added depends on the half turns of the
angles between the circles alone, and a diffeomorphism that preserves orientation keeps these.

## Main results

* `RefinedNotions.SignedNaturality.lastSign_eq_of_floor_eq`: the half turns of the angles.
* `RefinedNotions.SignedNaturality.markedSign_eq`: all marked surfaces.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FarFloer.Signs hiding crossAngle
open FloerAnalysis.Orientation (IsGeneric)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- The sign of the last angle depends on the half turns of the angles alone. -/
theorem lastSign_eq_of_floor_eq {n : ℕ} {θ θ' : Fin n → ℝ} (h : IsGeneric θ) (h' : IsGeneric θ')
    (e : ∀ k, ⌊θ k / Real.pi⌋ = ⌊θ' k / Real.pi⌋) : lastSign θ = lastSign θ' := by
  unfold lastSign
  split_ifs with hn
  · have : NeZero (n - 1) := ⟨by omega⟩
    exact (congrFun (SignedNecks.cornerSign_eq_of_floor_eq_left (fun _ => h' _) (fun _ => h _)
      (e _).symm) _).trans (SignedNecks.cornerSign_eq_of_floor_eq (fun _ => h' _) (fun _ => h _)
        (fun _ => h' _) fun _ => e _)
  · rfl

/-- **The sign of the last crossing** of a generator is the same on all marked surfaces. -/
theorem markedSign_eq (D : PointedDiagram) (X : MarkedSurface D.Surface) (x : D.Generator) :
    markedSign D X x = lastSign (crossingFrame D.lower D.upper x.1).1 :=
  lastSign_eq_of_floor_eq (isCrossingFrame (markedDiagram D X).isCurveFamily_lower
    (markedDiagram D X).isCurveFamily_upper (markedDiagram D X).crosses
      (markedGenerator D X x).2).isGeneric (isCrossingFrame D.isCurveFamily_lower
        D.isCurveFamily_upper D.crosses x.2).isGeneric
    (floor_crossingFrame_image X.isOrientationPreservingOn D.isCurveFamily_lower
      D.isCurveFamily_upper (markedDiagram D X).isCurveFamily_lower
        (markedDiagram D X).isCurveFamily_upper D.crosses x.2)

end RefinedNotions.SignedNaturality

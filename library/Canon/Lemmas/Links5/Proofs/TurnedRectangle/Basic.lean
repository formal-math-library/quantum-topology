/-
Representatives, right-hand sides and unknowns of a rectangle read at the turned points.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Ends
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Points
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.Shift
import Canon.Lemmas.Links5.Proofs.RegularRectangle.RectangleField
import Canon.Lemmas.Published5.RegularRectangle.Independence

/-!
# Turned rectangles

The turn carries the strip of the rectangle of height `k` onto that of the dual height, and its four
ends to the four ends.  A representative of a rectangle of the dual height read at the turned
points is one of the turned rectangle; its term of order zero and the right-hand sides are
multiplied by the conjugate of the derivative of the turn, in the complex structure.

## Main definitions

* `Links5.IsComplexOn`, `Links5.IsHolomorphicOn`: complex structures on a rectangle and holomorphic
  maps for them.
* `Links5.turnPoint`: the turn of the points.
* `Links5.turnedRep`: the turned representative.
* `Links5.turnSection`, `Links5.turnTarget`: turned unknowns and right-hand sides.
-/

open Set HeegaardFloer FloerAnalysis
open FloerTheory.RectangleSigns (turnStrip turnDeriv)
open FarFloer.ContactIndependence (frameStructure scaleBy)
open Complex (equivRealProdCLM)
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Links5

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- On the rectangle of height `h` the structures of `K` square to minus one. -/
def IsComplexOn (h : ℝ) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ p ∈ Published5.rectangleStrip h, ∀ (q : X) (w : TangentSpace 𝓘(ℝ, Fin d → ℂ) q),
    K (stripPoint p) q (K (stripPoint p) q w) = -w

/-- On the rectangle of height `h` the map of the representative is holomorphic for `K`. -/
def IsHolomorphicOn (h : ℝ) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (r : StripRep d X) : Prop :=
  ∀ p ∈ Published5.rectangleStrip h,
    fderivWithin ℝ (fun q => extChartAt 𝓘(ℝ, Fin d → ℂ) (r.map p) (r.map q)) strip p (1, 0) =
      -(show Fin d → ℂ from K (stripPoint p) (r.map p) (Published5.mapVelocity r p))

/-- The turn of the points of the strip of height `k`. -/
def turnPoint (k : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  holoMap (turnStrip k)

/-- On the rectangle of height `k` the structures of `K'` are those of `K` at the turned points. -/
def IsTurnedStructure (k : ℝ) (K K' : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) : Prop :=
  ∀ p ∈ Published5.rectangleStrip k, K' (stripPoint p) = K (stripPoint (turnPoint k p))

/-- The representative `r`, for the structures `K`, read at the turned points. -/
def turnedRep (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (k : ℝ) :
    StripRep d X :=
  (r.map ∘ turnPoint k, r.frame ∘ turnPoint k, r.coframe ∘ turnPoint k, fun p =>
    (scaleBy (conj (turnDeriv k (equivRealProdCLM.symm p)))
      (frameStructure r K (turnPoint k p))).comp (r.potential (turnPoint k p)))

/-- An unknown read at the turned points. -/
def turnSection (k : ℝ) (ξ : ℝ × ℝ → Fin d → ℂ) : ℝ × ℝ → Fin d → ℂ :=
  (Published5.rectangleStrip k).indicator (ξ ∘ turnPoint k)

/-- The factor of right-hand sides: the ratio of the scales times the conjugate of the derivative
of the turn. -/
def turnFactor (k : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((rectangleScale k p / rectangleScale (dualHeight k) (turnPoint k p) : ℝ) : ℂ) *
    conj (turnDeriv k (equivRealProdCLM.symm p))

/-- A right-hand side read at the turned points, in the complex structures `A`. -/
def turnTarget (A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (k : ℝ) (f : ℝ × ℝ → Fin d → ℂ) :
    ℝ × ℝ → Fin d → ℂ :=
  (Published5.rectangleStrip k).indicator fun p =>
    scaleBy (turnFactor k p) (A (turnPoint k p)) (f (turnPoint k p))

end Links5

end

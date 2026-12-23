/-
The ways out from the crossings of thin circles of a book with its lower circles.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinChoice
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinExits

/-!
# Exits from thin circles

On every tunnel of a book the lower circle and a thin circle cross.  From the crossing two rays lead
between them to higher places on the tunnel, and from there ways lead to a given point.

## Main definitions

* `RefinedNotions.OpenBookClass.ThinChoice.ray`: the rays.
* `RefinedNotions.OpenBookClass.ThinChoice.exit`: the rays with the ways.
* `RefinedNotions.OpenBookClass.ThinChoice.fixedSet`: a closed set that contains the exits over the
  page.
-/

open Set Filter Function Topology Manifold3 FloerAnalysis HeegaardFloer Metric
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}
  {w : B.Surface}

namespace ThinChoice

/-- The rays from the crossing on the tunnel `j`, which is at the time `1 / 8`, to both sides. -/
def ray (Θ : ThinChoice F w) (j : Fin B.number) (t : ℝ) : B.Surface :=
  Θ.N j (exitAngle (Θ.f j) (Θ.κ j) Θ.R (fun s => Θ.A (j, s)) t, 2 * Θ.R * t)

/-- The exit from the crossing to the side `s`. -/
def exit (Θ : ThinChoice F w) (j : Fin B.number) (s : SignType) : Set B.Surface :=
  Θ.ray j '' {t | |2 * Θ.R * t| ≤ Θ.q ∧ SignType.sign (t - 1 / 8) = s} ∪ Θ.way (j, decide (0 < s))

/-- The surface off the side of the page, the last lower circle, the crossings of lower circles with
upper ones, the rays and the ways over the page. -/
def fixedSet (Θ : ThinChoice F w) : Set B.Surface :=
  {p | 0 ≤ (ρ (B.inclusion p)).re} ∪ range (F.lower (Fin.last B.number)) ∪
    (⋃ j, ⋃ k, range (F.lower j) ∩ range (F.core k)) ∪
      (⋃ j, Θ.ray j '' {t | |2 * Θ.R * t| ≤ Θ.q}) ∪
        {p | (ρ (B.inclusion p)).im ≤ 0} ∩ ⋃ k, Θ.way k

end ThinChoice

end RefinedNotions.OpenBookClass

end

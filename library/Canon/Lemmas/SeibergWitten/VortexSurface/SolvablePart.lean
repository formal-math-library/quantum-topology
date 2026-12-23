/-
Parts of a holomorphic curve on which the linearised equation can be solved.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Solvable

/-!
# The linearised equation on open parts of a curve

To solve the linearised equation of a holomorphic curve we cover it by open parts. We give names to
the parts on which this is possible, and to the fields that are nearly values of the equation.

## Main definitions

* `SeibergWitten.VortexSurface.IsNearlyValue`: values of the linearised equation, up to an error.
* `SeibergWitten.VortexSurface.IsSolvablePart`: open parts of the curve on which the linearised
  equation can be solved.
-/

open Filter FurtherProofs.MonopoleKnot SeibergWitten.LargeField Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ P B : ℝ → Y → ℍ[ℝ]) (d : ℝ)
  (foot : ℝ × Y → ℝ × Y)

/-- Along the curve the field `s` is a value of the linearised equation, up to an error of norm `δ`,
on a normal field of norm `K` with support in `Ω`. -/
def IsNearlyValue (Ω : Set (ℝ × Y)) (K δ : ℝ) (s : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField Set.univ η ∧ IsTestField Ω (spread σ d foot η) ∧
    (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧ IsTestField Set.univ w ∧
    (∀ t y, σ t y = 0 →
      w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) ∧
    curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) ≤ K ^ 2 ∧
    curveIntegral e σ foot (fun t y => ‖w t y - s t y‖ ^ 2) ≤ δ ^ 2

/-- On the open part `E` of the curve the linearised equation can be solved by normal fields with
support in `Z'`, with the bound `K` and an error with the factor `δ`. -/
structure IsSolvablePart (E Z' : Set (ℝ × Y)) (K δ : ℝ) : Prop where
  eventually_mem (p : ℝ × Y) (hp : p ∈ E) : ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 → x ∈ E
  isSolvable (Z : Set (ℝ × Y)) (hZ : IsClosed Z) (hZ' : Z ⊆ Z')
    (hZE : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ E) :
    IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ

end SeibergWitten.VortexSurface

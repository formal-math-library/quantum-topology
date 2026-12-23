/-
Parts of a holomorphic curve on which the adjoint of the linearised equation can be solved.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualSolvable
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlyDualSolvable

/-!
# The adjoint equation on open parts of a curve

To solve the adjoint of the linearised equation of a holomorphic curve we cover the curve by open
parts. We give names to the parts on which this is possible, and to the normal fields that are
nearly values of the adjoint.

## Main definitions

* `SeibergWitten.VortexSurface.IsNearlyDualValue`: values of the adjoint, up to an error and a
  combination of given fields.
* `SeibergWitten.VortexSurface.IsDualSolvablePart`: open parts of the curve on which the adjoint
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
  (foot : ℝ × Y → ℝ × Y) {m : ℕ} (q : Fin m → ℝ → Y → ℍ[ℝ])

/-- Along the curve the normal field `g` is a value of the adjoint of the linearised equation, up to
a combination of the normal fields `q i` and an error of norm `δ`, on a conormal spinor with support
in `Ω`. The spinor and the coefficients are bounded by `K`. The adjoint is taken on normal fields
with support in `Ω`. -/
def IsNearlyDualValue (Ω : Set (ℝ × Y)) (K δ : ℝ) (g : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ (w : ℝ → Y → ℍ[ℝ]) (a : Fin m → ℝ), IsTestField Set.univ w ∧
    IsTestField Ω (spread σ d foot w) ∧ IsConormal he u v σ w ∧
    ∑ i, a i ^ 2 + curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤ K ^ 2 ∧
    IsDualValue he u v σ P B d foot Ω w (fun t y => g t y - ∑ i, a i • q i t y) δ

/-- On the open part `E` of the curve the adjoint of the linearised equation can be solved by
conormal spinors with support in `Z'`, up to a combination of the normal fields `q i`, with the
bound `K` and an error with the factor `δ`. -/
structure IsDualSolvablePart (E Z' : Set (ℝ × Y)) (K δ : ℝ) : Prop where
  eventually_mem (p : ℝ × Y) (hp : p ∈ E) : ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 → x ∈ E
  isDualSolvable (Z : Set (ℝ × Y)) (hZ : IsClosed Z) (hZ' : Z ⊆ Z')
    (hZE : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ E) :
    IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') K δ

end SeibergWitten.VortexSurface

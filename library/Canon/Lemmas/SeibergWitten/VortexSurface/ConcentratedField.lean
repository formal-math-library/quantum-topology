/-
Single fields that are concentrated on a curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveBound

/-!
# Fields that are concentrated on a curve

For estimates that are uniform in a large family of fields near a holomorphic curve, we collect the
bounds for one of them: in the mean square, and for its products with functions that vanish on the
curve.

## Main definition

* `SeibergWitten.VortexSurface.IsConcentratedField`
-/

open MonopoleFloer FurtherProofs.MonopoleKnot Set SeibergWitten.LargeField
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The norm of the field `G` in the mean square is at most `n`. For a function `χ` that vanishes on
the part `Z` of the zeros of `σ`, the norm of `χ • G` is at most `D χ * n / ρ`. -/
structure IsConcentratedField (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (σ : ℝ → Y → ℍ[ℝ])
    (Z : Set (ℝ × Y)) (D : (ℝ → Y → ℝ) → ℝ) (ρ n : ℝ) (G : ℝ → Y → SpinorPair) : Prop where
  isTestField : IsTestField univ G
  pathMean_le : pathMean e G ≤ n
  mul_pathMean_smul_le (χ : ℝ → Y → ℝ) (hχ : HasBoundedDerivs e χ)
    (h0 : ∀ t y, (t, y) ∈ Z → σ t y = 0 → χ t y = 0) :
    ρ * pathMean e (fun t y => χ t y • G t y) ≤ D χ * n

/-- The zero field is concentrated everywhere. -/
theorem IsConcentratedField.zero {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {σ : ℝ → Y → ℍ[ℝ]}
    {Z : Set (ℝ × Y)} {D : (ℝ → Y → ℝ) → ℝ} {ρ : ℝ} : IsConcentratedField e σ Z D ρ 0 0 :=
  ⟨⟨contMDiff_const, .zero, subset_univ _⟩, by simp [pathMean], fun χ _ _ => by simp [pathMean]⟩

end SeibergWitten.VortexSurface

/-
Coordinates on a curve with a larger bound.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveChart

/-!
# Bounds of coordinates on a curve

## Main result

* `SeibergWitten.VortexSurface.IsCurveChart.of_le`: a larger bound of the norms.
-/

open Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y]
  [BorelSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ}
  {foot : ℝ × Y → ℝ × Y} {K K' : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ}

/-- **A larger bound** of the norms in coordinates on a curve. -/
theorem IsCurveChart.of_le (h : IsCurveChart he u v σ P B d foot K U F k k' A A' C) (hK : 0 < K)
    (hK' : K ≤ K') : IsCurveChart he u v σ P B d foot K' U F k k' A A' C :=
  { h with
    curveIntegral_le := fun φ hφ Q hQ hQU hφQ g hg => by
      obtain ⟨h1, h2⟩ := h.curveIntegral_le φ hφ Q hQ hQU hφQ g hg
      have h3 : 0 ≤ ∫ z in U, ‖g z‖ ^ 2 := MeasureTheory.integral_nonneg fun z => sq_nonneg _
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hK' h3), h2.trans
        (mul_le_mul_of_nonneg_right hK' (nonneg_of_mul_nonneg_right (h3.trans h2) hK))⟩ }

end SeibergWitten.VortexSurface

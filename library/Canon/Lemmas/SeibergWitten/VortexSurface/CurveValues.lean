/-
Fields that depend on the values along a holomorphic curve only.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# Values along a curve

Fields that are constant on the normal discs of a holomorphic curve depend on their values at the
curve only.

## Main result

* `SeibergWitten.VortexSurface.IsRetraction.spread_congr`
-/

open Manifold
open scoped Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **Fields that are constant on normal discs** depend on the values at the curve. -/
theorem IsRetraction.spread_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {σ : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    {W : Type*} [AddCommGroup W] [Module ℝ W] (hd : IsRetraction e σ d foot R)
    {η η' : ℝ → Y → W} (h : ∀ t y, σ t y = 0 → η t y = η' t y) :
    spread σ d foot η = spread σ d foot η' := by
  funext t y
  rcases lt_or_ge ‖σ t y‖ d with h1 | h1
  · rw [spread, spread, h _ _ (hd.eq_zero (t, y) h1)]
  · have h2 : 2 - 3 * ‖σ t y‖ / d ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hd.pos]
      linarith [hd.pos]
    rw [spread, spread, tubeCutoff, Real.smoothTransition.zero_of_nonpos h2, zero_smul, zero_smul]

end SeibergWitten.VortexSurface

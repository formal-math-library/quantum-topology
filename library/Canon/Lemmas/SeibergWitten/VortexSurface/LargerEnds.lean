/-
The ends of a curve with a wide strip, with larger bounds.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveEnds
import Canon.Lemmas.SeibergWitten.VortexSurface.LargerBounds

/-!
# The ends of a curve, with larger bounds

The limit of a holomorphic curve at an end of the time is the same if the bounds of its wide strip
become larger.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.IsEnd.mono`
-/

open Manifold Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **The limit at an end**, with larger bounds of the wide strip. -/
theorem WideCurve.IsEnd.mono {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {B : StripBounds} {ς : ℝ}
    {X X' : WideCurve Y g} (h : X.IsEnd he u Z ς X') (hK : Z.K ≤ B.K) (hκ : Z.κ ≤ B.κ)
    (hA : Z.A ≤ B.A) (hℓ : B.ℓ = Z.ℓ) : X.IsEnd he u { Z with toStripBounds := B } ς X' :=
  { h with isWide := hℓ ▸ h.isWide.mono Z.r_pos Z.K_pos hK Z.κ_pos.le hκ hA }

end SeibergWitten.VortexSurface

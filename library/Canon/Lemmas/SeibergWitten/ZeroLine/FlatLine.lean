/-
Perturbations with a line of zeros across it, in flat coordinates on a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FlatRegion
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticField

/-!
# Flat fields near a line of zeros

On a region of a three-manifold with flat coordinates the perturbation may have the components of
`ZeroLine.StaticField`: one along a line, and one across it that vanishes on the line. The fields of
handles are of this kind near their zeros.

## Main definition

* `SeibergWitten.ZeroLine.IsFlatLine`: these perturbations.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.ZeroLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- In the flat coordinates `f` on `D` the field `F` has the component `c` along the line and the
component given by `acrossField c μ` across it. -/
structure IsFlatLine (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v m n : Fin 3 → ℝ) (w : ℍ[ℝ]) (D : Set (ℝ × ℂ))
    (f : ℝ × ℂ → Y) (μ : ℂ) (c : ℝ → ℝ) (F : Y → Fin 3 → ℝ) : Prop where
  isFlatRegion : IsFlatRegion e v m D f
  injOn : Set.InjOn f D
  isFlatFrame : IsFlatFrame v n 1 (imQ m) w
  direction_eq (p : ℝ × ℂ) (hp : p ∈ D) : direction he u (f p) = n
  rate_ne_zero : μ ≠ 0
  contDiff : ContDiff ℝ ∞ c
  field_apply (p : ℝ × ℂ) (hp : p ∈ D) : F (f p) = c p.1 • v +
    (2 * I * acrossField c μ p).re • m + (2 * I * acrossField c μ p).im • (v ⨯₃ m)

end SeibergWitten.ZeroLine

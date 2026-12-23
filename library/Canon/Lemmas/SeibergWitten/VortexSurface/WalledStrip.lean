/-
Strips of surfaces with walls behind both edges.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart

/-!
# Walled strips

A strip of a holomorphic surface may go on behind its edges, where the linearised equation has
walls.

## Main definitions

* `SeibergWitten.VortexSurface.IsWalledStrip`: a strip with walls behind both edges.
-/

open Complex Manifold Set SeibergWitten.DiscSurface
open scoped ComplexConjugate ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A strip of a surface. It goes on behind the edges `re z = 0` and `re z = 1`. There the
linearised equation has walls, with barriers of the height `α`. -/
structure IsWalledStrip (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (v : ℝ → Y → Fin 3 → ℝ) (K κ α r : ℝ) (p : ℂ) (F : ℂ → ℝ × Y) (E : ℂ → ℂ →L[ℝ] ℍ[ℝ])
    (B : Set ℝ) (m c : ℂ → ℝ) (A A' C : ℂ → ℂ →L[ℝ] ℂ) (y₀ y₁ y₂ y₃ : ℝ) : Prop where
  isSurfaceChart : IsSurfaceChart he v K {z | z.re ∈ Ioo (y₁ - 2 * r) (1 - y₂ + 2 * r)} F E A A' C
  isWallOperator : IsWallOperator K κ 1 r (-1) 1 p univ B m c A A' C
  left : IsBarrier α r univ B m y₀ y₁
  right : IsBarrier α r univ {x | 1 - x ∈ B} (fun z => m (1 - conj z)) y₃ y₂

end SeibergWitten.VortexSurface

/-
Coordinates along surfaces that are holomorphic for a field that moves.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartDerivatives
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic

/-!
# Coordinates along surfaces for a moving field

A unit field that moves makes the product of the line with a three-manifold an almost complex
manifold. Near each of its points an embedded holomorphic curve is `ℂ × {0}` in coordinates in which
the almost complex structure is standard along it.

## Main definitions

* `SeibergWitten.MovingPath.IsAxisChart`: these coordinates.
* `SeibergWitten.MovingPath.TendstoAxisChart`: their convergence.
-/

open Complex EmbeddedContact Filter Manifold Metric SeibergWitten.VortexPosition Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)

/-- In the coordinates `Ψ` for the direction `v` of a field the surface `Z` is `ℂ × {0}`. There the
almost complex structure `J` is standard. -/
structure IsAxisChart (v : ℝ → Y → Fin 3 → ℝ) (K : ℝ) (Z : Set (ℝ × Y)) (Ψ : ℂ × ℂ → ℝ × Y)
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) : Prop extends IsFieldChart he v K (ball 0 2) Ψ J where
  apply_eq (ζ : ℂ) (hζ : ‖ζ‖ < 2) (x : ℂ × ℂ) : J (ζ, 0) x = I • x
  norm_iteratedFDeriv_structure_le (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : ‖iteratedFDeriv ℝ 2 J p‖ ≤ K
  mem_iff (p : ℂ × ℂ) (hp : p ∈ ball 0 2) : Ψ p ∈ Z ↔ p.2 = 0

/-- The coordinates `Ψ n` along the surfaces `Z n` for the fields `v n` tend to the coordinates `Ψ'`
along `Z'` for `v'`. -/
def TendstoAxisChart (v : ℕ → ℝ → Y → Fin 3 → ℝ) (v' : ℝ → Y → Fin 3 → ℝ) (Z : ℕ → Set (ℝ × Y))
    (Z' : Set (ℝ × Y)) (Ψ : ℕ → ℂ × ℂ → ℝ × Y) (Ψ' : ℂ × ℂ → ℝ × Y) : Prop :=
  ∃ (K : ℝ) (J : ℕ → ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ),
    IsAxisChart he v' K Z' Ψ' J' ∧ (∀ᶠ n in atTop, IsAxisChart he (v n) K (Z n) (Ψ n) (J n)) ∧
      ∀ p ∈ ball (0 : ℂ × ℂ) 2, Tendsto (fun n => Ψ n p) atTop (𝓝 (Ψ' p))

variable {he}

/-- The almost complex structure in these coordinates. -/
theorem IsAxisChart.isAlongAxis {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {Z : Set (ℝ × Y)}
    {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsAxisChart he v K Z Ψ J) :
    IsAlongAxis J K :=
  ⟨h.contDiffOn, h.isNearlyStandard, h.apply_eq, h.norm_iteratedFDeriv_structure_le⟩

end SeibergWitten.MovingPath

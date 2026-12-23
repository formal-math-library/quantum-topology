/-
Sections of the spinor bundle whose zeros are closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Sections with zeros along closed orbits

Let `v` be a unit field on a three-manifold and `n` the direction of the field of a spin-c structure.
The spinors `σ` with `v σ = σ n` are a complex line bundle, and a set of closed orbits of `v` with
multiplicities belongs to the spin-c structure if it is the set of zeros of a section.

## Main definitions

* `SeibergWitten.VortexSurface.IsOrbitSection`: these sections.
-/

open Complex Manifold
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A smooth section of the line bundle `v σ = σ n` that vanishes at the cores of the tubes `T i` with
the multiplicities `m i`, and nowhere else. Near the core it is `z ^ m i` up to a phase that turns `k`
times along it. -/
structure IsOrbitSection (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) {ι : Type*} (T : ι → LinearTube e)
    (m : ι → ℕ) (σ : Y → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ
  imQ_mul (y : Y) : imQ (v y) * σ y = σ y * imQ (direction he u y)
  exists_eq (y : Y) (hy : σ y = 0) : ∃ i t, m i ≠ 0 ∧ y = T i (t, 0)
  eventually_eq (i : ι) : ∃ (d : ℝ) (k : ℤ), 0 < d ∧ ∀ p : ℝ × ℂ, ‖p.2‖ < d →
    σ (T i p) = orbitSpinor (exp (2 * Real.pi * I * k * p.1 / (T i).period) * p.2 ^ m i)

end SeibergWitten.VortexSurface

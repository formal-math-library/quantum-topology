/-
Sections over the product of the line with a three-manifold whose zeros are transverse.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Basic

/-!
# Sections with transverse zeros

A section with multiple zeros along closed orbits, or with zeros that come together at the ends of
the product, can be changed there so that all zeros are transverse, uniformly.

## Main definitions

* `SeibergWitten.VortexSurface.IsTransverseSection`: sections with transverse zeros.
* `SeibergWitten.VortexSurface.simpleRegion`: the part of the product where no change is needed.
-/

open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A section of the line bundle `v σ = σ n` with bounded derivatives of all orders and uniformly
transverse zeros. The field `v` may change in time. -/
structure IsTransverseSection (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : ℝ → Y → Fin 3 → ℝ) (σ : ℝ → Y → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2
  exists_norm_le (l : List (Fin 4)) : ∃ C, ∀ t y, ‖pathDerivs e σ l t y‖ ≤ C
  imQ_mul (t : ℝ) (y : Y) : imQ (v t y) * σ t y = σ t y * imQ (direction he u y)
  exists_le : ∃ c > 0, ∀ t y, ‖σ t y‖ < c → ∀ w : ℍ[ℝ],
    imQ (v t y) * w = w * imQ (direction he u y) → c * ‖w‖ ≤ ‖normalVector e σ t y w‖

/-- The part of the product where the zeros are simple, for a section with the multiplicities `k`
along the cores of the tubes `T` and `m`, `m'` at the ends. It is the complement of tubes of radius
`r` about multiple zeros, and of the part `a` of the tubes before the time `-S` and after `S`. -/
def simpleRegion {ι : Type*} (T : ι → LinearTube e) (k m m' : ι → ℕ) (S r a : ℝ) : Set (ℝ × Y) :=
  {p | ∀ i, (1 < k i → p.2 ∉ (T i).image r) ∧
    (1 < m i → p.1 < -S → p.2 ∉ (T i).image (a * (T i).radius)) ∧
    (1 < m' i → S < p.1 → p.2 ∉ (T i).image (a * (T i).radius))}

end SeibergWitten.VortexSurface

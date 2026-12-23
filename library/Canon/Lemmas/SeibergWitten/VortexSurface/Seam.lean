/-
Normal sections of holomorphic curves that are holomorphic on a part of the product.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Field

/-!
# Seams

Let `σ` be a section of the line bundle `v σ = σ n` whose zeros are a holomorphic curve. A normal
section of the curve is a multiple of `σ`, up to terms that vanish to second order. Where the
product is flat it can be a multiple by a smooth function, and a holomorphic section. There the
explicit field of `VortexSurface.Field` fits to the fields in tubes.

## Main definitions

* `SeibergWitten.VortexSurface.IsPositiveMultiple`: sections that are positive multiples of `σ` up
  to terms of second order.
* `SeibergWitten.VortexSurface.IsSeam`: the parts of the product where normal sections are
  holomorphic multiples of `σ`.
* `SeibergWitten.VortexSurface.seamRegion`: the parts of tubes where ends with many sheets begin.
-/

open Manifold SeibergWitten.LargeField SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*}

/-- On the set `Ω` the section `σ'` is a positive multiple of `σ` up to terms of second order, and
exactly where `c ≤ |σ|`. -/
def IsPositiveMultiple (Ω : Set (ℝ × Y)) (c : ℝ) (σ σ' : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ C d : ℝ, 0 < d ∧ ∀ p ∈ Ω, ∃ f : ℝ, d ≤ f ∧ f ≤ C ∧
    ‖σ' p.1 p.2 - f • σ p.1 p.2‖ ≤ f / 2 * ‖σ p.1 p.2‖ ∧
    ‖σ' p.1 p.2 - f • σ p.1 p.2‖ ≤ C * ‖σ p.1 p.2‖ ^ 2 ∧
    (c ≤ ‖σ p.1 p.2‖ → σ' p.1 p.2 = f • σ p.1 p.2)

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- On the part `L` of `Ω` the section `σ'` is the multiple of `σ` by the smooth function `q`, and
it is holomorphic for the connection with the one-form `P`. The function is positive where
`c ≤ |σ|`. -/
structure IsSeam (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Ω L : Set (ℝ × Y)) (c : ℝ) (σ σ' P B : ℝ → Y → ℍ[ℝ])
    (q : ℝ → Y → ℂ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × Y => q p.1 p.2
  exists_norm_le (l : List (Fin 4)) : ∃ C, ∀ t y, ‖pathDerivs e q l t y‖ ≤ C
  exists_le_re : ∃ d > 0, ∀ t y, d ≤ (q t y).re
  eq_smul (t : ℝ) (y : Y) (hy : (t, y) ∈ Ω) : (t, y) ∈ L ∨ c ≤ ‖σ t y‖ →
    σ' t y = spinorSMul (direction he u y) (q t y) (σ t y)
  im_eq_zero (t : ℝ) (y : Y) (hy : (t, y) ∈ Ω) : c ≤ ‖σ t y‖ → (q t y).im = 0
  pathDirac_eq_zero (t : ℝ) (y : Y) (hy : (t, y) ∈ Ω) : (t, y) ∈ L → pathDirac he u P σ' t y = 0
  eq_zero (t : ℝ) (y : Y) (hy : (t, y) ∈ Ω) : (t, y) ∈ L → B t y = 0

/-- The parts of the tubes `T` where the ends with many sheets begin: the times from `S` to `S + l`
and from `-S - l` to `-S`, off the multiple cores. -/
def seamRegion {ι : Type*} (T : ι → LinearTube e) (k m m' : ι → ℕ) (S l r : ℝ) : Set (ℝ × Y) :=
  {x | ∃ (i : ι) (p : ℝ × ℂ), x.2 = T i p ∧ ‖p.2‖ ≤ (T i).radius / 8 ∧ (1 < k i → r ≤ ‖p.2‖) ∧
    (1 < m i ∧ x.1 ∈ Icc (-S - l) (-S) ∨ 1 < m' i ∧ x.1 ∈ Icc S (S + l))}

end SeibergWitten.VortexSurface

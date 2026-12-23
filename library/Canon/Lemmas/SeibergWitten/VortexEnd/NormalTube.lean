/-
Normal discs of a current where it is simple.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode
import Canon.Lemmas.SeibergWitten.VortexSurface.TransverseSection

/-!
# Normal discs where a current is simple

We collect what is known about the normal section of a current and its normal discs, on the part of
the product where the zeros are simple.

## Main definition

* `SeibergWitten.VortexEnd.IsNormalTube`: the normal section and the discs.
-/

open Complex Manifold SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The section `σ` is a normal coordinate of a current with the multiplicities `k` along the cores
of the tubes `T` and the sheets `a`, `a'` at the ends, where the current is simple up to the times
`S + 2 l`. It is large near the boundary of this region, and its normal discs of radius `d` are so
small that they meet only neighbouring parts of it. -/
structure IsNormalTube (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) {ι : Type*} (T : ι → LinearTube e)
    (k m m' : ι → ℕ) (ν : ι → ℝ) (a : (i : ι) → Fin (m i) → ℂ → ℂ)
    (a' : (i : ι) → Fin (m' i) → ℂ → ℂ) (S l r d : ℝ) (σ P B : ℝ → Y → ℍ[ℝ])
    (foot : ℝ × Y → ℝ × Y) (R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  pos : 0 < r
  lt_radius (i : ι) : 4 * r < (T i).radius
  isNormalSection :
    IsNormalSection he u (fun _ => v) (simpleRegion T k m m' (S + 2 * l) r (1 / 2)) σ P B
  isRetraction : IsRetraction e σ d foot R
  exists_norm_le : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h, ‖h‖ ≤ C * (‖R t y h‖ +
    ‖alphaPart (v y) (direction he u y) (pathDeriv e σ t y h)‖)
  eq_zero_iff_left (i : ι) (s : ℝ) (p : ℝ × ℂ) (hi : 1 < m i) (hs : s < -S)
    (hp : 2 * ‖p.2‖ < (T i).radius)
    (h : (s, T i p) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2)) :
    σ s (T i p) = 0 ↔ ∃ j, exp (-(ν i * p.1 * I)) * p.2 = a i j (-⟨s, p.1⟩)
  eq_zero_iff_right (i : ι) (s : ℝ) (p : ℝ × ℂ) (hi : 1 < m' i) (hs : S < s)
    (hp : 2 * ‖p.2‖ < (T i).radius)
    (h : (s, T i p) ∈ simpleRegion T k m m' (S + 2 * l) r (1 / 2)) :
    σ s (T i p) = 0 ↔ ∃ j, exp (-(ν i * p.1 * I)) * p.2 = a' i j ⟨s, p.1⟩
  exists_large : ∃ c > 0, ∀ (i : ι) (s : ℝ) (p : ℝ × ℂ),
    (1 < k i ∧ |s| ≤ S + 2 * l ∧ r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 2 * r) ∨
      ((1 < m i ∧ s ≤ -S ∨ 1 < m' i ∧ S ≤ s) ∧ (T i).radius ≤ 2 * ‖p.2‖ ∧
        4 * ‖p.2‖ ≤ 3 * (T i).radius) → c ≤ ‖σ s (T i p)‖
  exists_eq_zero (i : ι) (hi : 1 < k i) : (∃ j, ∀ b : ℂ, S < b.re → a i j b = 0) ∧
    ∃ j, ∀ b : ℂ, S < b.re → a' i j b = 0
  mem_simpleRegion (p : ℝ × Y) (s : ℝ) (hp : ‖σ p.1 p.2‖ < d) (hs : s ∈ Set.Icc 0 (2 * l - 1)) :
    (p ∈ simpleRegion T k m m' (S + s) r (1 / 2) →
      foot p ∈ simpleRegion T k m m' (S + s + 1) r (1 / 2)) ∧
    (foot p ∈ simpleRegion T k m m' (S + s) r (1 / 2) →
      p ∈ simpleRegion T k m m' (S + s + 1) r (1 / 2))

end SeibergWitten.VortexEnd

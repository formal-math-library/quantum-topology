/-
Strips with walls that do not move.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallSlice
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.WalledStrip

/-!
# Strips with walls that do not move

If the points, the frame and the equation of a strip do not move, then its walls at one time are
walls at all times.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.isWalledStrip_of_still`
-/

open Complex Manifold Set SeibergWitten.DiscSurface
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- A strip where nothing moves, from the coefficients at one time. -/
theorem IsSurfaceChart.isWalledStrip_of_still
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
    {K κ α r s c₁ : ℝ} {p : ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {B : Set ℝ} {m c : ℂ → ℝ}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} {y₀ y₁ y₂ y₃ : ℝ}
    (h : IsSurfaceChart he v K {z | z.re ∈ Ioo (y₁ - 2 * r) (1 - y₂ + 2 * r)} F E A A' C)
    {J : Set ℝ} (hJ : IsOpen J) (hs : s ∈ J) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hr : 0 < r)
    (hop : IsWallOperator K κ 1 r (-1) 1 p {z | z.im ∈ J} B m c A A' C)
    (hl : IsBarrier α r univ B m y₀ y₁)
    (hr' : IsBarrier α r univ {x | 1 - x ∈ B} (fun z => m (1 - conj z)) y₃ y₂)
    (hF : ∀ z : ℂ, z.re ∈ Ioo (y₁ - 2 * r) (1 - y₂ + 2 * r) → (F z).1 = c₁ * z.im ∧
      ∀ z' : ℂ, z'.re = z.re → (F z').2 = (F z).2 ∧ E z' = E z ∧ A z' = A z ∧ A' z' = A' z ∧
        C z' = C z) :
    let t (z : ℂ) : ℂ := z.re + s * I
    IsWalledStrip he v K κ α r p (fun z => (c₁ * z.im, (F (t z)).2)) (fun z => E (t z)) B
      (fun z => m (t z)) (fun z => c (t z)) (fun z => A (t z)) (fun z => A' (t z))
      (fun z => C (t z)) y₀ y₁ y₂ y₃ := by
  intro t
  have h1 (x : ℝ) (z : ℂ) : t (x + z.im * I) = x + (s * I : ℂ).im * I := by simp [t]
  have h2 (x : ℝ) (z : ℂ) : t (1 - conj (x + z.im * I)) = 1 - conj (x + (s * I : ℂ).im * I) := by
    simp [t]
    ring
  refine ⟨h.congr fun z hz => ?_,
    hop.slice (hJ.preimage continuous_im) (fun x => by simpa) hK hκ hr,
    ⟨hl.le, hl.nonpos, hl.disjoint, fun z _ => ?_, fun z _ => ?_⟩,
    ⟨hr'.le, hr'.nonpos, hr'.disjoint, fun z _ => ?_, fun z _ => ?_⟩⟩
  · obtain ⟨h3, h4⟩ := hF z hz
    obtain ⟨h5, h6⟩ := h4 (t z) (by simp [t])
    exact ⟨Prod.ext h3.symm h5, h6⟩
  · simpa only [h1] using hl.le_integral (s * I) (mem_univ _)
  · simpa only [h1] using hl.log_le_integral (s * I) (mem_univ _)
  · simpa only [h2] using hr'.le_integral (s * I) (mem_univ _)
  · simpa only [h2] using hr'.log_le_integral (s * I) (mem_univ _)

end SeibergWitten.VortexSurface

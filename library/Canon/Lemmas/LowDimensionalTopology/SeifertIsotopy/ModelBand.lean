/-
The band over a strip of a frame whose chart is that of the blocks moved by a map.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripBand
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StripWord

/-!
# The band of a frame from the blocks

If the chart of a frame is the chart of the middle level of the blocks followed by a continuous
map, then so is its band map: the sheet over the strip, followed by the map, also on the slits.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.bandMap_eq_of_chart`
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

open Blowup

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α' β' a b : Fin 3 → ℤ}
  {B : SeifertBlocks o α' β' a b} {ε : ℝ} {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (Φ : LevelFrame L A A' D D' α β)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The band of a strip is in the closure of its points off the slits. -/
theorem band_subset_closure_diff_slits (j : ℤ) : band j ⊆ closure (band j \ slits) := by
  have hlt : (j : ℝ) / 2 < (j + 1) / 2 := by linarith
  refine fun q hq => closure_mono (s := Ioo ((j : ℝ) / 2) ((j + 1) / 2) ×ˢ univ) ?_ ?_
  · rintro ⟨x, y⟩ ⟨hx, -⟩
    refine ⟨mem_band.2 (Ioo_subset_Icc_self hx), fun hs => ?_⟩
    obtain ⟨m, hm⟩ := (width_eq_zero_iff x).1 (abs_eq_zero.2 hs.1)
    rw [hm] at hx
    have h1 : j < m := by exact_mod_cast (by linarith [hx.1] : (j : ℝ) < m)
    have h2 : m < j + 1 := by exact_mod_cast (by linarith [hx.2] : (m : ℝ) < j + 1)
    omega
  · rw [closure_prod_eq, closure_Ioo hlt.ne, closure_univ]
    exact ⟨mem_band.1 hq, mem_univ _⟩

/-- **The band map of a frame from the blocks.** -/
theorem bandMap_eq_of_chart (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hg : IsSaddleProfile (SeifertBlocks.Sweep.profile ε)) {k : M → M} (hk : Continuous k)
    (hchart : ∀ z ∉ spots, Φ.chart z = k (B.levelChart hg z)) (j : ℤ) {q : ℝ × ℝ}
    (hq : q ∈ band j) : Φ.bandMap j q = k (B.stripMap hε hε' hg j q) := by
  refine Set.EqOn.of_subset_closure (f := Φ.bandMap j)
    (g := fun q => k (B.stripMap hε hε' hg j q)) (s := band j \ slits) (t := band j) ?_
    (Φ.continuousOn_bandMap j) ?_ sdiff_subset (band_subset_closure_diff_slits j) hq
  · rintro ⟨x, ψ⟩ ⟨hb, hs⟩
    have hz : (⟨x, collapse x ψ⟩ : ℂ) ∉ spots := mt (collapse_mem_spots_iff x ψ).1 hs
    rw [Φ.bandMap_of_notMem hs, hchart _ hz]
    show k _ = k _
    rw [← B.stripMap_liftPoint hε hε' hg hz (k := j) (mem_band.1 hb), liftPoint_collapse hs]
  · exact (hk.comp (continuous_subtype_val.comp
      (B.stripMap hε hε' hg j).continuous)).continuousOn

end Manifold3.SeifertIsotopy.LevelFrame

end

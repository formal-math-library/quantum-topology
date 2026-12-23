/-
A band of regular heights collapses onto its lowest level.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.BandPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.StripTransport

/-!
# Collars of regular levels in the strip

When all levels of `[c₁, c₂]` are regular, also along the edges, the band between them collapses
onto its lowest level along the edges and equivariantly in the periods. So its loops are
homotopic to loops of that level, and these are trivial when they meet an arc.

## Main results

* `Manifold3.SeifertIsotopy.exists_isLevelFlow_of_levels`
* `Manifold3.SeifertIsotopy.homotopic_refl_of_arc`
-/

open Set Function Filter Topology
open scoped ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {g : ℝ × ℝ → ℝ} {c₁ c₂ t : ℝ}

/-- A regular level as a zero level. -/
theorem Thin.IsRegularLevel.sub_const (h : IsRegularLevel g t) :
    IsRegularLevel (fun z => g z - t) 0 where
  smooth := h.smooth.sub contDiff_const
  period z := by rw [h.period]
  regular z hz h0 := by
    rw [fderiv_sub_const]
    exact h.regular z hz (sub_eq_zero.1 h0)
  edge z hz h0 := by
    rw [fderiv_sub_const]
    exact h.edge z hz (sub_eq_zero.1 h0)

/-- A height of the segment from `c₁` to `c₂`. -/
theorem segment_height_mem (hc : c₁ ≤ c₂) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    c₁ + s * (c₂ - c₁) ∈ Icc c₁ c₂ :=
  ⟨le_add_of_nonneg_right (mul_nonneg hs.1 (sub_nonneg.2 hc)), by
    nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hc) hs.2]⟩

/-- **Regular levels flow into one another.** -/
theorem exists_isLevelFlow_of_levels (hc : c₁ ≤ c₂)
    (hreg : ∀ t ∈ Icc c₁ c₂, IsRegularLevel g t) :
    ∃ T, IsLevelFlow (fun q => g q.2 - (c₁ + q.1 * (c₂ - c₁))) T :=
  exists_isLevelFlow (((hreg c₁ (left_mem_Icc.2 hc)).smooth.comp contDiff_snd).sub
      (contDiff_const.add (contDiff_fst.mul contDiff_const)))
    (fun _ z => by simp only [(hreg c₁ (left_mem_Icc.2 hc)).period])
    fun _ hs => (hreg _ (segment_height_mem hc hs)).sub_const

/-- **A loop of a regular level which meets an arc is trivial** in any set holding the arc. -/
theorem homotopic_refl_of_arc (hg : IsRegularLevel g t) {w : ℝ → ℝ × ℝ} (hw : IsBandArc g t w)
    {X : Set (ℝ × ℝ)} (hX : w '' Icc (-1) 1 ⊆ X) {x : X} (p : Path x x)
    (hp : ∀ s, |(p s : ℝ × ℝ).1| ≤ 1 ∧ g (p s) = t) {s₀ : I}
    (hs₀ : (p s₀ : ℝ × ℝ) ∈ w '' Icc (-1) 1) : p.Homotopic (Path.refl x) := by
  have hsub := hw.subset_image hg
    (isPreconnected_range (continuous_subtype_val.comp p.continuous))
    (by rintro _ ⟨s, rfl⟩; exact hp s) ⟨_, mem_range_self s₀, hs₀⟩
  refine homotopic_of_isSimplyConnected (isSimplyConnected_arc hw) hX p _
    (fun s => hsub (mem_range_self s)) fun s => ?_
  have h := hsub (mem_range_self 0)
  rwa [comp_apply, p.source] at h

end Manifold3.SeifertIsotopy

end

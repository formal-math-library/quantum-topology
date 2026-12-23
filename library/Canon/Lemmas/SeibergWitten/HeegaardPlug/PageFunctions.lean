/-
Functions on the pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# Functions on the pages

A function on the pages of a plug with compact support is a smooth function on the three-manifold.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.tsupport_indicator_subset`: its support is in the pages.
* `SeibergWitten.HeegaardPlug.PlugField.contMDiff_indicator`: it is smooth.
-/

open Manifold Metric Set Topology
open scoped ContDiff

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) (p : PageFunction c)

omit [T2Space M] in
/-- The support of a function on the pages is in the domain of the pages. -/
private theorem tsupport_subset_source : tsupport p.1 ⊆ F.page.source := fun _ hx =>
  PlugField.mem_page_source_of_mem_Ioo
    (fun h => (p.2.2.2 hx).1 ⟨0, mem_closedBall_self zero_le_one, h.symm⟩) (p.2.2.2 hx).2

/-- The support of a function on the pages. -/
theorem PlugField.tsupport_indicator_subset :
    tsupport (F.page.target.indicator (p.1 ∘ F.page.symm)) ⊆ F.page '' tsupport p.1 := by
  refine closure_minimal (fun y hy => ?_) (p.2.2.1.isCompact.image_of_continuousOn
    (F.page.continuousOn.mono (tsupport_subset_source F p))).isClosed
  obtain ⟨h1, h2⟩ := indicator_apply_ne_zero.1 hy
  exact ⟨F.page.symm y, subset_tsupport _ h2, F.page.right_inv h1⟩

/-- A function on the pages is smooth on the three-manifold. -/
theorem PlugField.contMDiff_indicator :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (F.page.target.indicator (p.1 ∘ F.page.symm)) := by
  refine contMDiff_of_tsupport fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := F.tsupport_indicator_subset p hy
  have h1 := F.page.open_target.mem_nhds (F.page.map_source (tsupport_subset_source F p hx))
  refine (p.2.1.contMDiffAt.comp _
    (F.isSmoothChart_page.contMDiffOn_symm.contMDiffAt h1)).congr_of_eventuallyEq ?_
  filter_upwards [h1] with y hy using indicator_of_mem hy _

end SeibergWitten.HeegaardPlug

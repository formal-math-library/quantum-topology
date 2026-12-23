/-
Grid maps whose squares and corners are convex in charts.
-/
import Canon.Lemmas.Topology.Grid.Ends
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# A chart test for regular grid maps

If each point has a chart, with values in a space embedded with convex range in a normed space,
in which the squares and the corners are convex sets, and so is a square without a corner of it
over which the point lies, the grid map is regular.

## Main results

* `Topology.Grid.isRegular_of_forall_exists_chart`
-/

open Set Filter Topology

namespace Topology.Grid

variable {X : Type*} [TopologicalSpace X] {H : Type*} [TopologicalSpace H] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {j : H → E}

/-- In a chart with convex range a point has small neighbourhoods meeting every convex set in a
preconnected set. -/
private theorem exists_nhds_isPreconnected_inter (hj : IsInducing j) (hrange : Convex ℝ (range j))
    (e : OpenPartialHomeomorph X H) {x : X} (hx : x ∈ e.source) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ W ⊆ e.source ∧ ∀ C, Convex ℝ C →
      IsPreconnected (W ∩ (fun y => j (e y)) ⁻¹' C) ∧
      (j (e x) ∈ closure (C ∩ range j) → (W ∩ (fun y => j (e y)) ⁻¹' C).Nonempty) := by
  have hT : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hx))
      ((e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds (by rwa [e.left_inv hx]))
  rw [hj.nhds_eq_comap, Filter.mem_comap] at hT
  obtain ⟨O, hO, hOT⟩ := hT
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 hO
  have hball : j ⁻¹' Metric.ball (j (e x)) r ⊆ e.target ∩ e.symm ⁻¹' U :=
    (preimage_mono hrO).trans hOT
  refine ⟨e.symm '' (j ⁻¹' Metric.ball (j (e x)) r), ?_, ?_, ?_, fun C hC => ⟨?_, fun hcl => ?_⟩⟩
  · have hmap := e.symm.map_nhds_eq (e.map_source hx)
    rw [e.left_inv hx] at hmap
    rw [← hmap]
    exact image_mem_map (hj.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds _ hr))
  · rintro _ ⟨h, hh, rfl⟩
    exact (hball hh).2
  · rintro _ ⟨h, hh, rfl⟩
    exact e.map_target (hball hh).1
  · have heq : e.symm '' (j ⁻¹' Metric.ball (j (e x)) r) ∩ (fun y => j (e y)) ⁻¹' C =
        e.symm '' (j ⁻¹' (Metric.ball (j (e x)) r ∩ C)) := by
      ext y
      constructor
      · rintro ⟨⟨h, hh, rfl⟩, hy⟩
        refine ⟨h, ⟨hh, ?_⟩, rfl⟩
        rwa [mem_preimage, e.right_inv (hball hh).1] at hy
      · rintro ⟨h, ⟨hh, hhC⟩, rfl⟩
        refine ⟨⟨h, hh, rfl⟩, ?_⟩
        rwa [mem_preimage, e.right_inv (hball hh).1]
    rw [heq]
    refine IsPreconnected.image ?_ e.symm (e.continuousOn_symm.mono fun h hh => (hball hh.1).1)
    rw [← hj.isPreconnected_image, image_preimage_eq_inter_range]
    exact (((convex_ball _ r).inter hC).inter hrange).isPreconnected
  · obtain ⟨_, hb, hbC, h, rfl⟩ := mem_closure_iff_nhds.1 hcl _ (Metric.ball_mem_nhds _ hr)
    exact ⟨e.symm h, ⟨h, hb, rfl⟩, by rwa [mem_preimage, e.right_inv (hball hb).1]⟩

/-- A set that is convex in charts round its points is locally connected. -/
private theorem locallyConnectedSpace_of_chart (hj : IsInducing j) (hrange : Convex ℝ (range j))
    {S : Set X} (h : ∀ x ∈ S, ∃ (e : OpenPartialHomeomorph X H) (C : Set E), x ∈ e.source ∧
      Convex ℝ C ∧ ∀ y ∈ e.source, y ∈ S ↔ j (e y) ∈ C) :
    LocallyConnectedSpace S := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨x, hx⟩ U hU
  obtain ⟨U', hU', hUU'⟩ := (mem_nhds_subtype _ _ _).1 hU
  obtain ⟨e, C, hxe, hC, hS⟩ := h x hx
  obtain ⟨W, hW, hWU, hWe, hWC⟩ := exists_nhds_isPreconnected_inter hj hrange e hxe hU'
  refine ⟨Subtype.val ⁻¹' W, (mem_nhds_subtype _ _ _).2 ⟨W, hW, subset_rfl⟩, ?_,
    (preimage_mono hWU).trans hUU'⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
  convert (hWC C hC).1 using 1
  ext y
  exact ⟨fun hy => ⟨hy.2, (hS y (hWe hy.2)).1 hy.1⟩, fun hy => ⟨(hS y (hWe hy.1)).2 hy.2, hy.1⟩⟩

/-- **The chart test.** -/
theorem isRegular_of_forall_exists_chart {τ : C(X, ℝ × ℝ)} (hj : IsInducing j)
    (hrange : Convex ℝ (range j))
    (h : ∀ x, ∃ e : OpenPartialHomeomorph X H, x ∈ e.source ∧
      (∀ i, ∃ C, Convex ℝ C ∧ ∀ y ∈ e.source, τ y ∈ square i ↔ j (e y) ∈ C) ∧
      (∀ z, ∃ C, Convex ℝ C ∧ ∀ y ∈ e.source, τ y = corner z ↔ j (e y) ∈ C) ∧
      ∀ i z, τ x = corner z → τ x ∈ square i → ∃ C, Convex ℝ C ∧
        j (e x) ∈ closure (C ∩ range j) ∧
        ∀ y ∈ e.source, τ y ∈ square i ∧ τ y ≠ τ x ↔ j (e y) ∈ C) :
    IsRegular τ where
  locallyConnectedSpace_square i := locallyConnectedSpace_of_chart hj hrange fun x _ => by
    obtain ⟨e, hxe, hsq, -, -⟩ := h x
    obtain ⟨C, hC, hCs⟩ := hsq i
    exact ⟨e, C, hxe, hC, hCs⟩
  locallyConnectedSpace_corner z := locallyConnectedSpace_of_chart hj hrange fun x _ => by
    obtain ⟨e, hxe, -, hco, -⟩ := h x
    obtain ⟨C, hC, hCs⟩ := hco z
    exact ⟨e, C, hxe, hC, hCs⟩
  exists_nhds_sdiff i z x hxz hxi U hU := by
    obtain ⟨e, hxe, -, -, hsd⟩ := h x
    obtain ⟨C, hC, hcl, hCs⟩ := hsd i z hxz hxi
    obtain ⟨W, hW, hWU, hWe, hWC⟩ := exists_nhds_isPreconnected_inter hj hrange e hxe hU
    have heq : (W ∩ τ ⁻¹' square i) \ τ ⁻¹' {τ x} = W ∩ (fun y => j (e y)) ⁻¹' C := by
      ext y
      exact ⟨fun hy => ⟨hy.1.1, (hCs y (hWe hy.1.1)).1 ⟨hy.1.2, hy.2⟩⟩,
        fun hy => ⟨⟨hy.1, ((hCs y (hWe hy.1)).2 hy.2).1⟩, ((hCs y (hWe hy.1)).2 hy.2).2⟩⟩
    exact ⟨W, hW, hWU, heq ▸ (hWC C hC).1, heq ▸ (hWC C hC).2 hcl⟩

end Topology.Grid

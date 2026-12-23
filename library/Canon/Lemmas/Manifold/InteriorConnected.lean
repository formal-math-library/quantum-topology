/-
Neighbourhoods whose interior part is connected.
-/
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The interior of a manifold near a point

Near every point of a manifold with boundary the interior is connected.

## Main results

* `Manifold.exists_nhds_isPreconnected_inter_interior`.
-/

open Set Topology

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
/-- Every point of a manifold has small neighbourhoods with connected interior part. -/
theorem exists_nhds_isPreconnected_inter_interior (x : M) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, N ⊆ U ∧ IsPreconnected (N ∩ I.interior M) := by
  set e := chartAt H x
  have hx : x ∈ e.source := mem_chart_source H x
  have hV : IsOpen (I.symm ⁻¹' (e.target ∩ e.symm ⁻¹' interior U)) :=
    (e.isOpen_inter_preimage_symm isOpen_interior).preimage I.continuous_symm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (hV.mem_nhds (x := I (e x)) (by
    rw [mem_preimage, I.left_inv]
    exact ⟨e.map_source hx, by
      rw [mem_preimage, e.left_inv hx]; exact mem_interior_iff_mem_nhds.2 hU⟩))
  have hint : ∀ y ∈ e.source, y ∈ I.interior M ↔ I (e y) ∈ interior (range I) := fun y hy =>
    (I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H x) hy).trans
      ⟨fun h => e.interior_extend_target_subset_interior_range h,
        fun h => e.mem_interior_extend_target (e.map_source hy) h⟩
  refine ⟨e.source ∩ (I ∘ e) ⁻¹' Metric.ball (I (e x)) r,
    Filter.inter_mem (e.open_source.mem_nhds hx)
    ((I.continuousAt.comp (e.continuousAt hx)).preimage_mem_nhds (Metric.ball_mem_nhds _ hr)),
    fun y hy => ?_, ?_⟩
  · have h := (hball hy.2).2
    rw [Function.comp_apply, I.left_inv, mem_preimage, e.left_inv hy.1] at h
    exact interior_subset h
  · have himage : e.source ∩ (I ∘ e) ⁻¹' Metric.ball (I (e x)) r ∩ I.interior M =
        (e.symm ∘ I.symm) '' (Metric.ball (I (e x)) r ∩ interior (range I)) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyb⟩, hyi⟩
        exact ⟨I (e y), ⟨hyb, (hint y hy).1 hyi⟩, by
          rw [Function.comp_apply, I.left_inv, e.left_inv hy]⟩
      · rintro ⟨p, ⟨hp, hpi⟩, rfl⟩
        have ht := (hball hp).1
        have he : I (e ((e.symm ∘ I.symm) p)) = p := by
          rw [Function.comp_apply, e.right_inv ht, I.right_inv (interior_subset hpi)]
        exact ⟨⟨e.map_target ht, by rwa [mem_preimage, Function.comp_apply, he]⟩,
          (hint _ (e.map_target ht)).2 (mem_of_eq_of_mem he hpi)⟩
    rw [himage]
    refine (((convex_ball _ _).inter I.convex_range.interior).isPreconnected).image _
      (e.continuousOn_symm.comp I.continuous_symm.continuousOn fun p hp => (hball hp.1).1)

end Manifold

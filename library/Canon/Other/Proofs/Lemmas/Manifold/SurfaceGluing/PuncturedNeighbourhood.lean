import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Walls
import Canon.Other.Proofs.Manifold.Surface.Marked

/-!
# Small neighbourhoods of a point of a marked surface

No point of a marked surface is isolated, and each has small neighbourhoods which stay connected
when the point is removed.
-/

noncomputable section

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- No point of a surface is isolated. -/
lemma neBot_nhdsWithin_compl (p : S.carrier) : (𝓝[≠] p).NeBot := by
  set φ := extChartAt (𝓡∂ 2) p
  set q := φ p
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hq : 0 ≤ q 0 := by
    have := extChartAt_target_subset_range p (mem_extChartAt_target (I := 𝓡∂ 2) p)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hl : Tendsto (fun t : ℝ => q + t • e₀) (𝓝[>] 0) (𝓝[range (𝓡∂ 2)] q) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ => q + t • e₀ := by fun_prop
      exact ((hc.tendsto' 0 q (by simp)).mono_left nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ (q + t • e₀) 0
      simp [e₀]
      linarith
  have hs : Tendsto (fun t : ℝ => φ.symm (q + t • e₀)) (𝓝[>] 0) (𝓝[≠] p) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := ((continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).tendsto.comp
        (hl.mono_right nhdsWithin_le_nhds))
      rwa [φ.left_inv (mem_extChartAt_source p)] at this
    · filter_upwards [hl.eventually (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p),
        self_mem_nhdsWithin] with t ht (ht0 : 0 < t) h
      have e := congrArg φ h
      rw [φ.right_inv ht] at e
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
      simp [e₀, q] at this
      linarith
  exact hs.neBot

/-- Every point has a neighbourhood inside any given one that stays connected when the point is
removed. -/
lemma exists_nhds_preconnected_diff (p : S.carrier) {N : Set S.carrier} (hN : N ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ N ∧ IsPreconnected (W \ {p}) := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  swap
  · exact exists_nhds_punctured_preconnected hb hN
  set φ := extChartAt (𝓡∂ 2) p
  set q := φ p
  have hq : _root_.interior (range (𝓡∂ 2)) ∈ 𝓝 q := isOpen_interior.mem_nhds hi
  have ht : φ.target ∈ 𝓝 q := by
    have := extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p
    rwa [nhdsWithin_eq_nhds.2 (mem_of_superset hq interior_subset)] at this
  have hn : φ.symm ⁻¹' N ∈ 𝓝 q := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds
    (show N ∈ 𝓝 (φ.symm q) by rwa [φ.left_inv (mem_extChartAt_source p)])
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem ht hn)
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball q r, inter_mem (extChartAt_source_mem_nhds p)
    ((continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds q hr)), ?_, ?_⟩
  · rintro x ⟨hxs, hx⟩
    have := (hsub hx).2
    rwa [mem_preimage, φ.left_inv hxs] at this
  have e : (φ.source ∩ φ ⁻¹' Metric.ball q r) \ {p} = φ.symm '' (Metric.ball q r \ {q}) := by
    refine Subset.antisymm (fun x ⟨⟨hxs, hx⟩, hne⟩ => ⟨φ x, ⟨hx, fun h => hne ?_⟩,
      φ.left_inv hxs⟩) ?_
    · exact φ.injOn hxs (mem_extChartAt_source p) h
    · rintro _ ⟨u, ⟨hu, hne⟩, rfl⟩
      have hut := (hsub hu).1
      refine ⟨⟨φ.map_target hut, by rwa [mem_preimage, φ.right_inv hut]⟩, fun h => hne ?_⟩
      show u = q
      rw [← φ.right_inv hut, h]
  rw [e]
  exact (isPreconnected_ball_diff_center (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) q r).image _
    ((continuousOn_extChartAt_symm p).mono (sdiff_subset.trans fun u hu => (hsub hu).1))

end Canon.MarkedSurface

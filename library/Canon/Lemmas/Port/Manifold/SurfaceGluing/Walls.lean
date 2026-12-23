import Canon.Lemmas.Port.Manifold.EdgeOrientation
import Canon.Lemmas.Port.Skein.Triangulation.Dart
import Mathlib.Logic.Equiv.Basic
import Canon.Lemmas.Port.Notions.Skein.ChekhovFock.Seed
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Two boundary segments in each part of a triangulated surface

When all marked points lie on the boundary, the faces joined across interior edges fill clopen
parts of the surface: a marked point of the boundary has neighbourhoods that stay connected when
it is removed. So a part holds two marked points if its components do, and the two turnings about
them end at two different boundary sides.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Port

/-- A boundary point of a surface has a connected neighbourhood inside any given one, which stays
connected when the point is removed. -/
theorem MarkedSurface.exists_nhds_punctured_preconnected {S : MarkedSurface} {p : S.carrier}
    (hp : p ∈ S.boundary) {N : Set S.carrier} (hN : N ∈ 𝓝 p) :
    ∃ W ∈ 𝓝 p, W ⊆ N ∧ IsPreconnected (W \ {p}) := by
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set q := φ p with hq
  have hran : range (𝓡∂ 2) = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0} :=
    range_modelWithCornersEuclideanHalfSpace 2
  have hq0 : q 0 = 0 := by
    have : q ∈ frontier (range (𝓡∂ 2)) := hp
    rw [hran, frontier_halfSpace 2 0 0] at this
    exact this.symm
  have h₁ : φ.target ∈ 𝓝[range (𝓡∂ 2)] q := extChartAt_target_mem_nhdsWithin p
  have h₂ : φ.symm ⁻¹' N ∈ 𝓝[range (𝓡∂ 2)] q := by
    have := (continuousAt_extChartAt_symm (I := 𝓡∂ 2) p).preimage_mem_nhds
      (show N ∈ 𝓝 (φ.symm q) by rwa [φ.left_inv (mem_extChartAt_source p)])
    exact mem_nhdsWithin_of_mem_nhds this
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem h₁ h₂)
  rw [hran] at hsub
  set C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball q r ∩ {u | 0 ≤ u 0} with hC
  set C' : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball q r ∩ {u | 0 < u 0}
  refine ⟨φ.source ∩ φ ⁻¹' C, ?_, ?_, ?_⟩
  · refine inter_mem (extChartAt_source_mem_nhds p) ?_
    have hb : φ ⁻¹' Metric.ball q r ∈ 𝓝 p :=
      (continuousAt_extChartAt p).preimage_mem_nhds (Metric.ball_mem_nhds q hr)
    filter_upwards [hb, extChartAt_source_mem_nhds (I := 𝓡∂ 2) p] with x hx hxs
    refine ⟨hx, ?_⟩
    exact hran.subset (extChartAt_target_subset_range p (φ.map_source hxs))
  · rintro x ⟨hxs, hx⟩
    have := (hsub hx).2
    rwa [mem_preimage, φ.left_inv hxs] at this
  · have himage : φ.symm '' (C \ {q}) = (φ.source ∩ φ ⁻¹' C) \ {p} := by
      refine Subset.antisymm ?_ fun x ⟨⟨hxs, hx⟩, hne⟩ =>
        ⟨φ x, ⟨hx, fun h => hne ?_⟩, φ.left_inv hxs⟩
      · rintro _ ⟨u, ⟨hu, hne⟩, rfl⟩
        have hut := (hsub hu).1
        refine ⟨⟨φ.map_target hut, by rwa [mem_preimage, φ.right_inv hut]⟩, fun h => hne ?_⟩
        show u = q
        rw [← φ.right_inv hut, h]
      · exact φ.injOn hxs (mem_extChartAt_source p) h
    rw [← himage]
    refine IsPreconnected.image ?_ _ ((continuousOn_extChartAt_symm p).mono
      (sdiff_subset.trans fun u hu => (hsub hu).1))
    have hcoord : IsLinearMap ℝ fun u : EuclideanSpace ℝ (Fin 2) => u 0 :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    refine ((convex_ball q r).inter (convex_halfSpace_gt hcoord 0)).isPreconnected.subset_closure
      ?_ ?_
    · rintro u ⟨hu, hu0⟩
      refine ⟨⟨hu, show 0 ≤ u 0 from le_of_lt hu0⟩, fun h => ?_⟩
      obtain rfl : u = q := h
      exact absurd hu0 (by simp [hq0])
    · rintro u ⟨⟨hu, hu0⟩, -⟩
      refine mem_closure_of_tendsto (f := fun t : ℝ => u + t • EuclideanSpace.single (0 : Fin 2)
        (1 : ℝ))
        (b := 𝓝[>] (0 : ℝ)) ?_ ?_
      · have hc : Continuous fun t : ℝ => u + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      · have hc : Continuous fun t : ℝ => u + t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
          fun_prop
        filter_upwards [eventually_mem_nhdsWithin, (hc.tendsto' 0 u (by simp)).eventually
          (Metric.isOpen_ball.mem_nhds hu) |>.filter_mono nhdsWithin_le_nhds] with t ht htb
        exact ⟨htb, by simp; linarith [show (0 : ℝ) < t from ht, show (0 : ℝ) ≤ u 0 from hu0]⟩

end Port

end

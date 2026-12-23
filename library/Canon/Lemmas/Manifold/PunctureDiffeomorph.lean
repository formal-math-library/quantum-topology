/-
Diffeomorphisms between closed surfaces less finitely many points.
-/
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.FurtherProofs.BorderedMoves.RelativeSmoothing
import Canon.Lemmas.Topology.FinitePunctureExtension

/-!
# Diffeomorphisms of punctured surfaces

A diffeomorphism between closed surfaces less finitely many points need not be smooth at the
punctures, but near any closed set that misses them it agrees with a diffeomorphism of the surfaces.

Route: the map extends to a homeomorphism of the surfaces, which is then smoothed away from the
closed set.

## Main results

* `Manifold.exists_diffeomorph_of_compl_finite`
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private theorem one_lt_rank : 1 < Module.rank ℝ E2 :=
  Module.one_lt_rank_of_one_lt_finrank (by simp)

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace E2 X] [TopologicalSpace Y]
  [T2Space Y] [ChartedSpace E2 Y]

omit [T2Space X] in
/-- The points of a surface are not isolated and have small neighbourhoods that stay connected
without them. -/
theorem hasConnectedPunctures (F : Set X) : TopologicalSpace.HasConnectedPunctures F := by
  refine fun p _ => ⟨?_, fun N hN => ?_⟩
  · let e := chartAt E2 p
    have hp : p ∈ e.source := mem_chart_source E2 p
    refine Tendsto.neBot (x := 𝓝[≠] e p) (tendsto_nhdsWithin_iff.2
      ⟨(e.tendsto_symm hp).mono_left nhdsWithin_le_nhds, ?_⟩)
    filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hp)),
      self_mem_nhdsWithin] with y hy hne h
    exact hne (e.right_inv hy ▸ congrArg e h)
  · obtain ⟨U, hU, hpU, hUN, hc⟩ := exists_isOpen_isPreconnected_diff_singleton (I := 𝓡 2)
      one_lt_rank (BoundarylessManifold.isInteriorPoint (x := p)) hN
    exact ⟨U, hUN, hU, hpU, hc⟩

variable [CompactSpace X] [IsManifold (𝓡 2) ∞ X] [CompactSpace Y] [IsManifold (𝓡 2) ∞ Y]

/-- **Filling in punctures smoothly.**  A diffeomorphism between the complements of finite sets in
closed surfaces agrees near a closed set that misses the punctures with a diffeomorphism of the
surfaces. -/
theorem exists_diffeomorph_of_compl_finite (k : PartialDiffeomorph (𝓡 2) (𝓡 2) X Y ∞)
    (hs : k.sourceᶜ.Finite) (ht : k.targetᶜ.Finite) {K : Set X} (hK : IsClosed K)
    (hKs : K ⊆ k.source) : ∃ Φ : X ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Y, ∀ᶠ x in 𝓝ˢ K, Φ x = k x := by
  obtain ⟨b, hb, -⟩ := TopologicalSpace.exists_homeomorph_of_compl_finite hs
    (hasConnectedPunctures _) ht (hasConnectedPunctures _) (f := k) (g := k.symm)
    (by rw [compl_compl]; exact k.contMDiffOn_toFun.continuousOn)
    (by rw [compl_compl, compl_compl]; exact k.map_source')
    (by rw [compl_compl]; exact k.contMDiffOn_invFun.continuousOn)
    (by rw [compl_compl, compl_compl]; exact k.map_target')
    (by rw [compl_compl]; exact k.left_inv')
    (by rw [compl_compl]; exact k.right_inv')
  rw [compl_compl] at hb
  obtain ⟨Φ, hΦ⟩ := FurtherProofs.exists_diffeomorph_eventuallyEq b hK fun x hx =>
    ⟨k, hKs hx, hb⟩
  refine ⟨Φ, ?_⟩
  filter_upwards [hΦ, k.open_source.mem_nhdsSet.2 hKs] with x hx hxs
  rw [hx, hb hxs]

end Manifold

end

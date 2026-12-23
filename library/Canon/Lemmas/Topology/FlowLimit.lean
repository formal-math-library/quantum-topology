/-
Limits of the orbits of a flow with finitely many rest points.
-/
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Limits of orbits

A curve in a compact Hausdorff space whose cluster points at infinity lie in a finite set converges.
So the orbits of a flow converge if it has finitely many rest points and a function increases
strictly along all other orbits.

## Main results

* `Continuous.exists_tendsto_of_finite`: curves with finitely many cluster points.
* `exists_tendsto_of_strictMono_flow`: orbits of a flow.
-/

open Set Filter
open scoped Topology

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

/-- A curve whose cluster points at infinity lie in a finite set converges to one of its points. -/
theorem Continuous.exists_tendsto_of_finite {γ : ℝ → Y} (hγ : Continuous γ) {C : Set Y}
    (hC : C.Finite) (h : ∀ z, MapClusterPt z atTop γ → z ∈ C) :
    ∃ p ∈ C, Tendsto γ atTop (𝓝 p) := by
  obtain ⟨p, hp : MapClusterPt p atTop γ⟩ := exists_clusterPt_of_compactSpace (map γ atTop)
  refine ⟨p, h p hp, tendsto_nhds_of_unique_mapClusterPt fun q hq => ?_⟩
  by_contra hqp
  -- separate `p` from the other points; the curve ends up in one of the two open sets
  obtain ⟨U, V, hU, hV, hpU, hCV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact isCompact_singleton
    (hC.sdiff (t := {p})).isCompact (disjoint_singleton_left.2 fun h' => h'.2 rfl)
  have hev : ∀ᶠ t in atTop, γ t ∈ U ∪ V := by
    by_contra hne
    obtain ⟨z, hz, hzc⟩ := (hU.union hV).isClosed_compl.isCompact.exists_mapClusterPt_of_frequently
      (not_eventually.1 hne)
    exact hz ((eq_or_ne z p).imp (fun e => hpU e) fun e => hCV ⟨h z hzc, e⟩)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  obtain ⟨s, hsU, hs⟩ :=
    ((hp.frequently (hU.mem_nhds (hpU rfl))).and_eventually (eventually_ge_atTop T)).exists
  obtain ⟨t, htV, ht⟩ := ((hq.frequently (hV.mem_nhds (hCV ⟨h q hq, hqp⟩))).and_eventually
    (eventually_ge_atTop T)).exists
  have hconn : IsPreconnected (γ '' Ici T) := isPreconnected_Ici.image γ hγ.continuousOn
  exact disjoint_left.1 hUV (hconn.subset_left_of_subset_union hU hV hUV (image_subset_iff.2 hT)
    ⟨_, mem_image_of_mem γ hs, hsU⟩ (mem_image_of_mem γ ht)) htV

/-- The orbits of a flow on a compact space with finitely many rest points converge if a function
increases strictly along the others. -/
theorem exists_tendsto_of_strictMono_flow {Θ : ℝ → Y → Y} {g : Y → ℝ} {C : Set Y}
    (hΘ : Continuous fun q : ℝ × Y => Θ q.1 q.2) (hadd : ∀ s t y, Θ (s + t) y = Θ s (Θ t y))
    (hg : Continuous g) (hC : C.Finite) (hfix : ∀ p ∈ C, ∀ t, Θ t p = p)
    (hmono : ∀ y ∉ C, StrictMono fun t => g (Θ t y)) (y : Y) :
    ∃ p ∈ C, Tendsto (fun t => Θ t y) atTop (𝓝 p) := by
  by_cases hy : y ∈ C
  · exact ⟨y, hy, by simp [hfix y hy]⟩
  refine (hΘ.comp (continuous_id.prodMk continuous_const)).exists_tendsto_of_finite hC
    fun z hz => ?_
  by_contra hzC
  -- the function is constant along the orbit of a cluster point
  have hL := tendsto_atTop_ciSup (hmono y hy).monotone
    ((isCompact_range hg).bddAbove.mono (range_comp_subset_range (fun t => Θ t y) g))
  have hval : ∀ s, g (Θ s z) = ⨆ t, g (Θ t y) := fun s => by
    have h1 : MapClusterPt (g (Θ s z)) atTop (fun t => g (Θ (s + t) y)) := by
      simp only [hadd]
      exact hz.continuousAt_comp (f := fun w => g (Θ s w))
        (hg.comp (hΘ.comp (continuous_const.prodMk continuous_id))).continuousAt
    exact eq_of_nhds_neBot
      (ClusterPt.mono h1 (hL.comp (tendsto_atTop_add_const_left _ s tendsto_id)))
  exact (hmono z hzC zero_lt_one).ne ((hval 0).trans (hval 1).symm)

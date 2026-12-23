/-
Maps into a space with barycentric weights.
-/
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.Weights

/-!
# Maps into a space with barycentric weights

The topology of a space with barycentric weights is the coarsest one in which the weights are
continuous.  So a map into the space is continuous when its weights are.

## Main results

* `Supplements.RegularNeighbourhood.tendsto_of_weight`
* `Supplements.RegularNeighbourhood.continuous_of_weight`
-/

open Filter Manifold3 Set Topology

namespace Supplements.RegularNeighbourhood

variable {M : Type*} [TopologicalSpace M] {V : Type*} {W : Weights M V}

/-- Points converge when all their weights do. -/
theorem tendsto_of_weight {ι : Type*} {l : Filter ι} {c : ι → M} {p : M}
    (h : ∀ v, Tendsto (fun i => W.weight v (c i)) l (𝓝 (W.weight v p))) : Tendsto c l (𝓝 p) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU => ?_
  obtain ⟨v, hv⟩ := Weights.carrier_nonempty (W := W) p
  -- along the ultrafilter the points lie in one closed simplex at `v`
  obtain ⟨s, ⟨hs, -⟩, hsU⟩ : ∃ s ∈ {s ∈ W.faces | v ∈ s}, {i | W.carrier (c i) = s} ∈ U := by
    refine (Ultrafilter.finite_biUnion_mem_iff (W.finite_star v)).1 ?_
    filter_upwards [((h v).mono_left hU).eventually_const_lt (W.mem_carrier.1 hv)] with i hi
    exact mem_iUnion₂.2 ⟨W.carrier (c i), ⟨W.carrier_mem _, W.mem_carrier.2 hi⟩, rfl⟩
  obtain ⟨q, -, hq⟩ := (W.isCompact_face s hs).ultrafilter_le_nhds (U.map c)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (mem_of_superset hsU fun _ hi => Eq.subset hi)))
  obtain rfl : q = p := W.eq_of_weight q p fun w =>
    tendsto_nhds_unique (((W.continuous_weight w).tendsto q).comp hq) ((h w).mono_left hU)
  exact hq

/-- A map is continuous at a point when its weights are. -/
theorem continuousAt_of_weight {Z : Type*} [TopologicalSpace Z] {g : Z → M} {z : Z}
    (h : ∀ v, ContinuousAt (fun z => W.weight v (g z)) z) : ContinuousAt g z :=
  tendsto_of_weight h

/-- A map is continuous when its weights are. -/
theorem continuous_of_weight {Z : Type*} [TopologicalSpace Z] {g : Z → M}
    (h : ∀ v, Continuous fun z => W.weight v (g z)) : Continuous g :=
  continuous_iff_continuousAt.2 fun _ => continuousAt_of_weight fun v => (h v).continuousAt

end Supplements.RegularNeighbourhood

import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.LinearBox

/-!
# Orbits and regions of a flow with linear zeros

Zeros are fixed by the flow, limits along orbits are invariant under it, and so are both
graphs.

## Main results

* `LinearZeroFlow.field_eq_zero`;
* `LinearZeroFlow.tendsto_atTop_flow_iff`, `LinearZeroFlow.tendsto_atBot_flow_iff`;
* `LinearZeroFlow.flow_mem_lowGraph_iff`, `LinearZeroFlow.flow_mem_highGraph_iff`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.LinearZeroFlow

variable {M : ClosedOrientedManifold 3} (H : LinearZeroFlow M)

/-- A linear chart at a zero, with a cube in its target. -/
theorem exists_chart_box {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) :
    ∃ φ, IsLinearChart H.field p i φ ∧ ∃ r, 0 < r ∧ coordBox r ⊆ φ.target := by
  obtain ⟨φ, hφ⟩ := (H.isLinearZero i p hp).exists_chart
  exact ⟨φ, hφ, exists_coordBox_subset
    (φ.open_target.mem_nhds (hφ.map_center ▸ φ.map_source hφ.mem_source))⟩

/-- A zero is fixed by the flow. -/
theorem flow_zero_eq {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) (t : ℝ) : H.flow t p = p := by
  obtain ⟨φ, hφ, -⟩ := H.exists_chart_box hp
  exact hφ.flow_center H.isFlow H.contMDiff_field t

variable {H} in
/-- The field vanishes at the zeros. -/
theorem field_eq_zero {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) : H.field p = 0 := by
  have h1 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t => H.flow t p) 0 0 :=
    (hasMFDerivAt_const p 0).congr_of_eventuallyEq (.of_forall (H.flow_zero_eq hp))
  have e : (1 : ℝ) • H.field (H.flow 0 p) = 0 :=
    DFunLike.congr_fun (hasMFDerivAt_unique (H.isFlow.isIntegralCurve p 0) h1) (1 : ℝ)
  simpa [H.isFlow.map_zero] using e

/-- The limit in the future is the same along an orbit. -/
theorem tendsto_atTop_flow_iff {x p : M.carrier} (s : ℝ) :
    Tendsto (fun t => H.flow t (H.flow s x)) atTop (𝓝 p) ↔
      Tendsto (fun t => H.flow t x) atTop (𝓝 p) := by
  simp only [← H.isFlow.map_add]
  exact ⟨fun h => (h.comp (tendsto_atTop_add_const_right atTop (-s) tendsto_id)).congr
      fun t => by simp,
    fun h => h.comp (tendsto_atTop_add_const_right atTop s tendsto_id)⟩

/-- The limit in the past is the same along an orbit. -/
theorem tendsto_atBot_flow_iff {x p : M.carrier} (s : ℝ) :
    Tendsto (fun t => H.flow t (H.flow s x)) atBot (𝓝 p) ↔
      Tendsto (fun t => H.flow t x) atBot (𝓝 p) := by
  simp only [← H.isFlow.map_add]
  exact ⟨fun h => (h.comp (tendsto_atBot_add_const_right atBot (-s) tendsto_id)).congr
      fun t => by simp,
    fun h => h.comp (tendsto_atBot_add_const_right atBot s tendsto_id)⟩

/-- The lower graph is invariant under the flow. -/
theorem flow_mem_lowGraph_iff {x : M.carrier} (t : ℝ) :
    H.flow t x ∈ H.lowGraph ↔ x ∈ H.lowGraph := by
  simp only [lowGraph, mem_union, Finset.mem_coe, mem_ofPred_eq, H.tendsto_atTop_flow_iff]
  refine or_congr ⟨fun h => ?_, fun h => by rwa [H.flow_zero_eq h]⟩ Iff.rfl
  have := H.flow_zero_eq h (-t)
  rw [← H.isFlow.map_add, neg_add_cancel, H.isFlow.map_zero] at this
  rwa [this]

/-- The upper graph is invariant under the flow. -/
theorem flow_mem_highGraph_iff {x : M.carrier} (t : ℝ) :
    H.flow t x ∈ H.highGraph ↔ x ∈ H.highGraph := by
  simp only [highGraph, mem_union, Finset.mem_coe, mem_ofPred_eq, H.tendsto_atBot_flow_iff]
  refine or_congr ⟨fun h => ?_, fun h => by rwa [H.flow_zero_eq h]⟩ Iff.rfl
  have := H.flow_zero_eq h (-t)
  rw [← H.isFlow.map_add, neg_add_cancel, H.isFlow.map_zero] at this
  rwa [this]

end Canon.LinearZeroFlow

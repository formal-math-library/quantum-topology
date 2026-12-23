/-
Spaces with charts in a normed space have a basis of contractible open sets.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sets.Opens

/-!
# Spaces with charts in a normed space

The hypotheses of the comparison of sheaf and singular cohomology: in a metrizable space all open
sets are paracompact, and in a space with charts in a real normed space the contractible open sets
form a basis.

## Main results

* `FarTopology.CochainSheaf.paracompactSpace_opens`
* `FarTopology.CochainSheaf.exists_contractible_opens_le`
* `FarTopology.CochainSheaf.exists_chart_of_isLocalHomeomorph`
-/

open TopologicalSpace Topology

namespace FarTopology.CochainSheaf

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Open sets of a metrizable space are paracompact. -/
theorem paracompactSpace_opens [MetrizableSpace X] (V : Opens X) : ParacompactSpace V := by
  let := metrizableSpaceMetric X
  exact Metric.instParacompactSpace

/-- A countable product of metrizable spaces is metrizable. -/
theorem metrizableSpace_pi_of_countable {ι : Type*} [Countable ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] [∀ i, MetrizableSpace (A i)] : MetrizableSpace (∀ i, A i) :=
  let := fun i => pseudoMetrizableSpaceUniformity (A i)
  have := fun i => pseudoMetrizableSpaceUniformity_countably_generated (A i)
  have : PseudoMetrizableSpace (∀ i, A i) := inferInstance
  inferInstance

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a space with charts in a real normed space every neighbourhood contains a contractible
open one. -/
theorem exists_contractible_opens_le
    (h : ∀ x : X, ∃ e : OpenPartialHomeomorph X E, x ∈ e.source) (x : X) (U : Opens X)
    (hx : x ∈ U) : ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W := by
  obtain ⟨e, he⟩ := h x
  have hV : IsOpen (e.target ∩ e.symm ⁻¹' (U : Set X)) :=
    e.symm.isOpen_inter_preimage U.2
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV (e x)
    ⟨e.map_source he, by simpa [e.left_inv he] using hx⟩
  let W : Opens X := ⟨e.source ∩ e ⁻¹' Metric.ball (e x) r,
    e.isOpen_inter_preimage Metric.isOpen_ball⟩
  have hW : e '' (W : Set X) = Metric.ball (e x) r := by
    refine Set.Subset.antisymm (Set.image_subset_iff.2 fun y hy => hy.2) fun v hv => ?_
    exact ⟨e.symm v, ⟨e.map_target (hball hv).1, by simpa [e.right_inv (hball hv).1] using hv⟩,
      e.right_inv (hball hv).1⟩
  refine ⟨W, fun y hy => ?_, ⟨he, Metric.mem_ball_self hr⟩, ?_⟩
  · have := (hball hy.2).2
    simpa [e.left_inv hy.1] using this
  · have : ContractibleSpace (Metric.ball (e x) r) :=
      (convex_ball (e x) r).contractibleSpace ⟨e x, Metric.mem_ball_self hr⟩
    exact (e.homeomorphOfImageSubsetSource Set.inter_subset_left hW).contractibleSpace

omit [NormedSpace ℝ E] in
/-- Charts descend along a surjective local homeomorphism. -/
theorem exists_chart_of_isLocalHomeomorph {p : Y → X} (hp : IsLocalHomeomorph p)
    (hs : Function.Surjective p) (h : ∀ y : Y, ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source)
    (x : X) : ∃ e : OpenPartialHomeomorph X E, x ∈ e.source := by
  obtain ⟨y, rfl⟩ := hs x
  obtain ⟨f, hy, rfl⟩ := hp y
  obtain ⟨e, he⟩ := h y
  exact ⟨f.symm.trans e, f.map_source hy, by simpa [f.left_inv hy] using he⟩

end FarTopology.CochainSheaf

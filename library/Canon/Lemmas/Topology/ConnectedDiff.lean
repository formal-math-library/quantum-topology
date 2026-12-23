import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue

/-!
# Small neighbourhoods that stay connected when a set is taken away

* `exists_isConnected_diff_of_countable`: a countable set in a real normed space of dimension at
  least two.
* `exists_isConnected_diff_of_ordConnected`: ends of an interval.
-/

open Set Topology

/-- Small neighbourhoods in a real normed space of dimension at least two are connected off a
countable set. -/
theorem exists_isConnected_diff_of_countable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {S : Set E} (hS : S.Countable) (x : E) {N : Set E} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ S) := by
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨_, hrN, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
  let φ := OpenPartialHomeomorph.univBall x r
  have hφ : Function.Injective φ := by
    rw [← injOn_univ, ← OpenPartialHomeomorph.univBall_source x r]
    exact φ.injOn
  convert ((hS.preimage hφ).isConnected_compl_of_one_lt_rank hE).image φ
    (OpenPartialHomeomorph.continuous_univBall x r).continuousOn
  rw [← preimage_compl, image_preimage_eq_inter_range, sdiff_eq, inter_comm, ← image_univ,
    ← OpenPartialHomeomorph.univBall_source x r, φ.image_source_eq_target,
    OpenPartialHomeomorph.univBall_target x hr]

/-- Small neighbourhoods in a linear continuum are connected off a set with a dense interval as its
complement. -/
theorem exists_isConnected_diff_of_ordConnected {L : Type*} [ConditionallyCompleteLinearOrder L]
    [TopologicalSpace L] [OrderTopology L] [DenselyOrdered L] [LocallyConnectedSpace L] {S : Set L}
    (hS : Sᶜ.OrdConnected) (hd : Dense Sᶜ) (x : L) {N : Set L} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ S) :=
  let ⟨V, ⟨hV, hxV, hVc⟩, hVN⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.1 hN
  ⟨V, hVN, hV, hxV, hd.inter_open_nonempty V hV ⟨x, hxV⟩,
    (hVc.isPreconnected.ordConnected.inter hS).isPreconnected⟩

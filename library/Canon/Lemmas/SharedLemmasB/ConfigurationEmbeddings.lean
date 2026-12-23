import Canon.FactorizationHomology.Manifold
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.CompactOpen

/-!
# Configuration spaces as spaces of embeddings

A configuration of points of `M`, labelled by a finite set `I`, is an injective map from `I` to `M`.
Read `I` as a discrete space. In a space whose points are closed, the injective maps from `I` are
then the topological embeddings, and the configuration space is the space of embeddings.

## Main results

* `SharedLemmasB.ConfigurationEmbeddings.exists_homeomorph`: the two spaces are homeomorphic, each
  embedding going to its underlying function.
* `SharedLemmasB.ConfigurationEmbeddings.exists_configuration_not_isEmbedding`: with infinitely many
  labels there are more configurations than embeddings.
-/

universe u v

open Topology Filter FactorizationHomology

namespace SharedLemmasB.ConfigurationEmbeddings

/-- From a finite discrete space to a space with closed points, the embeddings are the injective
maps. -/
theorem isEmbedding_iff_injective {I : Type u} {M : Type v} [TopologicalSpace I]
    [TopologicalSpace M] [Finite I] [DiscreteTopology I] [T1Space M] {f : I → M} :
    IsEmbedding f ↔ Function.Injective f :=
  ⟨fun h => h.injective, fun h => (IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology h fun _ _ => (Set.toFinite _).isClosed).isEmbedding⟩

/-- **A configuration space is a space of embeddings**: for a finite discrete space `I` and a space
`M` with closed points, the configurations of points of `M` labelled by `I` are the embeddings of
`I` in `M`, also as a topological space. -/
theorem exists_homeomorph (I : Type u) (M : Type v) [TopologicalSpace I] [TopologicalSpace M]
    [Finite I] [DiscreteTopology I] [T1Space M] :
    ∃ e : Emb I M ≃ₜ TopCat.configurationSpace I M, ∀ f, (e f).1 = f.1 :=
  ⟨ContinuousMap.homeoFnOfDiscrete.subtype fun _ => isEmbedding_iff_injective, fun _ => rfl⟩

/-- **Infinitely many labels**: the points `0, 1, 1/2, 1/3, …` of the line form a configuration
labelled by the natural numbers, but no embedding of the discrete space of natural numbers. -/
theorem exists_configuration_not_isEmbedding :
    ∃ c : TopCat.configurationSpace ℕ ℝ, ¬ IsEmbedding c.1 := by
  refine ⟨⟨fun n => (n : ℝ)⁻¹, fun m n h => Nat.cast_injective (inv_injective h)⟩, fun h => ?_⟩
  have h₀ : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 ((0 : ℕ) : ℝ)⁻¹) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h₁ : Tendsto id atTop (𝓝 (0 : ℕ)) := (h.tendsto_nhds_iff (f := id)).2 h₀
  rw [nhds_discrete, tendsto_pure] at h₁
  obtain ⟨n, hn, hn'⟩ := (h₁.and (eventually_gt_atTop 0)).exists
  exact hn'.ne' hn

end SharedLemmasB.ConfigurationEmbeddings

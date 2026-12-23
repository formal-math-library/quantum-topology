import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The topology of a tangent bundle

The tangent bundle of a separated manifold is separated. That of a second countable
finite-dimensional one is second countable and metrisable.

## Main results

* `Canon.t2Space_tangentBundle`, `Canon.metrizableSpace_tangentBundle`
-/

noncomputable section

open Bundle Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold J ∞ M] [T2Space M]

/-- The tangent bundle of a separated manifold is separated. -/
lemma t2Space_tangentBundle : T2Space (TangentBundle J M) := by
  refine ⟨fun a b hne => ?_⟩
  by_cases h : a.proj = b.proj
  · let e := trivializationAt E' (TangentSpace J : M → Type _) a.proj
    have ha : a ∈ e.source := e.mem_source.2 (mem_baseSet_trivializationAt _ _ _)
    have hb : b ∈ e.source := e.mem_source.2 (h ▸ mem_baseSet_trivializationAt E' _ a.proj)
    obtain ⟨U, V, hU, hV, haU, hbV, hd⟩ :=
      t2_separation (x := e a) (y := e b) fun he => hne (e.injOn ha hb he)
    exact ⟨_, _, e.continuousOn.isOpen_inter_preimage e.open_source hU,
      e.continuousOn.isOpen_inter_preimage e.open_source hV, ⟨ha, haU⟩, ⟨hb, hbV⟩,
      (hd.preimage e).mono inter_subset_right inter_subset_right⟩
  · exact separated_by_continuous (FiberBundle.continuous_proj E' _) h

/-- The tangent bundle of a separated second countable finite-dimensional manifold is
metrisable. -/
lemma metrizableSpace_tangentBundle [FiniteDimensional ℝ E'] [SecondCountableTopology M] :
    MetrizableSpace (TangentBundle J M) := by
  have : T2Space (TangentBundle J M) := t2Space_tangentBundle
  have : LocallyCompactSpace H' := J.locallyCompactSpace
  have : SecondCountableTopology H' := J.secondCountableTopology
  have : ProperSpace E' := FiniteDimensional.proper ℝ E'
  have : LocallyCompactSpace (ModelProd H' E') :=
    inferInstanceAs (LocallyCompactSpace (H' × E'))
  have : SecondCountableTopology (ModelProd H' E') :=
    inferInstanceAs (SecondCountableTopology (H' × E'))
  obtain ⟨s, hsc, hs⟩ := TopologicalSpace.countable_cover_nhds fun x : M =>
    (chartAt H' x).open_source.mem_nhds (mem_chart_source H' x)
  have : SecondCountableTopology (TangentBundle J M) := by
    have hpick : ∀ x : M, ∃ p : TangentBundle J M, p.proj = x := fun x => ⟨⟨x, 0⟩, rfl⟩
    choose z hz using hpick
    refine ChartedSpace.secondCountable_of_countable_cover (ModelProd H' E') (s := z '' s) ?_
      (hsc.image z)
    refine eq_univ_of_forall fun q => ?_
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.1 (hs.symm ▸ mem_univ q.proj : q.proj ∈ _)
    refine mem_iUnion₂.2 ⟨z x, mem_image_of_mem z hx, ?_⟩
    rw [TangentBundle.mem_chart_source_iff, hz]
    exact hqx
  have : LocallyCompactSpace (TangentBundle J M) :=
    ChartedSpace.locallyCompactSpace (ModelProd H' E') _
  infer_instance

end Canon

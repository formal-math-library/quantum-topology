/-
Components of conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.Maps
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Components of conically smooth stratified spaces

Chart images are connected and form a basis, so a conically smooth stratified space is locally
connected and its components are open.

## Main results

* `Topology.IsInducing.connectedComponent_subset_image`: the components of an open and closed part
  are components of the whole.
* `Topology.ConicallySmoothStratifiedSpace.isPreconnected_range_chart`.
* `Topology.ConicallySmoothStratifiedSpace.locallyConnectedSpace`.
-/

open Set

namespace Topology

/-- The component of a point of an open and closed part lies in its component in the part. -/
theorem IsInducing.connectedComponent_subset_image {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {e : A → B} (he : IsInducing e) (hr : IsClopen (range e)) (a : A) :
    connectedComponent (e a) ⊆ e '' connectedComponent a := by
  have hsub := hr.connectedComponent_subset (mem_range_self a)
  have hp : IsPreconnected (e ⁻¹' connectedComponent (e a)) := by
    rw [← he.isPreconnected_image, image_preimage_eq_of_subset hsub]
    exact isPreconnected_connectedComponent
  intro b hb
  obtain ⟨a', rfl⟩ := hsub hb
  exact mem_image_of_mem e (hp.subset_connectedComponent mem_connectedComponent hb)

/-- The open cone is connected: each point is joined to the cone point along its ray. -/
instance OpenCone.preconnectedSpace {K : Type*} [TopologicalSpace K] :
    PreconnectedSpace (OpenCone K) := by
  refine ⟨isPreconnected_of_forall apex fun c _ => ?_⟩
  rcases eq_apex_or_eq_mk c with rfl | ⟨t, x, -, rfl⟩
  · exact ⟨{apex}, subset_univ _, rfl, rfl, isPreconnected_singleton⟩
  · exact ⟨range fun s => mk s x, subset_univ _, ⟨0, mk_zero x⟩, ⟨t, rfl⟩,
      isPreconnected_range (continuous_mk.comp (continuous_id.prodMk continuous_const))⟩

namespace ConicallySmoothStratifiedSpace

variable {X : ConicallySmoothStratifiedSpace}

/-- The range of a chart is connected. -/
theorem isPreconnected_range_chart {φ : BasicChart ConicallySmoothStructure X.toStratifiedSpace}
    (hφ : φ ∈ X.charts) : IsPreconnected (range φ.map) :=
  isPreconnected_range (X.str.isOpenEmbedding_map hφ).continuous

variable (X) in
/-- A conically smooth stratified space is locally connected. -/
instance locallyConnectedSpace : LocallyConnectedSpace X.carrier :=
  locallyConnectedSpace_of_connected_bases (fun _ s => s) _
    (fun _ => X.str.isConicallySmoothAtlas_charts.2.1.2.1.nhds_hasBasis) fun _ _ hs => by
      obtain ⟨φ, hφ, rfl⟩ := hs.1
      exact isPreconnected_range_chart hφ

end ConicallySmoothStratifiedSpace

end Topology

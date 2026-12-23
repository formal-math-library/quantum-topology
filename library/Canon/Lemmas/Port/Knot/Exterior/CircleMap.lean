import Canon.Lemmas.Port.Knot.Exterior.Abelianization
import Canon.Lemmas.Port.Knot.ExteriorGroup.SphereComplementConnected
import Canon.Lemmas.Port.Manifold.Curve.Class
import Canon.Lemmas.Port.Topology.CircleMaps
import Mathlib.Topology.TietzeExtension

/-!
# The meridian angle of a knot complement

The exterior of a Seifert framed tube about a knot maps to the circle so that on the boundary
torus the map is the meridian coordinate.

## Main results

* `Port.IsOrientationPreservingTube.exists_meridianAngle`
-/

noncomputable section

open Set Filter Topology
open scoped Real unitInterval

namespace Port

/-- An open subset of the source of a chart to a normed space has simply connected open
neighbourhoods of its points. -/
theorem exists_simplyConnected_nhds_of_chart {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : OpenPartialHomeomorph X E) {U : Set X}
    (hU : IsOpen U) (x : U) (hx : (x : X) ∈ e.source) :
    ∃ V : Set U, IsOpen V ∧ x ∈ V ∧ SimplyConnectedSpace V := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_image_of_subset_source
    (e.open_source.inter hU) inter_subset_left) _ (mem_image_of_mem e ⟨hx, x.2⟩)
  set W := e.source ∩ U ∩ e ⁻¹' Metric.ball (e x) r
  have hWe : e '' W = Metric.ball (e x) r := by
    refine subset_antisymm (image_subset_iff.2 fun y hy => hy.2) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := hball hy
    exact ⟨z, ⟨hz, hy⟩, rfl⟩
  have hWo : IsOpen W :=
    (e.continuousOn.mono inter_subset_left).isOpen_inter_preimage (e.open_source.inter hU)
      Metric.isOpen_ball
  refine ⟨Subtype.val ⁻¹' W, hWo.preimage continuous_subtype_val,
    ⟨⟨hx, x.2⟩, Metric.mem_ball_self hr⟩, ?_⟩
  have := (convex_ball (e x) r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
  let φ : ↥(Subtype.val ⁻¹' W : Set U) ≃ₜ W :=
    { toFun := fun y => ⟨y.1.1, y.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1.2⟩, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have := (φ.trans (e.homeomorphOfImageSubsetSource (fun y hy => hy.1.1) hWe)).contractibleSpace
  infer_instance

end Port

end

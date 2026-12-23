/-
The boundary of a manifold is locally connected.
-/
import Mathlib.Analysis.Convex.Gauge
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The boundary of a manifold is locally connected

The frontier of a convex set with interior is locally connected, because it is a retract of an
open subset of the space by the radial projection from an interior point.  In a chart of a `C¹`
manifold the boundary is an open part of the frontier of the range of the model, so the boundary is
locally connected and each of its connected components is open in it.

* `Convex.locallyConnectedSpace_frontier`
* `Manifold.locallyConnectedSpace_boundary`
* `Manifold.connectedComponentIn_boundary_mem_nhdsWithin`
-/

open scoped Manifold Topology
open Set

/-- The frontier of a convex set with non-empty interior in a normed space is locally
connected. -/
theorem Convex.locallyConnectedSpace_frontier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) (hne : (interior s).Nonempty) :
    LocallyConnectedSpace (frontier s) := by
  obtain ⟨z, hz⟩ := hne
  set s' : Set E := (fun x => z + x) ⁻¹' s with hs'
  have hc : Convex ℝ s' := hs.translate_preimage_right z
  have h0 : s' ∈ 𝓝 (0 : E) :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hz)
  have hfr : ∀ x, x ∈ frontier s' ↔ z + x ∈ frontier s := fun x => by
    have h : frontier s' = (Homeomorph.addLeft z) ⁻¹' frontier s :=
      ((Homeomorph.addLeft z).preimage_frontier s).symm
    rw [h]
    rfl
  have hg : Continuous fun x => gauge s' (x - z) :=
    (continuous_gauge hc h0).comp (continuous_id.sub continuous_const)
  set U : Set E := {x | 0 < gauge s' (x - z)} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const hg
  have hsub : ∀ x ∈ frontier s, gauge s' (x - z) = 1 := fun x hx =>
    (gauge_eq_one_iff_mem_frontier hc h0).2 ((hfr _).2 (by simpa using hx))
  have hmem : ∀ x : U, z + (gauge s' (x.1 - z))⁻¹ • (x.1 - z) ∈ frontier s := fun x => by
    refine (hfr _).1 ((gauge_eq_one_iff_mem_frontier hc h0).1 ?_)
    rw [gauge_smul_of_nonneg (inv_nonneg.2 x.2.le), smul_eq_mul, inv_mul_cancel₀ x.2.ne']
  let r : U → frontier s := fun x => ⟨_, hmem x⟩
  have hr : Continuous r := by
    refine Continuous.subtype_mk (continuous_const.add (Continuous.smul ?_ (by fun_prop))) _
    exact (hg.comp continuous_subtype_val).inv₀ fun x => x.2.ne'
  let i : frontier s → U := fun x =>
    ⟨x.1, show 0 < gauge s' (x.1 - z) by rw [hsub x x.2]; exact one_pos⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hri : Function.LeftInverse r i := fun x => Subtype.ext (by simp [r, i, hsub x.1 x.2])
  have : LocallyConnectedSpace U := hUo.locallyConnectedSpace
  exact (Topology.IsQuotientMap.of_inverse hi hr hri).isCoinducing.locallyConnectedSpace

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The boundary of a `C¹` manifold is locally connected. -/
theorem locallyConnectedSpace_boundary : LocallyConnectedSpace (I.boundary M) := by
  have : LocallyConnectedSpace (frontier (range I)) :=
    I.convex_range.locallyConnectedSpace_frontier I.nonempty_interior
  refine locallyConnectedSpace_iff_connected_subsets.2 fun x U hU => ?_
  set e := chartAt H x.1 with he
  let W : Set (I.boundary M) := Subtype.val ⁻¹' e.source
  have hWo : IsOpen W := e.open_source.preimage continuous_subtype_val
  have hxW : x ∈ W := mem_chart_source H x.1
  have hbd : ∀ y ∈ e.source, y ∈ I.boundary M ↔ I (e y) ∈ frontier (range I) := fun y hy => by
    have h := I.isInteriorPoint_iff_of_mem_atlas (n := 1) one_ne_zero (chart_mem_atlas H x.1) hy
    have h1 : y ∈ I.boundary M ↔ ¬ I.IsInteriorPoint y := by
      rw [← I.compl_interior]
      rfl
    rw [h1, h, I.isClosed_range.frontier_eq, mem_sdiff, and_iff_right (mem_range_self _),
      not_iff_not]
    refine ⟨fun hy' => e.interior_extend_target_subset_interior_range hy', fun hy' =>
      e.mem_interior_extend_target (e.map_source hy) hy'⟩
  let f : W → frontier (range I) := fun y => ⟨I (e y.1.1), (hbd _ y.2).1 y.1.2⟩
  let g : {p : frontier (range I) // I.symm p.1 ∈ e.target} → W := fun p =>
    ⟨⟨e.symm (I.symm p.1.1), (hbd _ (e.map_target p.2)).2 (by
      rw [e.right_inv p.2, I.right_inv (I.isClosed_range.frontier_subset p.1.2)]
      exact p.1.2)⟩, e.map_target p.2⟩
  have hT : IsOpen {p : frontier (range I) | I.symm p.1 ∈ e.target} :=
    e.open_target.preimage (I.continuous_symm.comp continuous_subtype_val)
  let Φ : W ≃ₜ {p : frontier (range I) // I.symm p.1 ∈ e.target} :=
    { toFun := fun y => ⟨f y, by
        show I.symm (I (e y.1.1)) ∈ e.target
        rw [I.left_inv]
        exact e.map_source y.2⟩
      invFun := g
      left_inv := fun y => Subtype.ext (Subtype.ext (by
        show e.symm (I.symm (I (e y.1.1))) = y.1.1
        rw [I.left_inv, e.left_inv y.2]))
      right_inv := fun p => Subtype.ext (Subtype.ext (by
        show I (e (e.symm (I.symm p.1.1))) = p.1.1
        rw [e.right_inv p.2, I.right_inv (I.isClosed_range.frontier_subset p.1.2)]))
      continuous_toFun := by
        refine ((I.continuous.comp ?_).subtype_mk _).subtype_mk _
        exact e.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2
      continuous_invFun := by
        refine ((Continuous.subtype_mk ?_ _)).subtype_mk _
        exact e.continuousOn_symm.comp_continuous
          (I.continuous_symm.comp (continuous_subtype_val.comp continuous_subtype_val))
          fun p => p.2 }
  have : LocallyConnectedSpace {p : frontier (range I) // I.symm p.1 ∈ e.target} :=
    hT.locallyConnectedSpace
  have : LocallyConnectedSpace W := Φ.locallyConnectedSpace
  obtain ⟨V, hV, hVc, hVU⟩ := locallyConnectedSpace_iff_connected_subsets.1 this ⟨x, hxW⟩
    (Subtype.val ⁻¹' U) (continuous_subtype_val.continuousAt.preimage_mem_nhds hU)
  exact ⟨Subtype.val '' V, hWo.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hV,
    hVc.image _ continuous_subtype_val.continuousOn, image_subset_iff.2 hVU⟩

/-- A connected component of the boundary of a `C¹` manifold is open in the boundary. -/
theorem connectedComponentIn_boundary_mem_nhdsWithin {x y : M}
    (hy : y ∈ connectedComponentIn (I.boundary M) x) :
    connectedComponentIn (I.boundary M) x ∈ 𝓝[I.boundary M] y := by
  have : LocallyConnectedSpace (I.boundary M) := locallyConnectedSpace_boundary
  have hyb : y ∈ I.boundary M := connectedComponentIn_subset _ _ hy
  rw [connectedComponentIn_eq hy, connectedComponentIn_eq_image hyb,
    ← map_nhds_subtype_val ⟨y, hyb⟩]
  exact Filter.image_mem_map (isOpen_connectedComponent.mem_nhds mem_connectedComponent)

end Manifold

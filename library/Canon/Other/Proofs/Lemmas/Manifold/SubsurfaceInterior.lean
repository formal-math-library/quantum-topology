import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Manifold.Topological
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Interior points of subsurfaces

By invariance of domain, an interior point of a subsurface of a boundaryless surface is an
interior point of it as a subset.
-/

noncomputable section

open Set Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

include I in
/-- A point of the manifold interior of a subset `S` of an `n`-manifold without boundary, for `S`
also of dimension `n`, has `S` as a neighbourhood. -/
theorem mem_nhds_of_mem_manifoldInterior (hn : Module.finrank ℝ E = n) {S : Set M} {x : S}
    (hx : x ∈ manifoldInterior n S) : S ∈ 𝓝 (x : M) := by
  obtain ⟨e, he⟩ := hx
  let c : OpenPartialHomeomorph M E := (chartAt H (x : M)).transHomeomorph I.toHomeomorph
  have hc : (x : M) ∈ c.source := mem_chart_source H (x : M)
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  let g : E → E := fun v => c (e.symm (L.symm v))
  let W : Set E :=
    L.symm ⁻¹' (e.target ∩ e.symm ⁻¹' ((Subtype.val : S → M) ⁻¹' c.source))
  have hW : IsOpen W :=
    (e.isOpen_inter_preimage_symm (c.open_source.preimage continuous_subtype_val)).preimage
      L.symm.continuous
  have hg : ContinuousOn g W := by
    refine c.continuousOn.comp ?_ fun v hv => hv.2
    exact continuous_subtype_val.comp_continuousOn
      (e.continuousOn_symm.comp L.symm.continuous.continuousOn fun v hv => hv.1)
  have hinj : InjOn g W := fun v hv w hw h =>
    L.symm.injective (e.symm.injOn hv.1 hw.1 (Subtype.ext (c.injOn hv.2 hw.2 h)))
  have hmem : L (e x) ∈ W := by simp [W, e.map_source he, e.left_inv he, hc]
  have hval : g (L (e x)) = c (x : M) := by simp [g, e.left_inv he]
  have hnhds : g '' W ∈ 𝓝 (c (x : M)) :=
    (isOpen_image_of_continuousOn_injOn hW hg hinj).mem_nhds ⟨_, hmem, hval⟩
  refine Filter.mem_of_superset
    (Filter.inter_mem (c.open_source.mem_nhds hc) ((c.continuousAt hc).preimage_mem_nhds hnhds))
    ?_
  rintro y ⟨hy, v, hv, hvy⟩
  have h : ((e.symm (L.symm v)) : M) = y := c.injOn hv.2 hy hvy
  exact h ▸ (e.symm (L.symm v)).2

end Canon

end

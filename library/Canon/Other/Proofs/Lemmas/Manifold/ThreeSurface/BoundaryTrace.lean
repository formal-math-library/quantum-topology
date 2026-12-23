import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# The trace of a surface on the boundary

A smooth two-sided surface contains no open part of the boundary of the manifold.

## Main results

* `Canon.IsSmoothTwoSidedSurface.inter_boundary_eq_empty`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S O : Set M}

/-- The trace of a smooth two-sided surface on the boundary has empty interior there. -/
theorem IsSmoothTwoSidedSurface.inter_boundary_eq_empty (hS : IsSmoothTwoSidedSurface S)
    (hO : IsOpen O) (h : O ∩ (𝓡∂ 3).boundary M ⊆ S) : O ∩ (𝓡∂ 3).boundary M = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨e, -, hxe, he⟩ := hS.exists_chart (h hx)
  set q : ℝ → EuclideanHalfSpace 3 := fun ε =>
    ⟨(e x).val + ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), by simpa using (e x).2⟩
  have hq : Continuous q := Continuous.subtype_mk (by fun_prop) _
  have hq0 : q 0 = e x := Subtype.ext (by simp [q])
  have hev : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), q ε ∈ e.target ∩ e.symm ⁻¹' O := by
    refine nhdsWithin_le_nhds (hq.continuousAt.preimage_mem_nhds ?_)
    rw [hq0]
    exact inter_mem (e.open_target.mem_nhds (e.map_source hxe))
      ((e.symm.continuousAt (e.map_source hxe)).preimage_mem_nhds
        (hO.mem_nhds (by rw [e.left_inv hxe]; exact hx.1)))
  obtain ⟨ε, ⟨hεt, hεO⟩, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  have hys : e.symm (q ε) ∈ e.source := e.map_target hεt
  have hyb : e.symm (q ε) ∈ (𝓡∂ 3).boundary M := by
    rw [mem_boundary_iff_chart_zero e hys, e.right_inv hεt]
    simpa [q] using (mem_boundary_iff_chart_zero e hxe).1 hx.2
  have h2 := (he _ hys).1 (h ⟨hεO, hyb⟩)
  rw [e.right_inv hεt] at h2
  exact hε (by simpa [q, (he x hxe).1 (h hx)] using h2)

end Canon

end

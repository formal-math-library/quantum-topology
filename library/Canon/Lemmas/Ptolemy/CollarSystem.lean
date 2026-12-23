/-
The lifted tetrahedra of a decorated triangulation in the cusp cover of a collar.
-/
import Canon.Lemmas.Ptolemy.CuspBalls
import Canon.Lemmas.Ptolemy.TupleCells

/-!
# Decorated tetrahedra in the cusp cover

The balls of a collar satisfy what is needed to lift the tetrahedra of a decorated triangulation
to cells of tuples of cosets in the cover completed at the cusps.

Route: the collar instance of the cells of a decorated triangulation.

## Main results

* `Ptolemy.Collar.isCollarSystem`: the balls of a collar.
-/

noncomputable section

open Set Filter Topology CuspChains TetrahedralGluing
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}

/-- The balls of a collar are a collar system. -/
theorem Collar.isCollarSystem (k : Collar M) :
    IsCollarSystem (k.ballSystem x₀) Subtype.val cuspCone where
  isEmbedding := IsEmbedding.subtypeVal
  range_eq := Subtype.range_coe_subtype
  map_smul _ _ := rfl
  cone_mem c := by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    exact ⟨w.1.proj, w.2, (cuspCone_mk w).symm⟩
  cone_smul := cuspCone_smul
  exists_ball := by
    rintro _ ⟨y, hy, rfl⟩
    exact k.eventually_exists_mem_ball hy
  deep_le_nhd _ := le_rfl
  neBot c := forall_mem_nonempty_iff_neBot.1 fun U hU => by
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 (mem_inf_principal.1 hU)
    obtain ⟨D, -, -, ⟨z, hz⟩, hDball, hDW⟩ := k.exists_deep c hW
    exact ⟨z, hWU (show z ∈ collapsePoint Subtype.val ⁻¹' W from hDW z hz) (hDball hz)⟩
  exists_deep c W hW := by
    obtain ⟨D, hD, hDc, -, -, hDW⟩ := k.exists_deep c hW
    exact ⟨D, hD, hDc, hDW⟩

/-- A point over the boundary is beside the ball of its cusp. -/
theorem Collar.eventually_mem_ball (k : Collar M) (w : UniversalCover M x₀)
    (hw : w.proj ∈ (𝓡∂ 3).boundary M) :
    ∀ᶠ z in comap (Subtype.val : CuspCover x₀ → UniversalCover M x₀) (𝓝 w),
      z ∈ (k.ballSystem x₀).ball (ConnectedComponents.mk ⟨w, hw⟩) := by
  have := locallyPathConnectedSpace_coverBoundary (x₀ := x₀)
  have hW : IsOpen (connectedComponent
      (⟨w, hw⟩ : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) ×ˢ
      {t : unitInterval | (t : ℝ) < 1}) :=
    isOpen_connectedComponent.prod (isOpen_lt continuous_subtype_val continuous_const)
  filter_upwards [preimage_mem_comap ((k.isOpen_lift_image hW fun q hq => hq.2).mem_nhds
    ⟨(⟨w, hw⟩, 0), ⟨mem_connectedComponent, by simp⟩, k.lift_zero _⟩)]
  rintro z ⟨q, ⟨hq, ht⟩, hz⟩
  exact ⟨q, ConnectedComponents.coe_eq_coe'.2 hq, ht, hz⟩

end Ptolemy

end

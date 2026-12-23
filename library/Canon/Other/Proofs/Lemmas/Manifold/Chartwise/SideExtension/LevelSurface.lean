import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndSlab
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.SideExtension.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# The edge of a side as a surface

A compact regular zero level in a boundaryless three-manifold is a topological surface without
boundary.

## Main results

* `Canon.Chartwise.isTopologicalManifoldWithBoundary_zeros`,
  `Canon.Chartwise.manifoldBoundary_zeros_eq_empty`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}

/-- A closed regular level is, over half-space, a smooth two-sided surface. -/
private theorem isSmoothTwoSidedSurface_zeros (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    letI := spaceHalfCharts N
    haveI := isManifold_spaceHalfCharts N
    IsSmoothTwoSidedSurface {x | h x = 0} := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  refine ⟨isClosed_singleton.preimage hh.continuous, univ, h, isOpen_univ,
    contMDiffOn_spaceHalfCharts hh.contMDiffOn, (inter_eq_right.2 (subset_univ _)).symm,
    fun x hx => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hreg x hx (ContinuousLinearMap.ext hall)
  exact ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
    fun h0 => hv ((mfderiv_spaceHalfCharts_apply isOpen_univ hh.contMDiffOn (mem_univ x) v).trans
      h0)⟩

/-- A compact regular level is a topological surface. -/
theorem isTopologicalManifoldWithBoundary_zeros [T2Space N]
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) (hS : IsCompact {x | h x = 0}) :
    IsTopologicalManifoldWithBoundary 2 {x | h x = 0} := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have := isCompact_iff_compactSpace.1 hS
  choose c hc _ using (isSmoothTwoSidedSurface_zeros hh hreg).exists_surfaceChart
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => (c x).source)
    (fun x => (c x).open_source) fun x _ => mem_iUnion.2 ⟨x, hc x⟩
  refine ⟨inferInstance, ?_, fun x => ⟨c x, hc x⟩⟩
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have : ∀ i : t, SecondCountableTopology (c i).source := fun i =>
    (c i).toHomeomorphSourceTarget.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : t => (c i).source) (fun i => (c i).open_source) (eq_univ_of_forall fun x => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩)

/-- A regular level has no boundary points. -/
theorem manifoldBoundary_zeros_eq_empty (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) :
    manifoldBoundary 2 {x | h x = 0} = ∅ := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  refine eq_empty_of_forall_notMem fun x hx => ?_
  rw [(isSmoothTwoSidedSurface_zeros hh hreg).mem_boundary_iff, manifoldBoundary_eq_boundary,
    boundary_halfSpaceChartedSpace] at hx
  exact hx

end Canon.Chartwise

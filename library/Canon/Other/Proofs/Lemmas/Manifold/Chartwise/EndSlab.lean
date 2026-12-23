import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.HalfSpace.Atlas
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Model
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood

/-!
# The zeros of an end level as a surface

A manifold without boundary is charted over half-space by an atlas to which the identity is a
local diffeomorphism. In it the zeros of an end level are a smooth two-sided surface, so they
have a slab on which the level is a multiple of the height.

## Main results

* `Canon.IsEndLevel.isSmoothTwoSidedSurface_endZeros`: the surface.
* `Canon.IsEndLevel.exists_slab`: the slab.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

variable (N) in
/-- The charts over half-space of a 3-manifold with charts in space. -/
@[reducible]
def spaceHalfCharts : ChartedSpace (EuclideanHalfSpace 3) N :=
  halfSpaceChartedSpace (𝓡 3) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))) N

variable (N) in
/-- They are smooth. -/
theorem isManifold_spaceHalfCharts [IsManifold (𝓡 3) ∞ N] :
    letI := spaceHalfCharts N
    IsManifold (𝓡∂ 3) ∞ N :=
  isManifold_halfSpaceChartedSpace _ _

variable (N) in
/-- The identity is a local diffeomorphism to the charts over half-space. -/
theorem isLocalDiffeomorph_id_spaceHalfCharts :
    letI := spaceHalfCharts N
    IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ (id : N → N) := by
  let := spaceHalfCharts N
  let D : Diffeomorph (𝓡 3) (𝓡∂ 3) N N ∞ :=
    { toEquiv := Equiv.refl N
      contMDiff_toFun := contMDiff_id_to_halfSpace _ _
      contMDiff_invFun := contMDiff_id_of_halfSpace _ _ }
  exact D.isLocalDiffeomorph

/-- A function smooth in the charts in space is smooth in those over half-space. -/
theorem contMDiffOn_spaceHalfCharts {f : N → ℝ} {U : Set N}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U) :
    letI := spaceHalfCharts N
    ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U :=
  letI := spaceHalfCharts N
  hf.comp (contMDiff_id_of_halfSpace _ _).contMDiffOn fun _ h => h

/-- The differential over half-space takes, on the image of a vector, the value in space. -/
theorem mfderiv_spaceHalfCharts_apply {f : N → ℝ} {U : Set N} (hU : IsOpen U)
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U) {x : N} (hx : x ∈ U)
    (v : EuclideanSpace ℝ (Fin 3)) :
    letI := spaceHalfCharts N
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v : ℝ) =
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x ((isLocalDiffeomorph_id_spaceHalfCharts N
        ).mfderivToContinuousLinearEquiv (by simp) x v) := by
  let := spaceHalfCharts N
  exact (isLocalDiffeomorph_id_spaceHalfCharts N).mfderiv_comp_eq
    (((contMDiffOn_spaceHalfCharts hf).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)) v

variable {Sig : Type*} [TopologicalSpace Sig] [CompactSpace Sig] {e : Sig × ℝ → N} {H : N → ℝ}
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

omit [CompactSpace Sig] [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The differential of an end level over half-space vanishes at none of its zeros. -/
theorem IsEndLevel.exists_mfderiv_spaceHalfCharts (he : IsOpenEmbedding e) (h : IsEndLevel e H) :
    letI := spaceHalfCharts N
    ∀ x ∈ endZeros e H, ∃ v : EuclideanSpace ℝ (Fin 3),
      (x ∈ (𝓡∂ 3).boundary N → v 0 = 0) ∧ mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := by
  let := spaceHalfCharts N
  intro x hx
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x v ≠ (0 : ℝ) := by
    by_contra! hall
    exact h.regular x hx.1 hx.2 (ContinuousLinearMap.ext hall)
  exact ⟨_, fun hb => absurd hb (by simp [boundary_halfSpaceChartedSpace (𝓡 3)
      (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))]),
    fun h0 => hv ((mfderiv_spaceHalfCharts_apply he.isOpen_range h.smooth hx.1 v).trans h0)⟩

omit [SigmaCompactSpace N] in
/-- The zeros of an end level are a smooth two-sided surface. -/
theorem IsEndLevel.isSmoothTwoSidedSurface_endZeros (he : IsOpenEmbedding e)
    (h : IsEndLevel e H) :
    letI := spaceHalfCharts N
    haveI := isManifold_spaceHalfCharts N
    IsSmoothTwoSidedSurface (endZeros e H) := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  exact ⟨(h.isCompact_endZeros he).isClosed, range e, H, he.isOpen_range,
    contMDiffOn_spaceHalfCharts h.smooth, rfl, h.exists_mfderiv_spaceHalfCharts he⟩

/-- The zeros of an end level have a slab in the image on which the level is a positive multiple
of the height. -/
theorem IsEndLevel.exists_slab (he : IsOpenEmbedding e) (h : IsEndLevel e H) :
    ∃ (ε : ℝ) (c : endZeros e H × Ioo (-1 : ℝ) 1 → N), 0 < ε ∧ IsOpenEmbedding c ∧
      range c ⊆ range e ∧ (∀ s t, H (c (s, t)) = ε * t) ∧ ∀ s, c (s, ⟨0, by simp⟩) = s := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  obtain ⟨ε, r, c, hε, hc, hcU, -, -, hrc, hmid, -⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood_of_isCompact (h.isCompact_endZeros he)
      he.isOpen_range (contMDiffOn_spaceHalfCharts h.smooth) rfl
      (h.exists_mfderiv_spaceHalfCharts he)
  exact ⟨ε, c, hε, hc, hcU, fun s t => (hrc s t).2, hmid⟩

/-- The zeros of an end level are a topological surface without boundary. -/
theorem IsEndLevel.isTopologicalManifoldWithBoundary_endZeros (he : IsOpenEmbedding e)
    (h : IsEndLevel e H) : IsTopologicalManifoldWithBoundary 2 (endZeros e H) := by
  let := spaceHalfCharts N
  have := isManifold_spaceHalfCharts N
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  exact (h.isSmoothTwoSidedSurface_endZeros he).isTopologicalManifoldWithBoundary

end Canon

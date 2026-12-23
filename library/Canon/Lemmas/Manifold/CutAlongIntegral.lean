/-
The integral over a manifold and over the manifold cut along a hypersurface.
-/
import Canon.Lemmas.Manifold.Integral.PullbackInterior
import Canon.Manifold.CutAlong

/-!
# Integrals and cutting

Cutting a compact oriented manifold along a hypersurface does not change the integrals of forms.

## Main results

* `Manifold.IsCutAlong.integral_pullback`
-/

open Set Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.IsCutAlong

variable {n : ℕ} [NeZero n]
  {EY HY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (𝓡∂ n) ∞ M] [CompactSpace M] [T2Space M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace n) M']
  [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [T2Space M']
  {e : Y → M} {π : M' → M} {jp jm : Y → M'}

/-- The integral of a smooth form over a manifold is that of its pull-back over the cut manifold,
when the gluing map preserves the orientations on the interior. -/
theorem integral_pullback (h : IsCutAlong (𝓡∂ n) (𝓡∂ n) J e π jp jm)
    {o' : Orientation (𝓡∂ n) M'} {o : Orientation (𝓡∂ n) M}
    (hpres : ∀ x ∈ (𝓡∂ n).interior M', o'.PreservesAt o π x) {k : ℕ}
    {α : (y : M) → TangentSpace (𝓡∂ n) y [⋀^Fin k]→L[ℝ] ℝ} (hα : IsSmoothForm (𝓡∂ n) α) :
    integral (𝓡∂ n) o' (pullback (𝓡∂ n) (𝓡∂ n) π α) = integral (𝓡∂ n) o α := by
  obtain ⟨-, -, -, -, -, ⟨hπ, -, hsurj, -⟩, ⟨hpp, hpm, hpre, hinj⟩, hbd⟩ := h
  have hsub : π ⁻¹' range e ⊆ (𝓡∂ n).boundary M' := fun x hx =>
    hbd ▸ Or.inr (hpre ▸ hx)
  have hinj' : InjOn π ((𝓡∂ n).interior M') := fun x hx y hy hxy =>
    hinj (fun hc => ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (hsub hc))
      (fun hc => ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint y).1 hy (hsub hc)) hxy
  refine integral_pullback_of_injOn_interior hπ hsurj hinj' ?_ ?_ hpres hα
  · rintro x hx ⟨x', hx', heq⟩
    have hxb : x ∉ (𝓡∂ n).boundary M' :=
      ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
    refine hxb ?_
    rw [hbd] at hx' ⊢
    rcases hx' with hx' | hx'
    · exact Or.inl (show π x ∈ (𝓡∂ n).boundary M from heq ▸ hx')
    · have hxe : π x ∈ range e := heq ▸ (Set.ext_iff.1 hpre x').2 hx'
      exact Or.inr ((Set.ext_iff.1 hpre x).1 hxe)
  · intro y hy
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, hbd ▸ Or.inl hy, rfl⟩

end Manifold.IsCutAlong

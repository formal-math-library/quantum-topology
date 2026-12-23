/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.PreservesId
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Canon.RibbonGraph.Surface.Oriented

/-!
# The orientation of an oriented atlas

The oriented surface of an oriented atlas, `RibbonGraphB.orientedSurface`, carries the orientation
that reads, in the preferred chart at each point, as the standard orientation of the plane.  Here
this is shown to be the one orientation for which all the charts of the atlas preserve orientation.

## Main results

* `RibbonGraphB.eq_orientation_orientedSurface_iff`: an orientation of the surface is that of
  `RibbonGraphB.orientedSurface` exactly if every chart preserves orientation.
-/

open Manifold
open scoped ContDiff

universe u v

namespace Manifold.Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Two orientations that a map carries at a point to one orientation agree at this point. -/
theorem PreservesAt.toFun_eq_toFun {o₁ o₂ : Orientation I M} {o' : Orientation I' M'} {f : M → M'}
    {x : M} (h₁ : o₁.PreservesAt o' f x) (h₂ : o₂.PreservesAt o' f x) :
    o₁.toFun x = o₂.toFun x := by
  obtain ⟨A, hA, h₁⟩ := h₁
  obtain ⟨B, hB, h₂⟩ := h₂
  obtain rfl : A = B := LinearEquiv.ext fun v => (hA v).trans (hB v).symm
  exact (_root_.Orientation.map _ A).injective
    ((_root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)).injective (h₁.trans h₂.symm))

end Manifold.Orientation

namespace RibbonGraphB

variable (M : Type v) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
  [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- Every chart of an oriented atlas preserves orientation, from the oriented surface of the atlas
to the Euclidean plane. -/
theorem preservesAt_chart_orientedSurface {e : OpenPartialHomeomorph M (ℝ × ℝ)}
    (he : e ∈ atlas (ℝ × ℝ) M) {x : orientedSurface.{u} M}
    (hx : ULift.down (α := M) x ∈ e.source) :
    (orientedSurface.{u} M).orientation.PreservesAt (Orientation.euclidean 2)
      (fun y : orientedSurface.{u} M => planeEquiv (e (ULift.down (α := M) y))) x := by
  let _ := liftChartedSpace.{u} M
  have := isManifold_lift.{u} M ∞
  have := isOrientedAtlas_lift.{u} M
  have : IsManifold 𝓘(ℝ, ℝ × ℝ) 1 (ULift.{u} M) := IsManifold.of_le (n := ∞) (by simp)
  have he' : Homeomorph.ulift.{u}.toOpenPartialHomeomorph ≫ₕ e ∈ (liftChartedSpace.{u} M).atlas :=
    ⟨e, he, rfl⟩
  exact preservesAt_chart_of_isOrientedAtlas planeEquiv he' (x := x) ⟨Set.mem_univ _, hx⟩ rfl

/-- **The orientation of an oriented atlas**: an orientation of the oriented surface of `M` is the
one that this surface carries exactly if every chart of `M` preserves orientation, from the surface
to the Euclidean plane with its standard orientation. -/
theorem eq_orientation_orientedSurface_iff
    (o : Orientation (orientedSurface.{u} M).corners (orientedSurface.{u} M)) :
    o = (orientedSurface.{u} M).orientation ↔
      ∀ e ∈ atlas (ℝ × ℝ) M, ∀ x : orientedSurface.{u} M, ULift.down (α := M) x ∈ e.source →
        o.PreservesAt (Orientation.euclidean 2)
          (fun y : orientedSurface.{u} M => planeEquiv (e (ULift.down (α := M) y))) x := by
  constructor
  · rintro rfl e he x hx
    exact preservesAt_chart_orientedSurface M he hx
  · intro h
    refine Orientation.ext fun x => ?_
    have hx := mem_chart_source (ℝ × ℝ) (ULift.down (α := M) x)
    exact (h _ (chart_mem_atlas _ _) x hx).toFun_eq_toFun
      (preservesAt_chart_orientedSurface M (chart_mem_atlas _ _) hx)

end RibbonGraphB

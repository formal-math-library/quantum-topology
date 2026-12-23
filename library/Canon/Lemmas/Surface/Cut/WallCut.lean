/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.Cut.Wall
import Canon.Lemmas.Skein.Cut.GluingMaps
import Canon.Lemmas.Skein.Cut.WallCut

/-!
# A self-gluing of smooth triangulated surfaces cuts along a wall curve

Let `G` be a self-gluing of triangulated surfaces over the half-plane, from `(S₁, lam₁)` to
`(S, lam)`, whose quotient map is smooth and carries the orientation of `S₁` to that of `S`,
and let `lam` be smooth.  Then the quotient map cuts the oriented surface `S` along the glued
edge into `S₁`, in the sense of `Skein.IsWallCut`: it is a cut map whose wall is the glued edge
(`Surface.IdealTriangulation.SelfGluing.isCutMap`), and the glued edge, an interior edge of the
smooth triangulation `lam`, is a wall curve
(`Surface.IdealTriangulation.IsSmooth.isWallCurve_edgeSet`).

## Main statements

* `Manifold.Orientation.Preserves.injective_mfderiv`: the differentials of an orientation
  preserving map are injective.
* `Surface.IdealTriangulation.SelfGluing.isWallCut`: a smooth orientation preserving self-gluing
  onto a smoothly triangulated surface cuts it along the glued edge.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v w

/-- The differential of an orientation preserving map is injective at every point. -/
theorem Manifold.Orientation.Preserves.injective_mfderiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    [IsManifold I' 1 M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {f : M → M'} (h : o.Preserves o' f) (x : M) : Function.Injective (mfderiv I I' f x) := by
  obtain ⟨A, hA, -⟩ := h x
  intro v w hvw
  exact A.injective (by rw [hA v, hA w, hvw])

namespace Surface

namespace IdealTriangulation

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type w}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}

/-- **A self-gluing is a cut along a wall curve.**  The quotient map of a self-gluing of
triangulated surfaces onto a smoothly triangulated surface, if it is smooth and preserves the
orientations, cuts the glued surface along the glued edge. -/
theorem SelfGluing.isWallCut (G : SelfGluing lam₁ lam) (h : lam.IsSmooth (𝓡∂ 2) o)
    (hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG : o₁.Preserves o G.map) :
    Skein.IsWallCut o₁ o G.map (lam.edgeSet (G.edgeMap G.edge₁)) :=
  ⟨G.isCutMap hsm hG.injective_mfderiv, h.isWallCurve_edgeSet G.not_isBoundaryEdge_glued, hG⟩

end IdealTriangulation

end Surface

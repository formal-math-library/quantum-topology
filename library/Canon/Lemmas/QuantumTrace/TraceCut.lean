/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.TraceUnique
import Canon.Lemmas.Skein.Cut.Gluing
import Canon.Lemmas.Skein.Wall.TransverseIsotopic
import Canon.Lemmas.Surface.Cut.WallCut
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Stated tangles of a glued surface can be cut open, up to isotopy

Let `G` be a self-gluing of triangulated surfaces over the half-plane whose quotient map is
smooth and carries the orientation of the surface before the gluing to that of the glued surface
`S`, and let the triangulation of `S` be smooth.  The glued edge is a wall curve of `S`
(`Surface.IdealTriangulation.SelfGluing.isWallCut`), every stated tangle of `S` is isotopic to
one transverse to it (`Skein.StatedTangle.exists_isotopicB_isWallTransverse`), and a transverse
stated tangle is cut along the edge into a stated tangle of the surface before the gluing
(`Surface.IdealTriangulation.SelfGluing.exists_isSelfGluing`).

So two quantum traces which agree before a self-gluing agree after it.

## Main statements

* `Surface.IdealTriangulation.SelfGluing.exists_isotopicB_isSelfGluing`: every stated tangle of
  the glued surface is isotopic to one that is cut into a stated tangle of the surface before the
  gluing.
* `Skein.IsQuantumTrace.eq_of_selfGluing_of_isSmooth`: agreement of two quantum traces passes
  through a smooth self-gluing.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Surface

namespace IdealTriangulation

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t}
  {lam₁ : IdealTriangulation S₁ F₁ E₁} {lam : IdealTriangulation S F E}

/-- **Cutting a stated tangle open, up to isotopy.**  For a smooth orientation preserving
self-gluing of triangulated surfaces onto a smoothly triangulated surface, every stated tangle
of the glued surface is isotopic to a stated tangle which is cut along the glued edge into a
stated tangle of the surface before the gluing. -/
theorem SelfGluing.exists_isotopicB_isSelfGluing (G : SelfGluing lam₁ lam)
    (h : lam.IsSmooth (𝓡∂ 2) o) (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map)
    (hG' : o₁.Preserves o G.map) (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) :
    ∃ (K' : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (K₁ : Skein.StatedSurfaceTangle (𝓡∂ 2) S₁),
      K.IsotopicB K' ∧ Skein.StatedTangle.IsSelfGluing G.map K' K₁ := by
  have := lam.t2Space
  obtain ⟨K', hKK', hK'⟩ := Skein.StatedTangle.exists_isotopicB_isWallTransverse (by simp) o
    (G.isWallCut h hG hG').isWallCurve K
  obtain ⟨K₁, hK₁⟩ := G.exists_isSelfGluing hG hG'.injective_mfderiv
    ((Skein.StatedTangle.isWallTransverse_iff (lam.isConnected_edgeSet _).isPreconnected K').1 hK')
  exact ⟨K', K₁, hKK', hK₁⟩

end IdealTriangulation

end Surface

namespace Skein

namespace IsQuantumTrace

variable {R : Type*} [CommRing R] {w : Rˣ}
  {Tr Tr' : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o R (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[R] ↥(ChekhovFock.balanced w lam.side))}
  {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {F₁ F : Type v} {E₁ E : Type t} [Fintype F₁] [Fintype F]
  {lam₁ : Surface.IdealTriangulation S₁ F₁ E₁} {lam : Surface.IdealTriangulation S F E}

/-- **Agreement of two quantum traces passes through a smooth self-gluing**: two quantum traces
which agree on a smoothly triangulated surface agree on every smoothly triangulated surface
glued from it along two boundary edges by a smooth orientation preserving map. -/
theorem eq_of_selfGluing_of_isSmooth (hTr : IsQuantumTrace w Tr) (hTr' : IsQuantumTrace w Tr')
    (h₁ : lam₁.IsSmooth (𝓡∂ 2) o₁) (h : lam.IsSmooth (𝓡∂ 2) o)
    (G : Surface.IdealTriangulation.SelfGluing lam₁ lam)
    (hG : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ G.map) (hG' : o₁.Preserves o G.map)
    (heq : Tr S₁ o₁ F₁ E₁ lam₁ h₁ = Tr' S₁ o₁ F₁ E₁ lam₁ h₁) :
    Tr S o F E lam h = Tr' S o F E lam h :=
  eq_of_selfGluing hTr hTr' h₁ h G hG hG' (G.exists_isotopicB_isSelfGluing h hG hG') heq

end IsQuantumTrace

end Skein

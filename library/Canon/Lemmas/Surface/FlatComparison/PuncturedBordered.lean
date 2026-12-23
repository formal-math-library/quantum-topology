/-
A surface with a finite smooth ideal triangulation is a punctured bordered surface.
-/
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.IdealRealization.PuncturedBorderedBoundary
import Canon.Lemmas.Surface.PuncturedBorderedTransfer

/-!
# Smoothly triangulated surfaces are punctured bordered surfaces

A smooth oriented surface `S` with a smooth ideal triangulation `lam` with at least one face
(the faces of an ideal triangulation are finite in number) is a punctured bordered surface.  Indeed `S` is diffeomorphic, by an
orientation-preserving diffeomorphism, to the glued space of the triangles of `lam`
(`Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_idealRealization`), the glued space is
a punctured bordered surface (`Surface.IdealRealization.isPuncturedBordered_of_sideLeTwo`), and
punctured bordered surfaces are invariant under such diffeomorphisms
(`Surface.IsPuncturedBordered.of_diffeomorph`).

## Main statements

* `Surface.IdealTriangulation.IsSmooth.isPuncturedBordered`: the surface of a smooth ideal
  triangulation with at least one face is a punctured bordered surface.
-/

open scoped Manifold ContDiff

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : IdealTriangulation S F E}

/-- **Smoothly triangulated surfaces are punctured bordered surfaces.**  A smooth oriented
surface with a smooth ideal triangulation which has at least one face is a punctured bordered
surface: a compact oriented surface with boundary minus finitely many points, at least one on
each boundary component. -/
theorem IsSmooth.isPuncturedBordered [Nonempty F] (h : lam.IsSmooth (𝓡∂ 2) o) :
    IsPuncturedBordered o := by
  have : Finite F := lam.finite_faces
  have : Fact (SideLeTwo lam.side) := ⟨lam.side_le_two⟩
  obtain ⟨Θ, hΘ⟩ := h.exists_diffeomorph_idealRealization
  exact (IdealRealization.isPuncturedBordered_of_sideLeTwo (side := lam.side)).of_diffeomorph Θ hΘ

end IdealTriangulation

end Surface

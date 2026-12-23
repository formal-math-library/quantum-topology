/-
The boundary of a signed listed manifold is a signed surface.
-/
import Canon.Lemmas.TopManifold.Basic
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.ClassChain
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceProblem

/-!
# The boundary of a signed listed manifold as a signed surface

The sides of a listed manifold, with signs of the tetrahedra whose chain takes every side once,
are a signed surface; in particular those of a piece.

## Main results

* `LowDimensionalTopology.BoundarySign.isSignedSurface_sideList`.
* `LowDimensionalTopology.IsPiece.isSignedSurface`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace IsTetrahedronList)
open NormalSurfaces (tetraList)

namespace LowDimensionalTopology.BoundarySign

/-- **The sides of a signed listed manifold are a signed surface.** -/
theorem isSignedSurface_sideList {c : ℕ × List (List ℕ)} {s : List Bool}
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (hb : boundsTest (tetraList c) s (sideList c) = true)
    (hcoeff : ∀ u ∈ sideList c, faceCoeff (signedFaces (tetraList c) s) u = 1 ∨
      faceCoeff (signedFaces (tetraList c) s) u = -1) :
    IsSignedSurface c.1 (tetraList c) s (sideList c) where
  sorted u hu := by
    obtain ⟨a, b, e, ⟨ha, hb, he⟩, hside, rfl⟩ := mem_sideList.1 hu
    simp only [NormalSurfaces.Haken.isSide, Bool.and_eq_true, decide_eq_true_eq] at hside
    exact ⟨by simp; omega, rfl, fun w hw => by simp at hw; omega⟩
  bounds := hb
  coeff := hcoeff
  chart x := by
    let f : TopManifold.boundary 3 (tetrahedraSpace c) → Fin (c.1 + 1) → ℝ := fun p => (p.1 : _)
    have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
    have hr : Set.range f = tetrahedraSpace (c.1, sideList c) := by
      rw [tetrahedraSpace_sideList hM]
      exact (Set.range_comp _ _).trans (congrArg _ Subtype.range_coe)
    let g := hf.toHomeomorph.trans (Homeomorph.setCongr hr)
    obtain ⟨e, he⟩ := TopManifold.exists_chart_boundary (n := 2) (g.symm x)
    exact ⟨g.symm.toOpenPartialHomeomorph.trans e, by simpa using he⟩

end LowDimensionalTopology.BoundarySign

namespace LowDimensionalTopology

/-- The boundary of a piece is a signed surface. -/
theorem IsPiece.isSignedSurface {x : PieceInput} (hx : IsPiece x) :
    BoundarySign.IsSignedSurface x.1.1 (tetraList x.1) x.2.1 (sideList x.1) :=
  BoundarySign.isSignedSurface_sideList hx.isHaken.2.2.1 hx.bounds hx.side_coeff

end LowDimensionalTopology

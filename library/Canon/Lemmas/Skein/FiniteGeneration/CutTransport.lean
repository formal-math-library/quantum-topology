/-
Transport of the pieces of a cut system along maps of surfaces.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutPieceMap
import Canon.Lemmas.Skein.FiniteGeneration.PlaneChart
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Transport of the pieces of a cut system

A piece of a cut system of a surface `F` is carried along an injective map which is a local
diffeomorphism at the points of its charts (`Skein.CutPiece.map`).  Every point outside the image
of the map is a vertex of the transported piece: no edge of the piece passes through it.

## Main results

* `Skein.CutPiece.isVertex_map_of_notMem_range`: the points outside the image of the map are
  vertices of a transported piece.
-/

open scoped Manifold ContDiff
open Set Function

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {F' : Type*} [TopologicalSpace F'] [ChartedSpace H' F']

namespace CutPiece

variable (P : CutPiece I F) (j : F → F') (hj : Injective j)
  (hcell : ∀ i p, IsLocalDiffeomorphAt I I' ∞ j (P.cell i p))
  (hedge : ∀ a p, IsLocalDiffeomorphAt I I' ∞ j (P.edge a p))

/-- A point outside the image of the map is a vertex of a transported piece. -/
theorem isVertex_map_of_notMem_range {z : F'} (hz : z ∉ range j) :
    (P.map j hj hcell hedge).IsVertex z :=
  fun a x _ hxz => absurd ⟨P.edge a (x, 0), hxz⟩ hz

end CutPiece

end Skein

/-
Pieces of cut systems and the collars: compact edges, parts of a collar through its band.
-/
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Skein.FiniteGeneration.CollarBand

/-!
# Compact edges and the parts of a collar

Two facts which are used whenever pieces of cut systems are put together in a bordism: an edge
which is not a ray is compact, and the parts of a collar are images of the band of the collar.

## Main results

* `Skein.CutPiece.isCompact_edgeSet`: an edge which is not a ray is compact.
* `BordismB.image_collarBand`: the part of a collar over a set of levels, through the band.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein.CutPiece

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  (P : CutPiece I F)

/-- The charts around the edges of a piece are continuous. -/
theorem continuous_edge (a : P.Edge) : Continuous (P.edge a) :=
  (P.isPlaneChart_edge a).2.contMDiff.continuous

/-- An edge of a piece which is not a ray is compact. -/
theorem isCompact_edgeSet {a : P.Edge} (h : P.ray a = false) : IsCompact (P.edgeSet a) := by
  unfold edgeSet dom
  rw [h, edgeDom_false]
  exact (isCompact_Icc.prod isCompact_singleton).image (P.continuous_edge a)

end Skein.CutPiece

namespace BordismB

open Manifold

section Collar

/-- A point of a collar, through the band: the level is the depth of the point. -/
theorem collarBand_coord {X L : Type*} (collar : EuclideanHalfSpace 1 × L → X)
    (p : EuclideanHalfSpace 1 × L) : collarBand collar (p.1.1 0, p.2) = collar p := by
  change collar (halfLineMk (halfLineCoord p.1), p.2) = collar p
  rw [halfLineMk_coord]

/-- The part of a collar over a set `S` of nonnegative levels and a set `T` of points of the end,
as an image of the band. -/
theorem image_collarBand {X L : Type*} (collar : EuclideanHalfSpace 1 × L → X) {S : Set ℝ}
    (hS : S ⊆ Ici 0) (T : Set L) :
    collarBand collar '' (S ×ˢ T) = collar '' {p | p.1.1 0 ∈ S ∧ p.2 ∈ T} := by
  ext z
  constructor
  · rintro ⟨⟨s, y⟩, ⟨hs, hy⟩, rfl⟩
    refine ⟨(halfLineMk s, y), ⟨?_, hy⟩, rfl⟩
    change halfLineCoord (halfLineMk s) ∈ S
    rwa [halfLineCoord_mk_of_nonneg (hS hs)]
  · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    exact ⟨(p.1.1 0, p.2), ⟨hp, hp'⟩, collarBand_coord collar p⟩

end Collar

end BordismB

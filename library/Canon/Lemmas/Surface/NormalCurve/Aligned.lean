/-
Normal multicurves of an ideal triangulation: aligned cut closed curves.
-/
import Canon.Lemmas.Surface.NormalCurve.SideRank

/-!
# Aligned cut closed curves

Vocabulary for the uniqueness of the normal position of a multicurve with given numbers of
points on the edges (Bonahon–Wong, *Quantum traces*, Proposition 29).  A closed curve of one
normal multicurve and a closed curve of another one are aligned when they run through the same
faces, entering and leaving them through the same sides, at points of the same ranks among the
points of their multicurves.

## Main definitions

* `Surface.IdealTriangulation.IsAligned lam C C' γ δ m t t' f a b y y'`: the cut closed curves
  `γ` and `δ` have cut structures with the same number of pieces, faces and sides, and the ends
  of corresponding pieces have the same rank, the one in `C`, the other in `C'`.
-/

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The cut closed curves `γ`, a part of the subset `C`, and `δ`, a part of the subset `C'`,
are *aligned*: they have cut structures with the same number of pieces, the same faces and the
same sides, and the starting points of corresponding pieces have the same rank on their side,
the one among the points of `C`, the other among the points of `C'`; likewise the end points. -/
structure IsAligned (lam : IdealTriangulation S F E) (C C' : Set S) (γ δ : ℝ → S) (m : ℕ)
    (t t' : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y y' : ℤ → ℝ → Fin 3 → ℝ) : Prop where
  left : lam.IsCutStructure γ m t f a b y
  right : lam.IsCutStructure δ m t' f a b y'
  sideRank_start : ∀ j, lam.sideRank C' (f j) (a j) (y' j (t' j) (a j + 1)) =
    lam.sideRank C (f j) (a j) (y j (t j) (a j + 1))
  sideRank_stop : ∀ j, lam.sideRank C' (f j) (b j) (y' j (t' (j + 1)) (b j + 1)) =
    lam.sideRank C (f j) (b j) (y j (t (j + 1)) (b j + 1))

end IdealTriangulation

end Surface

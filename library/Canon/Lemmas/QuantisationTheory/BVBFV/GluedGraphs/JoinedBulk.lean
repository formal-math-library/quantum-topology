/-
The two parts of a glued manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.GluedPieces

/-!
# The two parts of a glued manifold

The vertices of a joined graph lie inside one piece or the other, its boundary points in the
boundary of one piece or the other.

## Main definitions

* `QuantisationTheory.BVBFV.joinedBulk`, `QuantisationTheory.BVBFV.joinedBdry`: the two parts.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)

/-- The interiors of the pieces in the glued manifold. -/
def joinedBulk (b : Bool) : Set P.M :=
  bif b then Gl.fold '' (Sum.inr '' (𝓡∂ (n + 1)).interior P₂.M)
  else Gl.fold '' (Sum.inl '' (𝓡∂ (n + 1)).interior P₁.M)

/-- The parts of the glued boundary in the boundaries of the pieces. -/
def joinedBdry (b : Bool) : Set P.N :=
  Gl.outer ⁻¹' (bif b then range Sum.inr else range Sum.inl)

/-- No point inside a piece lies in both parts. -/
theorem disjoint_joinedBulk : Disjoint (joinedBulk Gl false) (joinedBulk Gl true) := by
  rw [disjoint_left]
  rintro p ⟨z, ⟨x, hx, rfl⟩, rfl⟩ ⟨z', ⟨y, hy, rfl⟩, e⟩
  refine Sum.inr_ne_inl (injOn_fold_interior Gl ?_ ?_ e)
  · rw [ModelWithCorners.interior_disjointUnion]
    exact Or.inr ⟨y, hy, rfl⟩
  · rw [ModelWithCorners.interior_disjointUnion]
    exact Or.inl ⟨x, hx, rfl⟩

/-- Every point of the glued boundary lies in the boundary of exactly one piece. -/
theorem mem_joinedBdry_iff (z : P.N) (b : Bool) :
    z ∈ joinedBdry Gl b ↔ (Gl.outer z).isRight = b := by
  cases b <;> rcases e : Gl.outer z with y | y <;> simp [joinedBdry, e]

end QuantisationTheory.BVBFV

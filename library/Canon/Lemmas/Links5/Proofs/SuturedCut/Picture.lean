/-
The boundary picture of a decomposition along a sheet.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic

/-!
# The boundary picture of a decomposition along a sheet

A piece cut along a sheet has two descriptions.  The rounded cut of width `ε` is the set where
`gauge * height` is at least `ε`; the cut with corners is the set where `gauge * m height` is at
least `ε`, for an increasing function `m` that is positive at zero and the identity away from it.
Its edge consists of what is left of the edge of the piece, where the gauge is at least `ε / m 0`,
and of two copies of the sheet.  The new sutures run along the old ones and along the corners on one
side of them.  Here the sets of this picture are named.

## Main definitions

* `Links5.SuturedCut.cornerCut`, `Links5.SuturedCut.cornerEdge`: the cut with corners and its edge.
* `Links5.SuturedCut.upper`: the part that becomes `R₊`, for the other orientation `R₋`.
* `Links5.SuturedCut.corners`, `Links5.SuturedCut.cornerBand`: the corners that carry sutures, and
  the band about them.
-/

open Set

noncomputable section

namespace Links5.SuturedCut

variable {N : Type*} (h s u g : N → ℝ) (m : ℝ → ℝ)

/-- The piece cut open along the sheet, with corners. -/
def cornerCut (ε : ℝ) : Set N :=
  {x | 0 ≤ h x ∧ ε ≤ g x * m (h x)}

/-- The edge of the piece cut open along the sheet. -/
def cornerEdge (ε : ℝ) : Set N :=
  {x | x ∈ cornerCut h g m ε ∧ (h x = 0 ∨ g x * m (h x) = ε)}

/-- With the height `s` along the sutures, the side `u` of the sheet and the gauge `g`, the part of
the edge that becomes `R₊`, the corners being at `a * g = ε`. -/
def upper (a ε δ : ℝ) : Set N :=
  {x | δ < s x ∧ ¬ (0 < u x ∧ a * g x ≤ 4 * ε) ∨
    u x < 0 ∧ a * g x < ε ∧ (-δ < s x ∨ 4 * a * g x < ε)}

/-- The corners that carry sutures, with both ends. -/
def corners (ε δ : ℝ) : Set N :=
  {x | h x = 0 ∧ m 0 * g x = ε ∧ (u x < 0 ∧ s x ≤ -δ ∨ 0 < u x ∧ δ ≤ s x)}

/-- The band about the corners. -/
def cornerBand (ε δ : ℝ) : Set N :=
  {x | x ∈ cornerEdge h g m ε ∧ ε ≤ 4 * m 0 * g x ∧ m 0 * g x ≤ 4 * ε ∧
    (u x < 0 ∧ s x ≤ -δ ∨ 0 < u x ∧ δ ≤ s x)}

end Links5.SuturedCut

end

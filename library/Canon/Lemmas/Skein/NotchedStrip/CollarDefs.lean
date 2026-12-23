/-
Collared parametrisations of stated tangles of the strip without points of its right edge.
-/
import Canon.Lemmas.Skein.BigonCollar
import Canon.Lemmas.Skein.NotchedStrip.Basic

/-!
# Collared stated tangles of the strip without points of its right edge

A stated tangle of the strip `[0, 1] × ℝ` without the points `(1, y)`, `y ∈ N`, of its right
edge is read in the strip.  A parametrisation of a stated tangle of the strip is *collared for
`N`* when near the left boundary line the tangle consists of the flat bands at the levels
`0, 1, …` over the points `y = 0, 1, …`, as for the bigon (`Skein.Bigon.IsCollaredParam`), and
near the right boundary line it consists of the flat bands at the levels `k < nR` over the
points `y = Y k`, none of which is removed.  The positions `Y k` are arbitrary: they are those
of the ends of the tangle on the right edge, which are not moved along the edge, so that no end
crosses a removed point.

## Main definitions

* `Skein.NotchedStrip.IsCollaredParam N δ nL nR Y c a`: the parametrisation is collared for `N`.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein.NotchedStrip

/-- The parametrisation `c`, `a` of bands in the thickened strip is *collared for the removed
set `N`*, with collars of width `δ`, `nL` ends on the left line and `nR` ends on the right line,
over the points `y = Y k`, `k < nR`:

* over `x ≤ δ` the points of the bands are those of the flat bands at the levels `k < nL`: the
  points over `y = k` at a height within `1 / 4` of `k`;
* over `x ≥ 1 - δ` the points of the bands are those of the flat bands at the levels `k < nR`:
  the points over `y = Y k` at a height within `1 / 4` of `k`, and `Y k` is not removed;
* at a point of a rectangle over the two collars, off the boundary lines, the segment across the
  band is vertical, run through upwards, and the first coordinate of the curve along the band
  has a non-zero derivative. -/
structure IsCollaredParam (N : TopologicalSpace.Closeds ℝ) (δ : ℝ) (nL nR : ℕ) (Y : ℕ → ℝ)
    {n m : ℕ} (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop where
  /-- The width of the collars is positive. -/
  pos : 0 < δ
  /-- The two collars are disjoint. -/
  lt : δ < 1 / 2
  /-- The bands over the left collar. -/
  left : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ δ →
    (p ∈ bandSystemSet c a ↔ ∃ k : ℕ, k < nL ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)
  /-- The bands over the right collar: the band of level `k` lies over `y = Y k`. -/
  right : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
    (p ∈ bandSystemSet c a ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = Y k ∧ |p.2 - k| ≤ 1 / 4)
  /-- The positions of the ends on the right line are not removed. -/
  notMem : ∀ k < nR, Y k ∉ N
  /-- The rectangles cross the collars vertically and transversally. -/
  vertical : ∀ j, ∀ p ∈ bandRect,
    (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) →
      (∀ s ∈ Icc (-1 : ℝ) 1, (a j (p.1, s)).1 = (a j p).1) ∧
        StrictMonoOn (fun s => (a j (p.1, s)).2) (Icc (-1) 1) ∧
        ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => ((a j (t, p.2)).1.1 : ℝ)) d p.1

end Skein.NotchedStrip

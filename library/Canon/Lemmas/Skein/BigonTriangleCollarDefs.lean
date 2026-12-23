/-
Collared parametrisations of stated tangles of the bigon without a point of its right edge.
-/
import Canon.Lemmas.Skein.BigonCollar

/-!
# Collared stated tangles of the triangle

The strip `[0, 1] × ℝ` without the point `(1, 1/2)` of its right edge is an ideal triangle: its
right edge consists of the lower edge `y < 1/2` and the upper edge `y > 1/2`.  A stated tangle of
this triangle is read in the strip.  A parametrisation of a stated tangle of the strip is
*collared for the triangle* when near the left boundary line the tangle consists of the flat
bands at the levels `0, 1, …` over the points `y = 0, 1, …`, as for the bigon
(`Skein.Bigon.IsCollaredParam`), and near the right boundary line it consists of the flat bands
at the levels `k < nD + nU` over the points `y = k + 1 - nD`: the `nD` lowest bands end on the
lower right edge, over `y ≤ 0`, and the `nU` highest ones on the upper right edge, over `y ≥ 1`.

## Main definitions

* `Skein.BigonTriangle.IsCollaredParam δ nL nD nU c a`: the parametrisation is collared for the
  triangle.
-/

open scoped Manifold
open Set

noncomputable section

namespace Skein.BigonTriangle

/-- The parametrisation `c`, `a` of bands in the thickened strip is *collared for the triangle*,
with collars of width `δ`, `nL` ends on the left line, `nD` ends on the lower right edge and `nU`
ends on the upper right edge:

* over `x ≤ δ` the points of the bands are those of the flat bands at the levels `k < nL`: the
  points over `y = k` at a height within `1 / 4` of `k`;
* over `x ≥ 1 - δ` the points of the bands are those of the flat bands at the levels
  `k < nD + nU`: the points over `y = k + 1 - nD` at a height within `1 / 4` of `k`, so that the
  `nD` lowest bands end on the lower right edge and the `nU` highest ones on the upper right
  edge;
* at a point of a rectangle over the two collars, off the boundary lines, the segment across the
  band is vertical, run through upwards, and the first coordinate of the curve along the band
  has a non-zero derivative. -/
structure IsCollaredParam (δ : ℝ) (nL nD nU : ℕ) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop where
  /-- The width of the collars is positive. -/
  pos : 0 < δ
  /-- The two collars are disjoint. -/
  lt : δ < 1 / 2
  /-- The bands over the left collar. -/
  left : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ δ →
    (p ∈ bandSystemSet c a ↔ ∃ k : ℕ, k < nL ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)
  /-- The bands over the right collar: the band of level `k` lies over `y = k + 1 - nD`. -/
  right : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
    (p ∈ bandSystemSet c a ↔
      ∃ k : ℕ, k < nD + nU ∧ p.1.2 = (k : ℝ) + 1 - nD ∧ |p.2 - k| ≤ 1 / 4)
  /-- The rectangles cross the collars vertically and transversally. -/
  vertical : ∀ j, ∀ p ∈ bandRect,
    (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) →
      (∀ s ∈ Icc (-1 : ℝ) 1, (a j (p.1, s)).1 = (a j p).1) ∧
        StrictMonoOn (fun s => (a j (p.1, s)).2) (Icc (-1) 1) ∧
        ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => ((a j (t, p.2)).1.1 : ℝ)) d p.1

end Skein.BigonTriangle

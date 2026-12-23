/-
Collared parametrisations of stated tangles of the bigon, and the squeezing functions.
-/
import Canon.Skein.Bigon
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Collared stated tangles of the bigon

A parametrisation of a stated tangle of the bigon `[0, 1] × ℝ` is *collared* when, near the two
boundary lines, the tangle consists of the flat bands at the levels `0, 1, …`: over `x ≤ δ` its
points are those of the horizontal bands at `y = k`, at the heights within `1 / 4` of `k`, for
`k < nL`, and over `x ≥ 1 - δ` the same holds for `k < nR`.  A collared tangle can be squeezed
into one half of the bigon by stretching one of the two collars over the other half; this file
has the definitions for this construction.

## Main definitions

* `Skein.Bigon.IsCollaredParam δ nL nR c a`: the parametrisation is collared.
* `Skein.Bigon.stretch φ`: the map `((x, y), h) ↦ ((φ x, y), h)` of the thickened strip.
* `Skein.Bigon.squeezeRight δ`, `Skein.Bigon.squeezeLeft δ`: increasing smooth functions that
  fix `0` and `1` and agree with `x ↦ (x + 1) / 2` for `x ≥ δ`, respectively with `x ↦ x / 2` for
  `x ≤ 1 - δ`.
* `Skein.Bigon.leftState T k`, `Skein.Bigon.rightState T k`: the state of the end of level `k`
  on the left, respectively the right, boundary line.
* `Skein.Bigon.IsStdRelabel w ν T T'`: the stated tangle `T'` is `T` with the states of its ends
  on the boundary line `x = w` replaced by `ν`, the end of level `k` getting the state `ν k`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The parametrisation `c`, `a` of bands in the thickened bigon is *collared*, with collars of
width `δ`, `nL` ends on the left boundary line and `nR` ends on the right one:

* over `x ≤ δ` the points of the bands are those of the flat bands at the levels `k < nL`: the
  points over `y = k` at a height within `1 / 4` of `k`; likewise over `x ≥ 1 - δ` with `nR`;
* at a point of a rectangle over the two collars, off the boundary lines, the segment across the
  band is vertical, run through upwards, and the first coordinate of the curve along the band
  has a non-zero derivative.

The closed components then stay over `δ < x < 1 - δ`, since the flat bands reach the boundary
lines. -/
structure IsCollaredParam (δ : ℝ) (nL nR : ℕ) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) : Prop where
  /-- The width of the collars is positive. -/
  pos : 0 < δ
  /-- The two collars are disjoint. -/
  lt : δ < 1 / 2
  /-- The bands over the left collar. -/
  left : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (p.1.1 : ℝ) ≤ δ →
    (p ∈ bandSystemSet c a ↔ ∃ k : ℕ, k < nL ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)
  /-- The bands over the right collar. -/
  right : ∀ p : (Icc (0 : ℝ) 1 × ℝ) × ℝ, 1 - δ ≤ (p.1.1 : ℝ) →
    (p ∈ bandSystemSet c a ↔ ∃ k : ℕ, k < nR ∧ p.1.2 = k ∧ |p.2 - k| ≤ 1 / 4)
  /-- The rectangles cross the collars vertically and transversally. -/
  vertical : ∀ j, ∀ p ∈ bandRect,
    (0 < ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) ≤ δ) ∨
        (1 - δ ≤ ((a j p).1.1 : ℝ) ∧ ((a j p).1.1 : ℝ) < 1) →
      (∀ s ∈ Icc (-1 : ℝ) 1, (a j (p.1, s)).1 = (a j p).1) ∧
        StrictMonoOn (fun s => (a j (p.1, s)).2) (Icc (-1) 1) ∧
        ∃ d : ℝ, d ≠ 0 ∧ HasDerivAt (fun t => ((a j (t, p.2)).1.1 : ℝ)) d p.1

/-- The stretching of the thickened strip along its first coordinate by the function `φ`:
the point `((x, y), h)` goes to `((φ x, y), h)`, the value `φ x` being cut off to `[0, 1]`. -/
def stretch (φ : ℝ → ℝ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  ((projIcc 0 1 zero_le_one (φ p.1.1), p.1.2), p.2)

/-- A smooth increasing function with `0 ↦ 0` that agrees with `x ↦ (x + 1) / 2` for `x ≥ δ`:
it squeezes `[δ, 1]` affinely onto `[(δ + 1) / 2, 1]`, in the right half, and stretches the
collar `[0, δ]` over the rest. -/
def squeezeRight (δ x : ℝ) : ℝ :=
  (x + Real.smoothTransition (x / δ)) / 2

/-- A smooth increasing function with `1 ↦ 1` that agrees with `x ↦ x / 2` for `x ≤ 1 - δ`:
it squeezes `[0, 1 - δ]` affinely onto `[0, (1 - δ) / 2]`, in the left half, and stretches the
collar `[1 - δ, 1]` over the rest. -/
def squeezeLeft (δ x : ℝ) : ℝ :=
  (x + 1 - Real.smoothTransition ((1 - x) / δ)) / 2

/-- The state of the end of level `k` on the left boundary line of a stated tangle of the bigon
whose left ends are the standard ones: the state of the point `((0, k), k)`. -/
def leftState (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (k : ℕ) : ℤˣ :=
  open Classical in if leftPoint k k ∈ T.1.2 1 then 1 else -1

/-- The state of the end of level `k` on the right boundary line of a stated tangle of the bigon
whose right ends are the standard ones: the state of the point `((1, k), k)`. -/
def rightState (T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) (k : ℕ) :
    ℤˣ :=
  open Classical in if rightPoint k k ∈ T.1.2 1 then 1 else -1

/-- The stated tangle `T'` is the stated tangle `T` with the states of its ends on the boundary
line `x = w` replaced by `ν`: the two have the same bands and the same states on the other
boundary line `x = 1 - w`, and an end point of `T'` over the point `(w, k)` has the state
`ν k`. -/
def IsStdRelabel (w : ℝ) {N : ℕ} (ν : Fin N → ℤˣ)
    (T T' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) : Prop :=
  T'.1.1 = T.1.1 ∧ ∀ (l : ℤˣ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ), p ∈ T'.1.2 l ↔
    p ∈ T.1.1 ∧ (((p.1.1 : ℝ) = 1 - w ∧ p ∈ T.1.2 l) ∨
      ((p.1.1 : ℝ) = w ∧ ∃ k : Fin N, p.1.2 = ((k : ℕ) : ℝ) ∧ ν k = l))

end Bigon

end Skein

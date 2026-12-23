/-
Handlebodies: the standard handlebody of genus `g` as a subset of `ℂ × ℝ`.
-/
import Mathlib.Analysis.Complex.Basic

/-!
# Handlebodies

The standard handlebody of genus `g` is the product of a disc with `g` holes and the unit
interval. It lies in `ℂ × ℝ`, which is a copy of three-space, and its boundary surface is its
frontier there. A topological space is a handlebody of genus `g` when it is homeomorphic to
`Manifold3.handlebody g`; no chart is needed to say so.

## Main definitions

* `Manifold3.discWithHoles g`: the disc with `g` holes, a compact subset of `ℂ`.
* `Manifold3.handlebody g`: the standard handlebody of genus `g`.
-/

namespace Manifold3

/-- The disc with `g` holes: the closed disc of radius `g + 1` about `0` in `ℂ` without the open
discs of radius `1 / 4` about the points `0, 1, …, g - 1`. These `g` open discs have disjoint
closures, which lie in the open disc of radius `g + 1`. -/
def discWithHoles (g : ℕ) : Set ℂ :=
  {z | ‖z‖ ≤ g + 1 ∧ ∀ k : ℕ, k < g → 1 / 4 ≤ ‖z - k‖}

/-- The standard handlebody of genus `g`: the product of the disc with `g` holes and the interval
`[0, 1]`, as a subset of `ℂ × ℝ`. For `g = 0` it is a solid cylinder, a closed three-ball up to
homeomorphism; for `g = 1` it is a thickened annulus, a solid torus up to homeomorphism.

See more: przytycki-fundamentals-kbsm p.7 ; korinman-stated-skein-survey p.39
Convention: the holes are the open discs of radius 1/4 about 0, 1, …, g - 1 in the closed disc of radius g + 1, and a handlebody of genus g is any space homeomorphic to this one. -/
def handlebody (g : ℕ) : Set (ℂ × ℝ) :=
  discWithHoles g ×ˢ Set.Icc 0 1

end Manifold3

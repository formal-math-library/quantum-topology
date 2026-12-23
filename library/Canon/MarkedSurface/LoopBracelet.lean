/-
The bracelets of a loop on a marked surface: the closed curves that run several times around
the loop inside an annular neighbourhood.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Field.Periodic

/-!
# The bracelets of a loop

Let `L` be a simple loop on a surface.  For an integer `k > 0` the `k`-th bracelet `Brac_k(L)` is
the closed curve that travels `k` times around `L` inside a thin annular neighbourhood `N` of `L`
and crosses itself `k - 1` times.  It is given by a formula: identify `N` with the annulus
`(ℝ/ℤ) × [-1, 1]` and `L` with `(ℝ/ℤ) × {0}`; then `Brac_k(L)` is the image of the curve
`t ↦ (t mod 1, h t)`, for `t` in `ℝ/kℤ`, where `h` is a smooth function of period `k` with values
in `(-1, 1)` whose derivative is positive on `(0, k - 1/2)` and negative on `(k - 1/2, k)`.

Here a surface with marked points is a topological space `S` with a subset `M`, and a diagram is
recorded by its image.  The circle `ℝ/ℤ` is the unit circle `Circle` of the complex plane, the
class of `t` being the point `exp (2 π i t)`.

## Main definitions

* `MarkedSurface.IsAnnularNeighbourhood M L c`: the map `c` identifies an annular neighbourhood
  of `L` with `Circle × [-1, 1]`.
* `MarkedSurface.IsBraceletProfile k h`: the function `h` is a profile of a `k`-th bracelet.
* `MarkedSurface.IsBracelet M L k B`: the subset `B` is a `k`-th bracelet of the loop `L`.
-/

open Set Topology
open scoped Real ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The map `c` identifies an *annular neighbourhood* of the subset `L` of the marked surface
`(S, M)` with the annulus `Circle × [-1, 1]`, and `L` with its core `Circle × {0}`: the
restriction of `c` to `Circle × [-1, 1]` is an embedding, the image of the open annulus
`Circle × (-1, 1)` is open in `S`, the image of the annulus contains no marked point, and the
image of `Circle × {0}` is `L`.  The values of `c` off `Circle × [-1, 1]` play no role. -/
def IsAnnularNeighbourhood (M L : Set S) (c : Circle × ℝ → S) : Prop :=
  IsEmbedding ((univ ×ˢ Icc (-1 : ℝ) 1).domRestrict c) ∧ IsOpen (c '' univ ×ˢ Ioo (-1 : ℝ) 1) ∧
    Disjoint (c '' univ ×ˢ Icc (-1 : ℝ) 1) M ∧ c '' univ ×ˢ {0} = L

/-- The function `h` is a *profile* of a `k`-th bracelet: a smooth function on `ℝ/kℤ`, that is a
smooth function of period `k` on the line, with values in the interval `(-1, 1)`, whose
derivative is positive on `(0, k - 1/2)` and negative on `(k - 1/2, k)`. -/
def IsBraceletProfile (k : ℕ) (h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ h ∧ Function.Periodic h k ∧ (∀ t, h t ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t) ∧ ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0

/-- The subset `B` of `S` is a *`k`-th bracelet* `Brac_k(L)` of the loop `L` of the marked
surface `Σ = (S, M)`, for an integer `k > 0`: the closed curve that runs `k` times around `L`
inside an annular neighbourhood of `L`.  That is, there are an identification `c` of an annular
neighbourhood of `L`, free of marked points, with `Circle × [-1, 1]`, which carries `L` to
`Circle × {0}`, and a profile `h`, a smooth function of period `k` with values in `(-1, 1)` whose
derivative is positive on `(0, k - 1/2)` and negative on `(k - 1/2, k)`, such that `B` is the
image of the curve `t ↦ c (exp (2 π i t), h t)`.

The surface enters only through the annulus, which is itself an oriented surface whose core
`L` is then a simple closed curve with two sides.  In the source `Σ` is an oriented surface, and
its orientation serves to give every simple loop such an annulus; here having one is the
condition itself, so that on an oriented surface the notion is that of the source.

See more: thurston-positive-basis-skein p.1
See more: thurston-positive-basis-skein p.5
See more: thurston-positive-basis-skein p.7
See more: thurston-positive-basis-skein p.4
Convention: a sound generalisation of the oriented surface: any space `S` in which `L` has an annular neighbourhood off `M`, which on an oriented surface every simple loop has; null-homotopic loops are allowed, the wrap being built in the annulus; diagrams are topological and recorded by their images; `ℝ/ℤ` is `Circle`, by `t ↦ exp (2 π i t)`. -/
def IsBracelet (M L : Set S) (k : ℕ) (B : Set S) : Prop :=
  0 < k ∧ ∃ (c : Circle × ℝ → S) (h : ℝ → ℝ), IsAnnularNeighbourhood M L c ∧
    IsBraceletProfile k h ∧ B = range fun t : ℝ => c (Circle.exp (2 * π * t), h t)

end MarkedSurface

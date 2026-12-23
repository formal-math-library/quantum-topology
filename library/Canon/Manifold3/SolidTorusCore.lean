/-
Cores of solid tori.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homeomorph.Defs

/-!
# Cores of solid tori

The standard solid torus is `D² × S¹`, that is `Metric.closedBall (0 : ℂ) 1 × Circle`, and its
core is the circle `{0} × S¹`. A subset `V` of a space is a solid torus when it is homeomorphic
to the standard one, and a core of `V` is the image of the standard core under such a
homeomorphism.

## Main definitions

* `Manifold3.IsSolidTorusCore V c`: the set `c` is a core of the solid torus `V`.
-/

namespace Manifold3

/-- `IsSolidTorusCore V c` says that the subset `c` of the space `M` is a core of the solid torus
`V ⊆ M`: some homeomorphism of `V` onto the standard solid torus `D² × S¹` carries `c` exactly
onto the circle `{0} × S¹`. In particular `V` is a solid torus and `c ⊆ V`.

A solid torus has many cores, one for each such homeomorphism; any two of them are exchanged by
a homeomorphism of `V` onto itself.

See more: standard textbooks
Convention: the standard solid torus is `D² × S¹` with `D²` the closed unit disc of `ℂ`, the core is a subset and not a parametrised curve, and no orientation or smoothness is recorded. -/
def IsSolidTorusCore {M : Type*} [TopologicalSpace M] (V c : Set M) : Prop :=
  ∃ e : V ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle,
    c = Subtype.val '' (e ⁻¹' {x | (x.1 : ℂ) = 0})

end Manifold3

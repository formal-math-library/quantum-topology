import Canon.Manifold.Orientation
import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Setoid.Partition
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.NhdsSet

/-!
# Seifert fibrations

The solid torus is taken in the form `D² × S¹`, with `D²` the closed unit disc of `ℂ` and `S¹`
the unit circle `Circle`.

## Main definitions

* `Manifold3.fibredSolidTorus p q`: the decomposition of the solid torus `D² × S¹` into the
  fibres of the fibred solid torus of type `(p, q)`.
* `Manifold3.IsOrientableManifold M`: the space `M` is an orientable 3-manifold, possibly with
  boundary.
* `Manifold3.SeifertFibration M`: a decomposition of the orientable 3-manifold `M` into circles,
  each of which has a neighbourhood that is a fibred solid torus. The space `M` admits a Seifert
  fibration when `Nonempty (SeifertFibration M)`.
-/

open scoped Topology Manifold

namespace Manifold3

/-- The **fibred solid torus of type `(p, q)`**, as the partition of the solid torus `D² × S¹`
into its fibres: two points lie on one fibre when the second is `(θ ^ p * z, θ ^ q * w)` for some
`θ` of the unit circle, `(z, w)` being the first.

For `q ≠ 0` this is the solid cylinder `D² × [0, 1]`, fibred by the intervals `{z} × [0, 1]`,
with its two ends glued by the rotation through `2πp/q`: the fibre through `(z, 1)` comes back to
the disc `D² × {1}` at `(exp (2πi p/q) z, 1)`. The core `{0} × S¹` is a fibre; for coprime
`p`, `q` every other fibre meets the disc `D² × {1}` in `|q|` points.

The formula is kept for all integers `p` and `q`. A common factor of `p` and `q` does not change
the partition. For `q = 0` the classes lie in the discs `D² × {w}` and the points of the core are
classes by themselves, so the partition is not a fibred solid torus; a Seifert fibration asks for
`q ≠ 0`.

Convention: given as the orbits of the circle action `θ • (z, w) = (θ ^ p * z, θ ^ q * w)` on `D² × S¹`, the standard equivalent of the source's glued cylinder: the fibre through `(z, 1)` returns to `D² × {1}` at `exp (2πi p/q) z`; kept for all integers `p`, `q`, with no fibred solid torus when `q = 0`.

See more: purcell-hyperbolic-knot-theory p.167 -/
def fibredSolidTorus (p q : ℤ) : Setoid (Metric.closedBall (0 : ℂ) 1 × Circle) where
  r x y := ∃ θ : Circle, (y.1 : ℂ) = (θ ^ p : Circle) * (x.1 : ℂ) ∧ y.2 = θ ^ q * x.2
  iseqv :=
    { refl := fun x => ⟨1, by simp⟩
      symm := by
        rintro x y ⟨θ, h₁, h₂⟩
        refine ⟨θ⁻¹, ?_, ?_⟩
        · rw [h₁, ← mul_assoc, ← Circle.coe_mul, inv_zpow, inv_mul_cancel, Circle.coe_one,
            one_mul]
        · rw [h₂, ← mul_assoc, inv_zpow, inv_mul_cancel, one_mul]
      trans := by
        rintro x y z ⟨θ, h₁, h₂⟩ ⟨η, h₃, h₄⟩
        refine ⟨η * θ, ?_, ?_⟩
        · rw [h₃, h₁, ← mul_assoc, ← Circle.coe_mul, mul_zpow]
        · rw [h₄, h₂, ← mul_assoc, mul_zpow] }

/-- The topological space `M` is an **orientable 3-manifold**, possibly with boundary: it is
Hausdorff and second countable, and it has an atlas of class `C¹` modelled on the half-space of
dimension 3 for which it carries an orientation, in the sense of `Manifold.IsOrientableB`. -/
def IsOrientableManifold (M : Type*) [TopologicalSpace M] : Prop :=
  T2Space M ∧ SecondCountableTopology M ∧
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) M) (_ : IsManifold (𝓡∂ 3) 1 M),
      Manifold.IsOrientableB (𝓡∂ 3) M

/-- A **Seifert fibration** of a topological space `M`: the space `M` is an orientable
3-manifold, possibly with boundary, and it is partitioned into subsets homeomorphic to the circle,
the fibres, such that every fibre has a neighbourhood `N`, a union of fibres, with a
homeomorphism from `N` onto the solid torus `D² × S¹` that carries the partition of `N` into
fibres to the partition of a fibred solid torus of some type `(p, q)`, with `p` and `q` coprime
and `q ≠ 0`.

The neighbourhood `N` need not be open, so that fibres on the boundary of a manifold with
boundary are allowed: they correspond to fibres on the boundary of the fibred solid torus.
The space `M` admits a Seifert fibration when `Nonempty (SeifertFibration M)`.

Convention: topological category (homeomorphisms for the source's diffeomorphisms); `M` is asked to be an orientable 3-manifold, with or without boundary: Hausdorff, second countable, orientable for some `C¹` atlas over the half-space; the solid torus neighbourhood is a union of fibres and need not be open.

See more: purcell-hyperbolic-knot-theory p.167 -/
structure SeifertFibration (M : Type*) [TopologicalSpace M] where
  /-- The space `M` is an orientable 3-manifold, possibly with boundary. -/
  isOrientableManifold : IsOrientableManifold M
  /-- The partition of `M` into fibres: the fibres are the classes of this equivalence
  relation. -/
  fibres : Setoid M
  /-- Every fibre is homeomorphic to the circle. -/
  isCircle : ∀ c ∈ fibres.classes, Nonempty (c ≃ₜ Circle)
  /-- Every fibre has a neighbourhood that is a union of fibres and a fibred solid torus. -/
  exists_fibredSolidTorus : ∀ c ∈ fibres.classes, ∃ (N : Set M) (p q : ℤ)
    (e : N ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle),
    N ∈ 𝓝ˢ c ∧ (∀ d ∈ fibres.classes, (d ∩ N).Nonempty → d ⊆ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
      Setoid.comap Subtype.val fibres = Setoid.comap e (fibredSolidTorus p q)

end Manifold3

/-
The loop classes `C_{a,b}` on the torus: the taut loops in the classes `α^a β^b` of the
fundamental group, and their brackets in the skein algebra.
-/
import Canon.MarkedSurface.Skein
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic

/-!
# The loop classes `C_{a,b}` on the torus

Let `Σ = T²` be the torus without marked points, and let `α`, `β` be the two generators of its
fundamental group.  For an element `γ ≠ 1` of the fundamental group, `γ°` is a taut diagram, one
with the fewest possible crossings, whose single loop represents the conjugacy class of `γ`;
and `C_{a,b} = (α^a β^b)°` for integers `a`, `b` that are not both zero.  No diagram is assigned
to the index `(0, 0)`; by convention the bracket `⟨C_{0,0}⟩` is `2`.

Here the torus is `Circle × Circle`, and `α`, `β` are the classes of its two coordinate circles,
so that `α^a β^b` is the class of the loop `ζ ↦ (ζ ^ a, ζ ^ b)`.  A diagram is recorded by its
image, and a conjugacy class of the fundamental group is a free homotopy class of loops.  The
bracket of a diagram is its class in the skein algebra at `q = 1`.

## Main definitions

* `MarkedSurface.IsLoopDiagram C c`: the subset `C` is a curve diagram without marked points
  that consists of the single loop `c`.
* `MarkedSurface.torusLoop a b`: the loop `ζ ↦ (ζ ^ a, ζ ^ b)` on the torus.
* `MarkedSurface.IsTorusLoopClass a b C`: the subset `C` of the torus is a `C_{a,b}`.
* `MarkedSurface.IsTorusLoopBracket a b x`: the element `x` of the skein algebra of the torus is
  a bracket `⟨C_{a,b}⟩`, with the value `2` at the index `(0, 0)`.
-/

open Set Topology

namespace MarkedSurface

/-- The subset `C` of the space `S` is a curve diagram without marked points that consists of a
*single loop*, the loop `c`: the set `C` is a curve diagram on `S` with no marked point and the
image of `c`; the loop passes only once through a point of `C` that is not a crossing; and it
passes straight through a crossing, without a stop, that is, near a parameter `ζ` that it sends to
a crossing it runs along the real axis of a planar chart at `c ζ` in which `C` is the cross, and
takes the value `c ζ` only at `ζ`. -/
def IsLoopDiagram {S : Type*} [TopologicalSpace S] (C : Set S) (c : C(Circle, S)) : Prop :=
  IsCurveDiagram ∅ C ∧ range c = C ∧
    (∀ ζ ζ', c ζ = c ζ' →
      ζ = ζ' ∨ (c ζ ∈ C ∧ c ζ ∉ (∅ : Set S) ∧ PlanarAt C (c ζ) cross)) ∧
    ∀ ζ, (c ζ ∈ C ∧ c ζ ∉ (∅ : Set S) ∧ PlanarAt C (c ζ) cross) →
      ∃ e : OpenPartialHomeomorph S ℂ, c ζ ∈ e.source ∧ e (c ζ) = 0 ∧
        e '' (C ∩ e.source) = cross ∩ e.target ∧
        ∀ᶠ ξ in 𝓝 ζ, (e (c ξ)).im = 0 ∧ (c ξ = c ζ → ξ = ζ)

/-- The loop `ζ ↦ (ζ ^ a, ζ ^ b)` on the torus `Circle × Circle`: it runs `a` times around the
first factor and `b` times around the second. -/
noncomputable def torusLoop (a b : ℤ) : C(Circle, Circle × Circle) :=
  ⟨fun ζ => (ζ ^ a, ζ ^ b), by fun_prop⟩

/-- The subset `C` of the torus `Circle × Circle`, without marked points, is a *loop class*
`C_{a,b}`, for integers `a`, `b` that are not both zero: a taut diagram whose single loop
represents the class `α^a β^b` of the fundamental group, where `α` and `β` are the classes of
the two coordinate circles.  That is, `C` is a curve diagram that consists of a single loop
freely homotopic to the loop `ζ ↦ (ζ ^ a, ζ ^ b)`, and no curve diagram that consists of a
single loop freely homotopic to `ζ ↦ (ζ ^ a, ζ ^ b)` has fewer crossings than `C`.

No subset is a `C_{0,0}`.

See more: thurston-positive-basis-skein p.6
Convention: the torus is `Circle × Circle`, and `α`, `β` are the classes of the loops `ζ ↦ (ζ, 1)` and `ζ ↦ (1, ζ)`; a diagram is recorded by its image, so this is a relation, true of every taut loop of the class; the brackets `⟨C_{a,b}⟩`, with the value `2` at the index `(0, 0)`, are `IsTorusLoopBracket`. -/
def IsTorusLoopClass (a b : ℤ) (C : Set (Circle × Circle)) : Prop :=
  (a ≠ 0 ∨ b ≠ 0) ∧ ∃ c : C(Circle, Circle × Circle), IsLoopDiagram C c ∧
    c.Homotopic (torusLoop a b) ∧
    ∀ (C' : Set (Circle × Circle)) (c' : C(Circle, Circle × Circle)), IsLoopDiagram C' c' →
      c'.Homotopic (torusLoop a b) →
      {p | p ∈ C ∧ p ∉ (∅ : Set (Circle × Circle)) ∧ PlanarAt C p cross}.ncard
        ≤ {p | p ∈ C' ∧ p ∉ (∅ : Set (Circle × Circle)) ∧ PlanarAt C' p cross}.ncard

/-- The element `x` of the skein algebra of the torus `Circle × Circle` without marked points is
a *bracket* `⟨C_{a,b}⟩` of the index `(a, b)`.  For integers `a`, `b` that are not both zero,
`C_{a,b}` is a taut diagram whose single loop represents the class `α^a β^b` of the fundamental
group, and `x` is the class `⟨C⟩` of such a diagram `C`.  No diagram is assigned to the index
`(0, 0)`, and there `x` is `2` by convention.

See more: thurston-positive-basis-skein p.6
See more: thurston-positive-basis-skein p.6
Convention: the bracket of a diagram is its class in the skein algebra at `q = 1`; a relation, since no taut loop is chosen: `x` is the bracket of some taut loop of the class `α^a β^b`, or `2` at the index `(0, 0)`; `α`, `β` are the classes of the loops `ζ ↦ (ζ, 1)` and `ζ ↦ (1, ζ)` on `Circle × Circle`. -/
def IsTorusLoopBracket (a b : ℤ) (x : SkeinAlgebra (∅ : Set (Circle × Circle))) : Prop :=
  (a = 0 ∧ b = 0 ∧ x = 2) ∨
    ∃ C : Set (Circle × Circle), IsTorusLoopClass a b C ∧ x = SkeinAlgebra.mk ∅ C

end MarkedSurface

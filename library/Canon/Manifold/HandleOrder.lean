/-
Morse functions on four-manifolds whose handles come in the order of their indices.
-/
import Canon.Export.Manifold.PseudoGradient
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Handle orders on four-manifolds

A Morse function with a gradient-like field cuts a closed four-manifold into handles. The handles
are attached in the order of their indices when two levels separate the critical points of index
at most one, of index two and of index at least three, there is one handle of index zero and one
of index four, and the handles of index one and three are attached to these two alone.

## Main definitions

* `Manifold.IsHandleOrdered f X φ a b`: the function `f`, its field `X`, the flow `φ` and the
  levels `a < b` present a four-manifold as such a sequence of handles.
-/

open Filter Set Export.Manifold
open scoped Manifold ContDiff Topology

namespace Manifold

/-- A function `f`, a field `X` with flow `φ` and two levels `a < b` are *handle-ordered* on the
smooth four-manifold `M`: `X` is a pseudo-gradient of the Morse function `f`, so that `f`
increases along `φ` and the index of a zero of `X` is the number of contracting directions;
distinct zeros have distinct values; the zeros of index at most one lie below `a`, those of
index two between `a` and `b`, those of index at least three above `b`; there is exactly one
zero of index zero and exactly one of index four; and every orbit going into a zero of index one
comes from the zero of index zero, every orbit out of a zero of index three goes to the zero of
index four.

See more: standard textbooks
Convention: uphill field of rate two in Morse coordinates; flow by complete orbits, as on closed manifolds; compactness not asked; as behind a Kirby diagram (not every self-indexing function): one zero each of index 0 and 4, distinct critical values, the conditions on orbits at index 1 and 3 part of it. -/
structure IsHandleOrdered {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] (f : M → ℝ)
    (X : ∀ x : M, TangentSpace (𝓡 4) x) (φ : ℝ → M → M) (a b : ℝ) : Prop where
  /-- The field is a pseudo-gradient of the function. -/
  isPseudoGradient : IsPseudoGradient 4 f X
  /-- The flow starts at the identity. -/
  flow_zero : ∀ x, φ 0 x = x
  /-- The orbits are integral curves of the field. -/
  isMIntegralCurve : ∀ x, IsMIntegralCurve (fun t => φ t x) X
  /-- The levels are in this order. -/
  levels_lt : a < b
  /-- Distinct zeros have distinct values. -/
  injOn_zeros : InjOn f {p | X p = 0}
  /-- The zeros of index at most one lie below the lower level. -/
  index_low : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p ≤ 1 → f p < a
  /-- The zeros of index two lie between the levels. -/
  index_middle : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p = 2 → f p ∈ Ioo a b
  /-- The zeros of index at least three lie above the upper level. -/
  index_high : ∀ p, X p = 0 → 3 ≤ morseIndexB (𝓡 4) f p → b < f p
  /-- There is one zero of index zero. -/
  existsUnique_minimum : ∃! p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 0
  /-- There is one zero of index four. -/
  existsUnique_maximum : ∃! p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 4
  /-- An orbit into a zero of index one comes from a zero of index zero. -/
  branch_low : ∀ x q, X q = 0 → morseIndexB (𝓡 4) f q = 1 → x ≠ q →
    Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p)
  /-- An orbit out of a zero of index three goes to a zero of index four. -/
  branch_high : ∀ x q, X q = 0 → morseIndexB (𝓡 4) f q = 3 → x ≠ q →
    Tendsto (fun t => φ t x) atBot (𝓝 q) →
      ∃ p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 4 ∧ Tendsto (fun t => φ t x) atTop (𝓝 p)

end Manifold

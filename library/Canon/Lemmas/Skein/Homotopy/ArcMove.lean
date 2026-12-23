/-
Admissible arcs in a chart and monotone moves between them.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Logic.Relation

/-!
# Admissible arcs and monotone moves

A window of a core curve of a core system, seen in a chart of a three-manifold, is an arc in
`ℝ³`.  Replacing the window by another arc gives a core system again when the new arc is smooth,
agrees with the old one near the ends of the window, is immersed and injective on the window and
misses the rest of the system.  This file names these conditions for arcs in `ℝ³`, with the rest
of the system given as a set `T` to be missed, and the elementary step between two such arcs to
which the monotone arc replacement applies: the arcs differ on a short window only, on which both
advance in the direction of one linear functional.

## Main definitions

* `Skein.Homotopy.IsAdmissibleArc m r₁ r α T a`: the arc `a` may replace the window of radius `r`
  about `m` of the reference arc `α`.
* `Skein.Homotopy.IsMonotoneMove m r₁ r α T a b`: the admissible arcs `a` and `b` differ by a
  monotone move.
-/

open scoped ContDiff

namespace Skein.Homotopy

/-- The arc `a : ℝ → ℝ³` is **admissible** for the window of radius `r` about the parameter `m`,
the inner radius `r₁`, the reference arc `α` and the set `T`: it is smooth, it is the reference arc
at all parameters at distance at least `r₁` from `m`, its velocity does not vanish on the window,
it is injective on the window and no point of the window is sent into `T`. -/
structure IsAdmissibleArc (m r₁ r : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 3))
    (T : Set (EuclideanSpace ℝ (Fin 3))) (a : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The arc is smooth. -/
  contDiff : ContDiff ℝ ∞ a
  /-- Off the inner window the arc is the reference arc. -/
  eq_of_le : ∀ s, r₁ ≤ |s - m| → a s = α s
  /-- The arc is immersed on the window. -/
  deriv_ne : ∀ s, |s - m| < r → deriv a s ≠ 0
  /-- The arc is injective on the window. -/
  injOn : Set.InjOn a (Metric.ball m r)
  /-- The arc misses the set `T` on the window. -/
  notMem : ∀ s, |s - m| < r → a s ∉ T

/-- The admissible arcs `a` and `b` differ by a **monotone move**: there are a window of radius
`ρ` about a parameter `m'`, contained in the window of radius `r` about `m`, and a linear
functional `ℓ` such that `b` is `a` at all parameters at distance at least `ρ' < ρ` from `m'`,
and on the window about `m'` both arcs advance in the direction of `ℓ`. -/
def IsMonotoneMove (m r₁ r : ℝ) (α : ℝ → EuclideanSpace ℝ (Fin 3))
    (T : Set (EuclideanSpace ℝ (Fin 3))) (a b : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  IsAdmissibleArc m r₁ r α T a ∧ IsAdmissibleArc m r₁ r α T b ∧
    ∃ (m' ρ' ρ : ℝ) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ), 0 < ρ' ∧ ρ' < ρ ∧
      (∀ s, |s - m'| < ρ → |s - m| < r) ∧ (∀ s, ρ' ≤ |s - m'| → b s = a s) ∧
      (∀ s, |s - m'| < ρ → 0 < ℓ (deriv a s)) ∧ ∀ s, |s - m'| < ρ → 0 < ℓ (deriv b s)

end Skein.Homotopy

import Canon.Other.Proofs.Knot.Cobordism.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Critical points of the time on a cobordism

The special points of the time on the surface of a link cobordism in space-time: those at which
every tangent vector is horizontal, and among them those with non-degenerate Hessian.

## Main definitions

* `LinkCobordism.IsCriticalPoint`, `LinkCobordism.IsNondegenerateCriticalPoint`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- The time is stationary on the surface at the point. -/
def IsCriticalPoint (p : EuclideanSpace ℝ (Fin 3) × ℝ) : Prop :=
  p ∈ T.carrier ∧ ∀ v ∈ tangentSpan T.carrier p, v.2 = 0

/-- A critical point inside the slab whose Hessian in a parametrisation is non-degenerate. -/
def IsNondegenerateCriticalPoint (p : EuclideanSpace ℝ (Fin 3) × ℝ) : Prop :=
  T.IsCriticalPoint p ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧ ∃ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ,
    ContDiffAt ℝ ∞ f 0 ∧ f 0 = p ∧ Function.Injective (fderiv ℝ f 0) ∧
      (∀ᶠ y in nhds 0, f y ∈ T.carrier) ∧
      Function.Injective (fderiv ℝ (fderiv ℝ fun y => (f y).2) 0)

end Canon.LinkCobordism

/-
General position for one projection, and for a family of projections, of a surface in four-space.
-/
import Canon.Lemmas.SurfaceKnot.Family
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# General position of projections of surfaces

A member of a family is regular when its projection is that of a broken surface diagram: branch
points are nondegenerate and alone over their point of three-space, sheets cross transversely and
at most three of them meet.  A family is in general position at a time when the only failures of
regularity there are those that a one-parameter family cannot avoid: a quadruple point passed at
non-zero speed, a non-degenerate turn of the curve of triple points, and a branch point on a
further sheet.

## Main definitions

* `SurfaceKnot.Family.IsRegularAt`: the projection at a time is generic.
* `SurfaceKnot.Family.IsGenericAt`: the family is in general position at a time.
* `SurfaceKnot.Family.Ambient`: an ambient isotopy that carries the initial member along.
-/

noncomputable section

open scoped ContDiff
open Set

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable (e : Family A)

/-- The differential of the projection at a point, in the chart around it. -/
def shadowDeriv (t : ℝ) (a : M) : E2 →L[ℝ] E3 :=
  fderiv ℝ (e.shadow t ∘ (A.chart a).symm) (A.chart a a)

/-- The velocity of the projection of a point. -/
def shadowVelocity (t : ℝ) (a : M) : E3 := deriv (fun s => e.shadow s a) t

/-- The second derivative of the projection at a point along a vector of the chart. -/
def shadowSecond (t : ℝ) (a : M) (w : E2) : E3 :=
  iteratedFDeriv ℝ 2 (e.shadow t ∘ (A.chart a).symm) (A.chart a a) ![w, w]

/-- The projection is an immersion at a point. -/
def IsImmersedAt (t : ℝ) (a : M) : Prop := Function.Injective (e.shadowDeriv t a)

/-- Different points of the surface over one point of three-space. -/
def IsMultiple (t : ℝ) {n : ℕ} (p : Fin n → M) : Prop :=
  Function.Injective p ∧ ∀ i j, e.shadow t (p i) = e.shadow t (p j)

/-- A singular point of the projection is of rank one and the second derivative along its kernel
leaves the image. -/
def HasNondegenerateBranches (t : ℝ) : Prop :=
  ∀ a, ¬ e.IsImmersedAt t a → e.shadowDeriv t a ≠ 0 ∧
    ∀ v, v ≠ 0 → e.shadowDeriv t a v = 0 → ∀ z, e.shadowDeriv t a z ≠ e.shadowSecond t a v

/-- The projection at a time is generic: nondegenerate branch points alone over their point,
transverse double and triple points, and no further multiple points. -/
structure IsRegularAt (t : ℝ) : Prop where
  /-- Branch points are nondegenerate. -/
  branch : e.HasNondegenerateBranches t
  /-- A branch point is alone over its point. -/
  branch_alone : ∀ a b, ¬ e.IsImmersedAt t a → e.shadow t b = e.shadow t a → b = a
  /-- Two sheets cross transversely. -/
  double : ∀ p : Fin 2 → M, e.IsMultiple t p →
    cross₃ (e.normal t (p 0)) (e.normal t (p 1)) ≠ 0
  /-- Three sheets cross transversely. -/
  triple : ∀ p : Fin 3 → M, e.IsMultiple t p →
    det₃ (e.normal t (p 0)) (e.normal t (p 1)) (e.normal t (p 2)) ≠ 0
  /-- No four sheets meet. -/
  no_quadruple : ∀ p : Fin 4 → M, ¬ e.IsMultiple t p

/-- General position of the family at a time. -/
structure IsGenericAt (t : ℝ) : Prop where
  /-- Branch points are nondegenerate. -/
  branch : e.HasNondegenerateBranches t
  /-- Over a branch point there is at most one further point. -/
  branch_two : ∀ a b c, ¬ e.IsImmersedAt t a → e.shadow t b = e.shadow t a →
    e.shadow t c = e.shadow t a → b ≠ a → c ≠ a → b = c
  /-- A point over a branch point is no branch point. -/
  branch_immersed : ∀ a b, ¬ e.IsImmersedAt t a → e.shadow t b = e.shadow t a → b ≠ a →
    e.IsImmersedAt t b
  /-- At a triple point any two sheets cross transversely. -/
  pairwise : ∀ p : Fin 3 → M, e.IsMultiple t p →
    cross₃ (e.normal t (p 0)) (e.normal t (p 1)) ≠ 0
  /-- Where the curve of triple points is not transverse to the time, it is a curve. -/
  turn_curve : ∀ p : Fin 3 → M, e.IsMultiple t p →
    det₃ (e.normal t (p 0)) (e.normal t (p 1)) (e.normal t (p 2)) = 0 →
    ∀ z : Fin 3 → E2,
      ¬ ∀ i j, e.shadowDeriv t (p i) (z i) + e.shadowVelocity t (p i) =
        e.shadowDeriv t (p j) (z j) + e.shadowVelocity t (p j)
  /-- The curve of triple points turns nondegenerately in time. -/
  turn_nondegenerate : ∀ p : Fin 3 → M, e.IsMultiple t p → ∀ w : Fin 3 → E2, w ≠ 0 →
    (∀ i j, e.shadowDeriv t (p i) (w i) = e.shadowDeriv t (p j) (w j)) → ∀ z : Fin 3 → E2,
      ¬ ∀ i j, e.shadowDeriv t (p i) (z i) + e.shadowSecond t (p i) (w i) =
        e.shadowDeriv t (p j) (z j) + e.shadowSecond t (p j) (w j)
  /-- Any three of four sheets through one point cross transversely. -/
  quadruple_triple : ∀ p : Fin 4 → M, e.IsMultiple t p →
    det₃ (e.normal t (p 0)) (e.normal t (p 1)) (e.normal t (p 2)) ≠ 0
  /-- A quadruple point is passed at non-zero speed. -/
  quadruple_speed : ∀ p : Fin 4 → M, e.IsMultiple t p → ∀ z : Fin 4 → E2,
    ¬ ∀ i j, e.shadowDeriv t (p i) (z i) + e.shadowVelocity t (p i) =
      e.shadowDeriv t (p j) (z j) + e.shadowVelocity t (p j)
  /-- No five sheets meet. -/
  no_quintuple : ∀ p : Fin 5 → M, ¬ e.IsMultiple t p

/-- An ambient isotopy of four-space that carries the member at time `0` along the family. -/
structure Ambient where
  /-- The homeomorphism at a time. -/
  toHomeo : ℝ → E4 ≃ₜ E4
  /-- It is continuous in time and point. -/
  continuous_uncurry : Continuous fun p : ℝ × E4 => toHomeo p.1 p.2
  /-- So is its inverse. -/
  continuous_symm : Continuous fun p : ℝ × E4 => (toHomeo p.1).symm p.2
  /-- It carries the family along. -/
  apply_eq : ∀ t a, toHomeo t (e.toFun 0 a) = e.toFun t a

theorem IsRegularAt.no_quintuple {t : ℝ} (h : e.IsRegularAt t) (p : Fin 5 → M) :
    ¬ e.IsMultiple t p := fun hp =>
  h.no_quadruple (p ∘ Fin.castSucc)
    ⟨hp.1.comp (Fin.castSucc_injective _), fun i j => hp.2 _ _⟩

end Family

end SurfaceKnot

import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Nice surfaces

A nice surface may fail to be fine only in ways that a path of surfaces cannot avoid: cubic
critical points, critical points with a vertical tangent plane, sheets over critical points,
contacts of projected slices of order at most two and coincidences in time. Every other
degeneration asks more equations of a point or of a pair of points than a path of surfaces has
unknowns.

## Main definitions

* `LinkCobordism.IsParamAt`, `LinkCobordism.IsLevelCurveAt`: germs of parametrisations of the
  surface and of curves in its slices;
* `LinkCobordism.IsNice`: the conditions on a surface.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- A smooth immersed parametrisation of the surface near a point. -/
structure IsParamAt (p : SpaceTime) (f : ℝ × ℝ → SpaceTime) : Prop where
  /-- The parametrisation is smooth. -/
  contDiffAt : ContDiffAt ℝ ∞ f 0
  /-- It passes through the point. -/
  apply_zero : f 0 = p
  /-- It is an immersion. -/
  injective : Function.Injective (fderiv ℝ f 0)
  /-- It runs in the surface. -/
  eventually_mem : ∀ᶠ y in 𝓝 0, f y ∈ T.carrier

/-- A smooth regular curve in the surface through a point whose time is constant to order `n`. -/
structure IsLevelCurveAt (p : SpaceTime) (n : ℕ) (c : ℝ → SpaceTime) : Prop where
  /-- The curve is smooth. -/
  contDiffAt : ContDiffAt ℝ ∞ c 0
  /-- It passes through the point. -/
  apply_zero : c 0 = p
  /-- It is regular. -/
  deriv_ne : deriv c 0 ≠ 0
  /-- It runs in the surface. -/
  eventually_mem : ∀ᶠ s in 𝓝 0, c s ∈ T.carrier
  /-- The time stands still to order `n`. -/
  time_eq : ∀ j, 1 ≤ j → j ≤ n → (iteratedDeriv j c 0).2 = 0

/-- A point is the only one of the surface over its place at its time. -/
def IsAloneInFibre (p : SpaceTime) : Prop :=
  ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p

/-- The Hessian of the time in a parametrisation. -/
def timeHessian (f : ℝ × ℝ → SpaceTime) : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ fun y => (f y).2) 0

/-- The place and the time in a parametrisation. -/
def placeTime (f : ℝ × ℝ → SpaceTime) (y : ℝ × ℝ) : (ℝ × ℝ) × ℝ := (shadowPoint (f y), (f y).2)

/-- A nice surface. -/
structure IsNice : Prop where
  /-- The picture at the start. -/
  generic_zero : T.IsGenericOver 0 univ
  /-- The picture at the end. -/
  generic_one : T.IsGenericOver 1 univ
  /-- In a degenerate direction at a critical point the time has a cubic term, and the Hessian is
  not zero. -/
  critical_cubic : ∀ p, T.IsCriticalPoint p → ∀ f, T.IsParamAt p f → ∀ v ≠ 0,
    timeHessian f v = 0 →
      timeHessian f ≠ 0 ∧ iteratedDeriv 3 (fun s : ℝ => (f (s • v)).2) 0 ≠ 0
  /-- A critical point with a vertical tangent vector is non-degenerate, its tangent plane is seen
  as a line, and the time is not flat along the vertical vector. -/
  vertical_critical : ∀ p, T.IsCriticalPoint p → ¬ T.HasNoVerticalTangent p →
    T.IsNondegenerateCriticalPoint p ∧ (∃ w ∈ tangentSpan T.carrier p, shadowPoint w ≠ 0) ∧
      (∀ c, T.IsLevelCurveAt p 1 c → shadowPoint (deriv c 0) = 0 →
        (iteratedDeriv 2 c 0).2 ≠ 0) ∧ T.IsAloneInFibre p
  /-- At a critical point with a vertical tangent vector the map to place and time has a
  cross-cap. -/
  cross_cap : ∀ p, T.IsCriticalPoint p → ∀ f, T.IsParamAt p f → ∀ v w, v ≠ 0 →
    shadowPoint (fderiv ℝ f 0 v) = 0 → shadowPoint (fderiv ℝ f 0 w) ≠ 0 →
      LinearIndependent ℝ ![fderiv ℝ (placeTime f) 0 w,
        fderiv ℝ (fderiv ℝ (placeTime f)) 0 v v, fderiv ℝ (fderiv ℝ (placeTime f)) 0 v w]
  /-- A degenerate critical point is alone over its place. -/
  degenerate_critical : ∀ p, T.IsCriticalPoint p → ¬ T.IsNondegenerateCriticalPoint p →
    T.IsAloneInFibre p
  /-- Over a critical point the other sheets are regular and nowhere vertical. -/
  over_critical : ∀ p, T.IsCriticalPoint p → ∀ q ∈ T.carrier, q ≠ p → q.2 = p.2 →
    shadowPoint q = shadowPoint p → ¬ T.IsCriticalPoint q ∧ T.HasNoVerticalTangent q
  /-- Where a projected slice stops it turns back. -/
  cusp : ∀ p c, T.IsLevelCurveAt p 2 c → shadowPoint (deriv c 0) = 0 →
    shadowPoint (iteratedDeriv 2 c 0) ≠ 0
  /-- Two branches of a projected slice have contact of order at most two. -/
  contact : ∀ p q c d, T.IsLevelCurveAt p 3 c → T.IsLevelCurveAt q 3 d → p ≠ q → p.2 = q.2 →
    shadowPoint p = shadowPoint q →
      ∃ j, 1 ≤ j ∧ j ≤ 3 ∧
        shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0)

end LinkCobordism

end Canon

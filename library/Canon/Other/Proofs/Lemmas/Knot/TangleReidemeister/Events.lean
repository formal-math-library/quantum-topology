import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Motion

/-!
# The three events of a motion of tangles

In general position the projection of a moving tangle fails to be generic at isolated times only,
over a single point of the open strip, by a nondegenerate cusp, a nondegenerate tangency or a
triple point.
-/

noncomputable section

open Set
open scoped ContDiff
open Canon.Link (planeCross)

namespace Canon.Tangle.Motion

variable {n m : ℕ} {T : Tangle n m} (H : T.Motion)

/-- The projection of a component as a function of time and parameter. -/
def plane (c : T.Component) (z : ℝ × ℝ) : ℝ × ℝ := frontProjection (H.curve c z)

lemma contDiff_plane (c : T.Component) : ContDiff ℝ ∞ (H.plane c) :=
  frontProjection.contDiff.comp (H.contDiff c)

lemma partialParam_plane (c : T.Component) (τ t : ℝ) :
    partialParam (H.plane c) (τ, t) = frontProjection (deriv (fun s => H.curve c (τ, s)) t) := by
  rw [(hasDerivAt_param ((H.contDiff c).differentiable (by simp) (τ, t))).deriv]
  exact partialParam_clm frontProjection ((H.contDiff c).differentiable (by simp) _)

/-- The parameters in the unit interval of the points given by `a` at time `τ`. -/
def eventSet {k : ℕ} (τ : ℝ) (a : Fin k → T.Component × ℝ) (c : T.Component) : Set ℝ :=
  {t | t ∈ Icc (0 : ℝ) 1 ∧ ∃ l, H.curve c (τ, t) = H.curve (a l).1 (τ, (a l).2)}

/-- At time `τ` the parameters `a` name distinct points over one point of the plane, no other
parameter lies over it, and the projection is generic off them. -/
structure IsEventAt {k : ℕ} (τ : ℝ) (a : Fin k → T.Component × ℝ) : Prop where
  time_mem : τ ∈ Ioo (0 : ℝ) 1
  mem : ∀ l, (a l).2 ∈ Icc (0 : ℝ) 1
  arc_mem : ∀ l i, (a l).1 = .inl i → (a l).2 ∈ Ioo (0 : ℝ) 1
  injective : ∀ l l', H.curve (a l).1 (τ, (a l).2) = H.curve (a l').1 (τ, (a l').2) → l = l'
  meets : ∀ l l', H.plane (a l).1 (τ, (a l).2) = H.plane (a l').1 (τ, (a l').2)
  mem_eventSet : ∀ l c, ∀ t ∈ Icc (0 : ℝ) 1, H.plane c (τ, t) = H.plane (a l).1 (τ, (a l).2) →
    t ∈ H.eventSet τ a c
  genericOff : T.IsGenericOff (fun c t => H.curve c (τ, t)) (H.eventSet τ a)

/-- At time `τ` the only defect is a cusp at `x`, which unfolds with nonzero speed. -/
structure IsCuspAt (τ : ℝ) (x : T.Component × ℝ) : Prop where
  event : H.IsEventAt τ ![x]
  eq_zero : partialParam (H.plane x.1) (τ, x.2) = 0
  third_ne : planeCross (partialParam (partialParam (H.plane x.1)) (τ, x.2))
    (partialParam (partialParam (partialParam (H.plane x.1))) (τ, x.2)) ≠ 0
  speed_ne : planeCross (partialParam (partialParam (H.plane x.1)) (τ, x.2))
    (partialTime (partialParam (H.plane x.1)) (τ, x.2)) ≠ 0

/-- At time `τ` the only defect is a simple tangency at `a` and `b` of branches that separate
with nonzero speed. -/
structure IsTangencyAt (τ : ℝ) (a b : T.Component × ℝ) : Prop where
  event : H.IsEventAt τ ![a, b]
  left_ne : partialParam (H.plane a.1) (τ, a.2) ≠ 0
  right_ne : partialParam (H.plane b.1) (τ, b.2) ≠ 0
  curvature_ne : ∃ c : ℝ,
    partialParam (H.plane a.1) (τ, a.2) = c • partialParam (H.plane b.1) (τ, b.2) ∧
      planeCross (partialParam (H.plane b.1) (τ, b.2))
        (partialParam (partialParam (H.plane a.1)) (τ, a.2) -
          c ^ 2 • partialParam (partialParam (H.plane b.1)) (τ, b.2)) ≠ 0
  speed_ne : planeCross (partialParam (H.plane b.1) (τ, b.2))
    (partialTime (H.plane a.1) (τ, a.2) - partialTime (H.plane b.1) (τ, b.2)) ≠ 0

/-- At time `τ` the only defect is a point where three transversal branches meet, numbered from
the eye, and this point does not persist to first order. -/
structure IsTripleAt (τ : ℝ) (a : Fin 3 → T.Component × ℝ) : Prop where
  event : H.IsEventAt τ a
  cross_ne : ∀ l l', l ≠ l' → planeCross (partialParam (H.plane (a l).1) (τ, (a l).2))
    (partialParam (H.plane (a l').1) (τ, (a l').2)) ≠ 0
  over : ∀ l l', l < l' → H.curve (a l).1 (τ, (a l).2) 1 < H.curve (a l').1 (τ, (a l').2) 1
  speed_ne : ¬ ∃ α : Fin 3 → ℝ, ∀ l,
    partialTime (H.plane (a l).1) (τ, (a l).2) +
        α l • partialParam (H.plane (a l).1) (τ, (a l).2) =
      partialTime (H.plane (a 0).1) (τ, (a 0).2) +
        α 0 • partialParam (H.plane (a 0).1) (τ, (a 0).2)

/-- Every time is generic or one of the three events. -/
def IsInGeneralPosition : Prop :=
  ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (H.member hτ).IsGeneric ∨ (∃ x, H.IsCuspAt τ x) ∨
    (∃ a b, H.IsTangencyAt τ a b) ∨ ∃ a, H.IsTripleAt τ a

end Canon.Tangle.Motion

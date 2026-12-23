import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular

/-!
# The three events of a moving link

In general position the projection of a moving link fails to be generic at isolated times only,
by one nondegenerate cusp, one nondegenerate tangency or one triple point. These are the times of
the three Reidemeister moves.
-/

noncomputable section

open Set

namespace Canon

namespace CurveFamily

variable (F : CurveFamily)

/-- At time `τ₀` the only defect of the projection is a cusp at `x`, which unfolds with nonzero
speed. -/
structure IsCuspAt (τ₀ : ℝ) (x : Fin F.numComponents × ℝ) : Prop where
  eq_zero : partialParam (F.plane x.1) (τ₀, x.2) = 0
  sameParam : ∀ p : Fin F.numComponents × ℝ,
    partialParam (F.plane p.1) (τ₀, p.2) = 0 → SameParam x p
  third_ne : Link.planeCross (partialParam (partialParam (F.plane x.1)) (τ₀, x.2))
    (partialParam (partialParam (partialParam (F.plane x.1))) (τ₀, x.2)) ≠ 0
  speed_ne : Link.planeCross (partialParam (partialParam (F.plane x.1)) (τ₀, x.2))
    (partialTime (partialParam (F.plane x.1)) (τ₀, x.2)) ≠ 0
  not_isMeeting : ∀ q, ¬ F.IsMeeting τ₀ x q
  cross_ne : ∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q ≠ 0
  noTriple : F.HasNoTriple τ₀

/-- At time `τ₀` the only defect of the projection is a simple tangency of the branches at `a`
and `b`, which separate with nonzero speed. -/
structure IsTangencyAt (τ₀ : ℝ) (a b : Fin F.numComponents × ℝ) : Prop where
  immersed : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0
  isMeeting : F.IsMeeting τ₀ a b
  cross_eq_zero : F.cross τ₀ a b = 0
  sameParam : ∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q = 0 →
    SameParam a p ∧ SameParam b q ∨ SameParam b p ∧ SameParam a q
  curvature_ne : ∀ c : ℝ,
    partialParam (F.plane a.1) (τ₀, a.2) = c • partialParam (F.plane b.1) (τ₀, b.2) →
      Link.planeCross (partialParam (F.plane b.1) (τ₀, b.2))
        (partialParam (partialParam (F.plane a.1)) (τ₀, a.2) -
          c ^ 2 • partialParam (partialParam (F.plane b.1)) (τ₀, b.2)) ≠ 0
  speed_ne : Link.planeCross (partialParam (F.plane b.1) (τ₀, b.2))
    (partialTime (F.plane a.1) (τ₀, a.2) - partialTime (F.plane b.1) (τ₀, b.2)) ≠ 0
  noTriple : F.HasNoTriple τ₀

/-- At time `τ₀` the only defect of the projection is a point where three transversal branches
`a`, `b` and `c`, from top to bottom, meet, and this point does not persist to first order. -/
structure IsTripleAt (τ₀ : ℝ) (a b c : Fin F.numComponents × ℝ) : Prop where
  immersed : ∀ i t, partialParam (F.plane i) (τ₀, t) ≠ 0
  cross_ne : ∀ p q, F.IsMeeting τ₀ p q → F.cross τ₀ p q ≠ 0
  isMeeting_top_middle : F.IsMeeting τ₀ a b
  isMeeting_top_bottom : F.IsMeeting τ₀ a c
  isMeeting_middle_bottom : F.IsMeeting τ₀ b c
  middle_lt_top : F.height b.1 (τ₀, b.2) < F.height a.1 (τ₀, a.2)
  bottom_lt_middle : F.height c.1 (τ₀, c.2) < F.height b.1 (τ₀, b.2)
  sameParam : ∀ p q r, F.IsMeeting τ₀ p q → F.IsMeeting τ₀ p r → ¬ SameParam q r →
    SameParam a p ∨ SameParam b p ∨ SameParam c p
  sameParam_of_isMeeting : ∀ q, F.IsMeeting τ₀ a q → SameParam b q ∨ SameParam c q
  speed_ne : ¬ ∃ α β γ : ℝ,
    partialTime (F.plane a.1) (τ₀, a.2) + α • partialParam (F.plane a.1) (τ₀, a.2) =
        partialTime (F.plane b.1) (τ₀, b.2) + β • partialParam (F.plane b.1) (τ₀, b.2) ∧
      partialTime (F.plane a.1) (τ₀, a.2) + α • partialParam (F.plane a.1) (τ₀, a.2) =
        partialTime (F.plane c.1) (τ₀, c.2) + γ • partialParam (F.plane c.1) (τ₀, c.2)

/-- Every time is a time of general position or of one of the three events. -/
def IsInGeneralPosition : Prop :=
  ∀ τ, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric ∨ τ ∈ Ioo (0 : ℝ) 1 ∧
    ((∃ x, F.IsCuspAt τ x) ∨ (∃ a b, F.IsTangencyAt τ a b) ∨ ∃ a b c, F.IsTripleAt τ a b c)

end CurveFamily

end Canon

/-
Marked diagrams in the plane and plane diagrams: the two translations are inverse to each other.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.PlaneDiagram.Basic
import Canon.Lemmas.Links3.Proofs.MarkedDiagram.Corners
import Canon.Other.Proofs.Lemmas.Knot.MarkedPlane
import Canon.Published3.LinkDiagram.PlaneOfMarked

/-!
# Marked diagrams in the plane

`Published3.planeOfMarked` makes a plane diagram from a marked diagram,
`Canon.PlaneDiagram.toMarked` a marked diagram from a plane diagram.  The first reads a marked
corner, the second marks the pair of opposite corners that contains it.

## Main results

* `Published3.Links.MarkedDiagram.toMarked_planeOfMarked`: the second translation undoes the first.
-/

open SharedLemmasB.PlaneDiagram
open scoped Manifold

namespace Published3.Links.MarkedDiagram

variable {n : ℕ}

/-- **Plane diagrams as marked diagrams.**  Let `D` be the plane diagram that the marked diagram `M`
stands for.  The marked diagram of `D`, read with period one in `ℝ × ℝ`, has the curves of `M`, and
its marked pairs of opposite corners are those that contain the marked corners of `M`. -/
theorem toMarked_planeOfMarked (M : Diagram.MarkedDiagram 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    (EuclideanSpace ℝ (Fin 2)) n) :
    (∀ i t, (toPeriodOne (planeOfMarked M)).toMarked.curve i t =
      coordPair ((toPair M).curve i t)) ∧
    ∀ p q : Fin n × ℝ, (toPeriodOne (planeOfMarked M)).toMarked.IsMarked p q ↔
      (toPair M).IsMarked p q := by
  refine ⟨fun i t => rfl, fun p q => (and_congr_left' (and_congr_left'
    coordPair.injective.eq_iff)).trans (and_congr_right fun (h : M p.1 (angle p.2) =
      M q.1 (angle q.2) ∧ ¬ Canon.SameParam p q) => ?_)⟩
  have hne := mt sameParam_angle.1 h.2
  have h0 : Diagram.planeDet (deriv (M p.1) (angle p.2)) (deriv (M q.1) (angle q.2)) ≠ 0 :=
    (planeOfMarked M).planeDet_deriv_ne_zero h.1 hne
  have ho : (toPeriodOne (planeOfMarked M)).IsOver p.1 p.2 ↔ 0 < Diagram.planeDet
      (M.aheadSign p.1 (angle p.2) • deriv (M p.1) (angle p.2))
      (M.aheadSign q.1 (angle q.2) • deriv (M q.1) (angle q.2)) :=
    exists_planeDet_pos_iff M h.1 hne
  have hp : (toPeriodOne (planeOfMarked M)).IsPositiveCrossing p q ↔ 0 < Diagram.planeDet
      (deriv (M p.1) (angle p.2)) (deriv (M q.1) (angle q.2)) := by
    have h1 : ∀ r : Fin n × ℝ, deriv ((toPeriodOne (planeOfMarked M)).curve r.1) r.2 =
        (2 * Real.pi) • coordPair (deriv (M r.1) (angle r.2)) := fun r =>
      deriv_coordPair_comp (planeOfMarked M) r.1 r.2
    have h2 : ∀ u v : EuclideanSpace ℝ (Fin 2), Canon.Link.planeCross
        ((2 * Real.pi) • coordPair u) ((2 * Real.pi) • coordPair v) =
          (2 * Real.pi) ^ 2 * Diagram.planeDet u v := fun u v => by
      rw [← coordPair.symm_apply_apply u, ← coordPair.symm_apply_apply v, planeDet_coordPair_symm]
      simp only [Canon.Link.planeCross, ContinuousLinearEquiv.apply_symm_apply, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul]
      ring
    show 0 < Canon.Link.planeCross (deriv ((toPeriodOne (planeOfMarked M)).curve p.1) p.2)
      (deriv ((toPeriodOne (planeOfMarked M)).curve q.1) q.2) ↔ _
    rw [h1, h1, h2]
    exact mul_pos_iff_of_pos_left (by positivity)
  have hd : ∀ (a b : ℝ) (v w : EuclideanSpace ℝ (Fin 2)),
      Diagram.planeDet (a • v) (b • w) = a * b * Diagram.planeDet v w := fun a b v w => by
    simp only [Diagram.planeDet, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [ho, hp, hd]
  unfold Diagram.MarkedDiagram.aheadSign
  rcases h0.lt_or_gt with h0 | h0 <;> by_cases hi : M.IsAhead p.1 (angle p.2) <;>
    by_cases hj : M.IsAhead q.1 (angle q.2) <;> simp [hi, hj, h0, h0.le]

end Published3.Links.MarkedDiagram

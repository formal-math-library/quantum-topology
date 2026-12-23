import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Knot.Surface.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Knot.PlaneDiagram

/-!
# Plane diagrams as marked diagrams

At a crossing of a plane diagram the corners swept by the upper branch turning anticlockwise
towards the lower one are marked. Moves in round discs become moves of marked diagrams.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon

namespace PlaneDiagram

variable (D : PlaneDiagram)

/-- In the plane the velocity is the derivative. -/
lemma curveVelocity_curve (i : Fin D.numComponents) (t : ℝ) :
    curveVelocity 𝓘(ℝ, ℝ × ℝ) (D.curve i) t = deriv (D.curve i) t := by
  rw [curveVelocity, mfderiv_eq_fderiv]
  exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := D.curve i) (x := t)

lemma planeCross_comm (u v : ℝ × ℝ) : Link.planeCross v u = -Link.planeCross u v := by
  simp [Link.planeCross]
  ring

lemma linearIndependent_of_planeCross {u v : ℝ × ℝ} (h : Link.planeCross u v ≠ 0) :
    LinearIndependent ℝ ![u, v] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ?_
  have h₁ : a * u.1 + b * v.1 = 0 := congrArg Prod.fst hab
  have h₂ : a * u.2 + b * v.2 = 0 := congrArg Prod.snd hab
  simp only [Link.planeCross] at h
  exact ⟨(mul_eq_zero.1 (by linear_combination v.2 * h₁ - v.1 * h₂ :
      a * (u.1 * v.2 - u.2 * v.1) = 0)).resolve_right h,
    (mul_eq_zero.1 (by linear_combination u.1 * h₂ - u.2 * h₁ :
      b * (u.1 * v.2 - u.2 * v.1) = 0)).resolve_right h⟩

lemma curve_eq_of_sameParam {p q : Fin D.numComponents × ℝ} (h : SameParam p q) :
    D.curve p.1 p.2 = D.curve q.1 q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk]
  simpa using ((D.periodic p.1).int_mul k p.2).symm

lemma deriv_eq_of_sameParam {p q : Fin D.numComponents × ℝ} (h : SameParam p q) :
    deriv (D.curve p.1) p.2 = deriv (D.curve q.1) q.2 := by
  obtain ⟨h₁, k, hk⟩ := h
  rw [← h₁, hk, ← deriv_comp_add_const]
  exact congrArg (deriv · p.2) (funext fun u => by simpa using ((D.periodic p.1).int_mul k u).symm)

/-- The marked diagram of a plane diagram. -/
def toMarked : MarkedDiagram 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) where
  numComponents := D.numComponents
  curve := D.curve
  IsMarked p q := (D.curve p.1 p.2 = D.curve q.1 q.2 ∧ ¬SameParam p q) ∧
    (D.IsOver p.1 p.2 ↔ D.IsPositiveCrossing p q)
  finrank_eq := Module.finrank_prod.trans (by rw [Module.finrank_self])
  smooth i := (D.smooth i).contMDiff
  periodic := D.periodic
  velocity_ne_zero i t := by
    rw [D.curveVelocity_curve]
    exact D.deriv_ne_zero i t
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  no_triple := D.no_triple
  transverse p q h hne := by
    rw [D.curveVelocity_curve, D.curveVelocity_curve]
    exact linearIndependent_of_planeCross (D.transverse p q h hne)
  marked_symm p q := fun ⟨⟨h, hne⟩, hm⟩ => by
    have hne' : ¬SameParam q p := fun h' => hne h'.symm
    refine ⟨⟨h.symm, hne'⟩, ?_⟩
    have ho := D.over_iff q p h.symm hne'
    have hc := D.transverse p q h hne
    rw [IsPositiveCrossing] at hm ⊢
    rw [ho, hm, planeCross_comm (deriv (D.curve p.1) p.2) (deriv (D.curve q.1) q.2), neg_pos,
      not_lt]
    exact hc.le_iff_lt
  marked_congr p q p' q' hp hq := fun ⟨⟨h, hne⟩, hm⟩ => by
    refine ⟨⟨((D.curve_eq_of_sameParam hp).symm.trans h).trans (D.curve_eq_of_sameParam hq),
      fun h' => hne (hp.trans (h'.trans hq.symm))⟩, ?_⟩
    rw [← D.isOver_congr hp, hm, IsPositiveCrossing, IsPositiveCrossing,
      D.deriv_eq_of_sameParam hp, D.deriv_eq_of_sameParam hq]
  marked_double _ _ h := h.1

lemma toMarked_isMarked {p q : Fin D.numComponents × ℝ} (h : D.toMarked.IsDouble p q) :
    D.toMarked.IsMarked p q ↔ (D.IsOver p.1 p.2 ↔ D.IsPositiveCrossing p q) :=
  and_iff_right h

end PlaneDiagram

end Canon

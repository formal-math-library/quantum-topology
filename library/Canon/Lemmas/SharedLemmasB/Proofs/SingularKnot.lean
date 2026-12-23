/-
Singular knots given on the circle and by a curve of period one are the same.
-/
import Canon.Bridge.Proofs.Knot.VassilievOrder
import Canon.Lemmas.Knot.SingularKnotFields
import Canon.Topology.Knot.FiniteType.SingularKnot

/-!
# The two definitions of a singular knot agree

A `SingularKnot` is a map of the unit circle; a `Canon.SingularKnot` is a curve of period one.  The
change of parameter `t ↦ exp (2πit)` is a bijection between them which keeps the double points.
-/

open Real
open scoped Manifold ContDiff

namespace SharedLemmasB

/-- Two parameters give one point of the unit circle exactly when they differ by an integer. -/
theorem circleExp_two_pi_mul_eq_iff (s t : ℝ) :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ (s : UnitAddCircle) = t := by
  rw [Manifold.circleExp_eq_iff_sub, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  have hπ : 2 * π ≠ 0 := by positivity
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · rw [zsmul_eq_mul, mul_one]
    refine (mul_left_cancel₀ hπ ?_).symm
    linear_combination h
  · rw [zsmul_eq_mul, mul_one] at h
    linear_combination (-(2 * π)) * h

/-- The curve of period one of a singular knot given on the circle is a singular knot of period
one, and there is only one with this curve. -/
theorem existsUnique_periodOne_singularKnot (K : SingularKnot) :
    ∃! S : Canon.SingularKnot, ∀ t, S.toFun t = K.toFun (Circle.exp (2 * π * t)) := by
  obtain ⟨k, L, hL⟩ := (Knot.hasOnlyDoublePoints_iff_exists_singularLink
    (Manifold.contMDiff_circle_of_contDiff_comp_exp K.contDiff')).1
      (Knot.hasOnlyDoublePoints_of_comp_circleExp K.contDiff' K.deriv_ne_zero' K.isDoublePoint')
  refine ⟨L.toPeriodOneSingularKnot, fun t => hL _, fun S hS => ?_⟩
  have h : S.toFun = L.toPeriodOneSingularKnot.toFun := funext fun t => (hS t).trans (hL _).symm
  cases S
  cases h
  rfl

/-- Every singular knot of period one is the curve of exactly one singular knot on the circle. -/
theorem existsUnique_circle_singularKnot (S : Canon.SingularKnot) :
    ∃! K : SingularKnot, ∀ t, S.toFun t = K.toFun (Circle.exp (2 * π * t)) := by
  obtain ⟨k, L, rfl⟩ := Knot.MarkedSingularLink.exists_toPeriodOneSingularKnot_eq S
  have hf := Manifold.contMDiff_circleDescent_of_contDiff (L.contDiff 0) (L.periodic 0)
  have h := L.hasOnlyDoublePoints_circleDescent
  refine ⟨⟨Manifold.circleDescent (L 0), Knot.contDiff_comp_circleExp hf,
    h.deriv_comp_circleExp_ne_zero (hf.mdifferentiable (by simp)),
    fun z w hzw hfz => h.2 _ ⟨z, w, hzw, rfl, hfz.symm⟩⟩,
    fun t => (Manifold.circleDescent_exp (L.periodic 0) _).symm, fun K hK => ?_⟩
  have h : K.toFun = Manifold.circleDescent (L 0) := funext fun z => by
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    have ht : t = 2 * π * ((2 * π)⁻¹ * t) := (mul_inv_cancel_left₀ (by positivity) t).symm
    rw [ht, ← hK, Manifold.circleDescent_exp (L.periodic 0)]
    rfl
  cases K
  cases h
  rfl

/-- Singular knots that correspond have the same double points. -/
theorem mem_doublePoints_iff_of_periodOne {S : Canon.SingularKnot} {K : SingularKnot}
    (h : ∀ t, S.toFun t = K.toFun (Circle.exp (2 * π * t))) (p : EuclideanSpace ℝ (Fin 3)) :
    p ∈ S.doublePoints ↔ p ∈ K.doublePoints := by
  rw [Canon.SingularKnot.mem_doublePoints]
  constructor
  · rintro ⟨s, t, hst, hs, ht⟩
    have hK := K.isDoublePoint' (Circle.exp (2 * π * s)) (Circle.exp (2 * π * t))
      (fun e => hst ((circleExp_two_pi_mul_eq_iff s t).1 e)) (by rw [← h, ← h, hs, ht])
    rwa [← h, hs] at hK
  · rintro ⟨z, w, hzw, hpre, -⟩
    have key : ∀ u : Circle, ∃ t : ℝ, Circle.exp (2 * π * t) = u := fun u => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      exact ⟨(2 * π)⁻¹ * t, by rw [mul_inv_cancel_left₀ (by positivity)]⟩
    obtain ⟨s, rfl⟩ := key z
    obtain ⟨t, rfl⟩ := key w
    refine ⟨s, t, fun e => hzw ((circleExp_two_pi_mul_eq_iff s t).2 e), ?_, ?_⟩
    · rw [h]
      exact hpre.ge (Set.mem_insert _ _)
    · rw [h]
      exact hpre.ge (Set.mem_insert_of_mem _ (Set.mem_singleton _))

end SharedLemmasB

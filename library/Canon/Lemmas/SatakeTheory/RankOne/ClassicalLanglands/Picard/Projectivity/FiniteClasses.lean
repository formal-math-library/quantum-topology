import Canon.Lemmas.ClassicalLanglands.Picard.AbelJacobi.Effective
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.CechBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# Bundles of bounded degree with a section vanishing in a given finite set

Up to isomorphism finitely many bundles of a given degree have a non-zero section whose zeros on
the overlap lie in a given finite set: such a section loses one zero at a time, at one of
finitely many points.
-/

open scoped TensorProduct

universe u

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve

open _root_.ClassicalLanglands.Picard

variable {k : Type u} [Field k] {C : TwoChartCurve k}

/-- The second chart has finitely many points off the overlap. -/
theorem finite_setOf_apply_s_eq_zero : {e : C.A₁ →ₐ[k] k | e C.s = 0}.Finite := by
  have hs : C.s ≠ 0 := fun h ↦ by
    have h1 := C.mul_eq_one
    rw [h, map_zero, mul_zero] at h1
    exact zero_ne_one h1
  have := finite_quotient_span_of_finite_aeval C.finite₁ hs
  have : Finite ((C.A₁ ⧸ Ideal.span {C.s}) →ₐ[k] k) :=
    Cardinal.lt_aleph0_iff_finite.1 ((cardinalMk_algHom k _ k).trans_lt Cardinal.natCast_lt_aleph0)
  refine (Set.finite_range fun φ : (C.A₁ ⧸ Ideal.span {C.s}) →ₐ[k] k ↦
    φ.comp (Ideal.Quotient.mkₐ k _)).subset fun e he ↦ ?_
  refine ⟨Ideal.Quotient.liftₐ _ e fun y hy ↦ ?_, Ideal.Quotient.liftₐ_comp _ _ _⟩
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  rw [map_mul, show e C.s = 0 from he, mul_zero]

end SatakeTheory.RankOne.ClassicalLanglands.Picard.TwoChartCurve

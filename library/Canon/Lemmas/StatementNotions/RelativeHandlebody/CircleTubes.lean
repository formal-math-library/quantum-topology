/-
The solid tori round the closed components of a framed tangle.
-/
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.JuxtaposedSurgery

/-!
# Tubes round closed components

The tube round a closed component, which is periodic in its parameter, is a map of the circle times
the disc: the point of the circle with the argument `x` has the parameter `x / (2 π)`.

## Main results

* `StatementNotions.circleTube_exp`, `StatementNotions.continuous_circleTube`,
  `StatementNotions.circleTube_injective`
-/

open FiniteTypeFoundations Metric Set Topology
open scoped Real unitInterval

noncomputable section

namespace StatementNotions

variable {g f k : ℕ} {S : FramedTangleB (g + f) k} {K : ArcIndex g f → ℝ × ℂ → Space}
  {J : Fin k → ℝ × ℂ → Space}

/-- The position of a point of the circle on a closed component. -/
theorem circleTube_exp (hT : AreTubesOf S K J) (j : Fin k) (u : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    J j ((Circle.exp (2 * π * u) : ℂ).arg / (2 * π), w) = J j (u, w) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * u)))
  rw [← hT.periodic j hw, ← hT.periodic j hw u, hm]
  have : (2 * π * u + m * (2 * π)) / (2 * π) = u + m := by
    field_simp
  rw [this, Int.fract_add_intCast]

theorem continuous_circleTube (hT : AreTubesOf S K J) (j : Fin k) :
    Continuous fun p : Circle × closedBall (0 : ℂ) 1 => J j ((p.1 : ℂ).arg / (2 * π), p.2) := by
  let π' : I × closedBall (0 : ℂ) 1 → Circle × closedBall (0 : ℂ) 1 := fun p =>
    (Circle.exp (2 * π * p.1), p.2)
  have hc : Continuous π' := by unfold π'; fun_prop
  have hs : Function.Surjective π' := fun ⟨c, w⟩ => by
    refine ⟨(⟨Int.fract ((c : ℂ).arg / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, w),
      Prod.ext (Eq.trans ?_ (Circle.exp_arg c)) rfl⟩
    refine Circle.exp_eq_exp.2 ⟨-⌊(c : ℂ).arg / (2 * π)⌋, ?_⟩
    show 2 * π * Int.fract ((c : ℂ).arg / (2 * π)) = _
    rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity)]
    push_cast
    ring
  refine (IsQuotientMap.of_compact_t2 hc hs).continuous_iff.2 ?_
  refine Continuous.congr (f := fun p : I × closedBall (0 : ℂ) 1 => J j ((p.1 : ℝ), (p.2 : ℂ)))
    ((hT.2.1 j).1.continuous.comp (by fun_prop)) fun p => ?_
  exact (circleTube_exp hT j p.1 ((mem_closedBall_zero_iff.1 p.2.2).trans one_le_two)).symm

theorem circleTube_injective (hT : AreTubesOf S K J) {i j : Fin k} {c d : Circle} {w v : ℂ}
    (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (e : J i ((c : ℂ).arg / (2 * π), w) = J j ((d : ℂ).arg / (2 * π), v)) :
    i = j ∧ c = d ∧ w = v := by
  have hw2 := hw.trans one_le_two
  have hv2 := hv.trans one_le_two
  rw [← hT.periodic i hw2, ← hT.periodic j hv2] at e
  have := hT.2.2.2.2.2.2.1 (x₁ := (i, Int.fract ((c : ℂ).arg / (2 * π)), w))
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hw2⟩
    (x₂ := (j, Int.fract ((d : ℂ).arg / (2 * π)), v))
    ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, hv2⟩ e
  simp only [Prod.mk.injEq] at this
  obtain ⟨h, h', h''⟩ := this
  refine ⟨h, ?_, h''⟩
  obtain ⟨m, hm⟩ := Int.fract_eq_fract.1 h'
  rw [← Circle.exp_arg c, ← Circle.exp_arg d]
  refine Circle.exp_eq_exp.2 ⟨m, ?_⟩
  field_simp at hm
  linarith

end StatementNotions

end

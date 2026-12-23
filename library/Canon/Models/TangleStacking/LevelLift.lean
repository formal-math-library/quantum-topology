import Canon.Models.TangleStacking.DegreeSign

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- The advance of the level lift over an interval of length `2π` is the same everywhere. -/
theorem level_lift_advance (ρ : Circle × I ≃ₜ Circle × I) (Θ : C(ℝ × I, ℝ))
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) (θ : ℝ) :
    Θ (θ + 2 * Real.pi, 0) - Θ (θ, 0) = Θ (2 * Real.pi, 0) - Θ (0, 0) := by
  have hD : Continuous fun x : ℝ => Θ (x + 2 * Real.pi, 0) - Θ (x, 0) :=
    (Θ.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)).sub
      (Θ.continuous.comp (continuous_id.prodMk continuous_const))
  have hZ : ∀ x : ℝ, ∃ n : ℤ, Θ (x + 2 * Real.pi, 0) - Θ (x, 0) = n * (2 * Real.pi) := by
    intro x
    have e : Circle.exp (Θ (x + 2 * Real.pi, 0)) = Circle.exp (Θ (x, 0)) := by
      rw [← hΘ, ← hΘ, Circle.exp_add_two_pi]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
    exact ⟨m, by rw [hm]; ring⟩
  have := eq_of_forall_mem hD hZ θ 0
  simpa only [zero_add] using this

/-- **The level lift is injective** when its degree is not zero. -/
theorem level_lift_injective (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    {c : ℝ} (hc : c ≠ 0) (hdeg : Θ (2 * Real.pi, 0) = Θ (0, 0) + c) :
    Function.Injective fun θ : ℝ => Θ (θ, 0) := by
  have hpi := Real.pi_pos
  have hper : Function.Periodic (fun θ : ℝ => Θ (θ, 0) - c / (2 * Real.pi) * θ)
      (2 * Real.pi) := by
    intro θ
    have h := level_lift_advance ρ Θ hΘ θ
    simp only
    have e : c / (2 * Real.pi) * (θ + 2 * Real.pi) = c / (2 * Real.pi) * θ + c := by
      field_simp
    rw [e]
    linarith
  intro θ θ' h
  simp only at h
  have e : ρ (Circle.exp θ, 0) = ρ (Circle.exp θ', 0) :=
    Prod.ext (by rw [hΘ, hΘ, h]) (by rw [hside, hside])
  have e' : Circle.exp θ = Circle.exp θ' := congrArg Prod.fst (ρ.injective e)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e'
  have hp := hper.int_mul m θ'
  rw [← hm, h] at hp
  have hcd : c / (2 * Real.pi) ≠ 0 := div_ne_zero hc (by positivity)
  have : c / (2 * Real.pi) * θ = c / (2 * Real.pi) * θ' := by linarith
  exact mul_left_cancel₀ hcd this

/-- The level lift is continuous. -/
theorem continuous_level_lift (Θ : C(ℝ × I, ℝ)) : Continuous fun θ : ℝ => Θ (θ, 0) :=
  Θ.continuous.comp (continuous_id.prodMk continuous_const)

/-- **Degree `+1`: the level lift is strictly increasing.** -/
theorem level_lift_strictMono (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (hdeg : Θ (2 * Real.pi, 0) = Θ (0, 0) + 2 * Real.pi) :
    StrictMono fun θ : ℝ => Θ (θ, 0) := by
  have hpi := Real.pi_pos
  refine ((continuous_level_lift Θ).strictMono_of_inj
    (level_lift_injective ρ hside Θ hΘ (by positivity) hdeg)).resolve_right fun ha => ?_
  have := ha (show (0 : ℝ) < 2 * Real.pi by positivity)
  simp only at this
  linarith

/-- **Degree `-1`: the level lift is strictly decreasing.** -/
theorem level_lift_strictAnti (ρ : Circle × I ≃ₜ Circle × I) (hside : ∀ z, (ρ (z, 0)).2 = 0)
    (Θ : C(ℝ × I, ℝ)) (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (hdeg : Θ (2 * Real.pi, 0) = Θ (0, 0) - 2 * Real.pi) :
    StrictAnti fun θ : ℝ => Θ (θ, 0) := by
  have hpi := Real.pi_pos
  have hdeg' : Θ (2 * Real.pi, 0) = Θ (0, 0) + -(2 * Real.pi) := by rw [hdeg]; ring
  refine ((continuous_level_lift Θ).strictMono_of_inj
    (level_lift_injective ρ hside Θ hΘ (by linarith) hdeg')).resolve_left fun hm => ?_
  have := hm (show (0 : ℝ) < 2 * Real.pi by positivity)
  simp only at this
  linarith

end TangleStacking

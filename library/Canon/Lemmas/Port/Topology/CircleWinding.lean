import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# The increase of a lift is constant under free homotopy of loops of the circle
-/

noncomputable section

open scoped unitInterval

namespace Circle

/-- Along a family of loops of the circle the increase of a lift to the line does not change. -/
theorem exists_lift_of_free_homotopy' (G : C(I × I, Circle)) (hG : ∀ t, G (t, 0) = G (t, 1))
    (L₀ : C(I, ℝ)) (h₀ : ∀ s, Circle.exp (L₀ s) = G (0, s)) :
    ∃ L₁ : C(I, ℝ), (∀ s, Circle.exp (L₁ s) = G (1, s)) ∧ L₁ 1 - L₁ 0 = L₀ 1 - L₀ 0 := by
  let K := Circle.isCoveringMap_exp.liftHomotopy G L₀ fun s => (h₀ s).symm
  have hK : ∀ p, Circle.exp (K p) = G p := fun p =>
    congr_fun (Circle.isCoveringMap_exp.liftHomotopy_lifts G L₀ fun s => (h₀ s).symm) p
  have hK₀ : ∀ s, K (0, s) = L₀ s :=
    Circle.isCoveringMap_exp.liftHomotopy_zero G L₀ fun s => (h₀ s).symm
  refine ⟨⟨fun s => K (1, s), by fun_prop⟩, fun s => hK _, ?_⟩
  have key : (fun t => K (t, 1) - K (t, 0)) = fun _ : I => L₀ 1 - L₀ 0 := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => ?_)
      0 (by simp [hK₀])
    have e1 : Circle.exp (L₀ 1 - L₀ 0) = 1 := by
      rw [Circle.exp_sub, h₀, h₀, hG, div_self']
    simp only [Function.comp_apply, e1]
    rw [Circle.exp_sub, hK, hK, hG, div_self']
  exact congr_fun key 1

/-- The loop at `1` that goes `k` times round the circle anticlockwise. -/
def powerLoop' (k : ℤ) : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * k * t)
  source' := by simp
  target' := by simp [mul_comm (2 * Real.pi) (k : ℝ)]

/-- A loop in the class of `powerLoop' k` has lifts increasing by `2πk`. -/
theorem exists_lift_of_powerLoop' {k : ℤ} {p : Path (1 : Circle) 1}
    (h : FundamentalGroup.fromPath (.mk p) = FundamentalGroup.fromPath (.mk (powerLoop' k))) :
    ∃ L : C(I, ℝ), (∀ s, Circle.exp (L s) = p s) ∧ L 1 - L 0 = 2 * Real.pi * k := by
  obtain ⟨F⟩ := Path.Homotopic.Quotient.exact h.symm
  obtain ⟨L, hL, hd⟩ := exists_lift_of_free_homotopy' F.toContinuousMap
    (fun t => by simp)
    ⟨fun s => 2 * Real.pi * k * s, by fun_prop⟩
    (fun s => by simp [powerLoop'])
  exact ⟨L, fun s => by simpa using hL s, by simpa using hd⟩

/-- The class of `powerLoop' k` is trivial only for `k = 0`. -/
theorem powerLoop_eq_one_iff' {k : ℤ} :
    FundamentalGroup.fromPath (.mk (powerLoop' k)) = 1 ↔ k = 0 := by
  constructor
  · intro h
    obtain ⟨L, hL, hd⟩ := exists_lift_of_powerLoop' (p := Path.refl 1) (k := k) h.symm
    have : (L : I → ℝ) = fun _ => L 0 :=
      Circle.isCoveringMap_exp.eq_of_comp_eq L.continuous continuous_const
        (funext fun s => by simp [hL]) 0 rfl
    rw [congr_fun this 1, sub_self] at hd
    simpa [Real.pi_ne_zero] using hd.symm
  · rintro rfl
    have : powerLoop' 0 = Path.refl 1 := by ext t; simp [powerLoop']
    rw [this]
    rfl

end Circle

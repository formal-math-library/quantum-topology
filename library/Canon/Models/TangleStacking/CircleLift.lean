import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.UnitInterval

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

variable {X : Type*}

/-- A map on `ℝ × ℝ`, read on `Circle × I` through the argument. -/
def circleLift (G : ℝ × ℝ → X) (p : Circle × I) : X := G (Complex.arg (p.1 : ℂ), (p.2 : ℝ))

/-- A `2π`-periodic map takes one value at two angles of one point of the circle. -/
theorem periodic_eq_of_exp_eq {G : ℝ × ℝ → X} (hper : ∀ θ s, G (θ + 2 * π, s) = G (θ, s))
    {a b : ℝ} (hab : Circle.exp a = Circle.exp b) (s : ℝ) : G (a, s) = G (b, s) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hab
  have hp : Function.Periodic (fun θ => G (θ, s)) (2 * π) := fun θ => hper θ s
  rw [hm]
  exact hp.int_mul m b

/-- The lift at `Circle.exp θ` is the map at `θ`. -/
theorem circleLift_exp {G : ℝ × ℝ → X} (hper : ∀ θ s, G (θ + 2 * π, s) = G (θ, s)) (θ : ℝ)
    (s : I) : circleLift G (Circle.exp θ, s) = G (θ, (s : ℝ)) :=
  periodic_eq_of_exp_eq hper (Circle.exp_arg _) _

/-- The lift of a continuous `2π`-periodic map is continuous. -/
theorem continuous_circleLift [TopologicalSpace X] {G : ℝ × ℝ → X} (hG : Continuous G)
    (hper : ∀ θ s, G (θ + 2 * π, s) = G (θ, s)) : Continuous (circleLift G) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z₀, s₀⟩
  have heq : circleLift G = fun p : Circle × I =>
      G (Complex.arg ((p.1 : ℂ) / z₀) + Complex.arg z₀, (p.2 : ℝ)) := by
    funext p
    apply periodic_eq_of_exp_eq hper
    have hc : ((p.1 : ℂ) / z₀) = ((p.1 / z₀ : Circle) : ℂ) := (Circle.coe_div _ _).symm
    rw [Circle.exp_add, hc, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, div_mul_cancel]
  rw [heq]
  have hz : ((z₀ : ℂ) / z₀) ∈ Complex.slitPlane := by
    rw [div_self (Circle.coe_ne_zero z₀)]
    exact Complex.one_mem_slitPlane
  have h1 : ContinuousAt (fun p : Circle × I => Complex.arg ((p.1 : ℂ) / z₀)) (z₀, s₀) :=
    ContinuousAt.comp (g := Complex.arg) (f := fun p : Circle × I => (p.1 : ℂ) / z₀)
      (Complex.continuousAt_arg hz)
      ((continuous_subtype_val.comp continuous_fst).div_const _).continuousAt
  exact hG.continuousAt.comp ((h1.add continuousAt_const).prodMk
    (continuous_subtype_val.comp continuous_snd).continuousAt)

end TangleStacking

/-
The Schwarzian derivative and the third derivative of a composite.
-/
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The Schwarzian derivative

## Main results

* `TopologicalRecursion.schwarzianOf`: the Schwarzian derivative in terms of the first
  derivative.
* `TopologicalRecursion.deriv_three_of_eventuallyEq`: the first three derivatives of a composite.
-/

noncomputable section

namespace TopologicalRecursion

open Filter
open scoped Topology

/-- The Schwarzian derivative at `z` of a function with derivative `g`. -/
def schwarzianOf (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  deriv (deriv g) z / g z - 3 / 2 * (deriv g z / g z) ^ 2

/-- The chain rule three times: for `f ∘ g = h` near `z`. -/
theorem deriv_three_of_eventuallyEq {f g h : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f (g z))
    (hg : AnalyticAt ℂ g z) (he : (fun w => f (g w)) =ᶠ[𝓝 z] h) :
    deriv f (g z) * deriv g z = deriv h z ∧
      deriv (deriv f) (g z) * deriv g z ^ 2 + deriv f (g z) * deriv (deriv g) z =
        deriv (deriv h) z ∧
      deriv (deriv (deriv f)) (g z) * deriv g z ^ 3 +
          3 * deriv (deriv f) (g z) * deriv g z * deriv (deriv g) z +
          deriv f (g z) * deriv (deriv (deriv g)) z = deriv (deriv (deriv h)) z := by
  have hd : ∀ {F : ℂ → ℂ} {w : ℂ}, AnalyticAt ℂ F w → HasDerivAt F (deriv F w) w :=
    fun h => h.differentiableAt.hasDerivAt
  have hnear : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ f (g w) ∧ AnalyticAt ℂ g w :=
    (hg.continuousAt.eventually hf.eventually_analyticAt).and hg.eventually_analyticAt
  have e1 : deriv h =ᶠ[𝓝 z] fun w => deriv f (g w) * deriv g w := by
    filter_upwards [hnear, he.eventually_nhds] with w hw hew
    rw [← Filter.EventuallyEq.deriv_eq hew]
    exact ((hd hw.1).comp w (hd hw.2)).deriv
  have d2 : ∀ w, AnalyticAt ℂ f (g w) → AnalyticAt ℂ g w →
      HasDerivAt (fun w => deriv f (g w) * deriv g w)
        (deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w) w :=
    fun w h1 h2 => (((hd h1.deriv).comp w (hd h2)).fun_mul (hd h2.deriv)).congr_deriv
      (by simp only [Function.comp_apply]; ring)
  have e2 : deriv (deriv h) =ᶠ[𝓝 z] fun w =>
      deriv (deriv f) (g w) * deriv g w ^ 2 + deriv f (g w) * deriv (deriv g) w := by
    filter_upwards [hnear, e1.eventually_nhds] with w hw hew
    rw [Filter.EventuallyEq.deriv_eq hew]
    exact (d2 w hw.1 hw.2).deriv
  refine ⟨e1.self_of_nhds.symm, e2.self_of_nhds.symm, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq e2]
  refine (HasDerivAt.deriv ?_).symm
  refine ((((hd hf.deriv.deriv).comp z (hd hg)).fun_mul ((hd hg.deriv).fun_pow 2)).fun_add
    (((hd hf.deriv).comp z (hd hg)).fun_mul (hd hg.deriv.deriv))).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

end TopologicalRecursion

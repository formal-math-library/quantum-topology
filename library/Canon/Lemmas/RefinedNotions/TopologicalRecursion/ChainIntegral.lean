/-
The integrals of the first form of the recursion over a chain of paths.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.StatementNotions.EynardOrantin.LowOrder

/-!
# The form `ω^0_3` over a chain

## Main result

* `RefinedNotions.TopologicalRecursion.sum_integralAlong_form_zero_three`: the integral of `ω^0_3` over
  a chain, through those of the Bergman kernel at the ramification points.
-/

noncomputable section

open EynardOrantin Supplements.RamifiedRoot TopologicalRecursion
open scoped Manifold

namespace RefinedNotions.TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {x ℓ : X → ℂ} {g d n : ℕ} {A B : Fin g → ℝ → X} {γ : Fin n → ℝ → X}

/-- The integral of `ω^0_3` in one of its points over a chain of paths: the sum over the
ramification points `a` of the products of the integral of the Bergman kernel at `a` and of its
values at the two other points, divided by `u'' v'`. -/
theorem sum_integralAlong_form_zero_three (S : SpectralCurve x ℓ A B d)
    (hv : ∀ a ∈ S.ramification, S.dv a ≠ 0) (hγ : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ k))
    (hγ' : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) 1, γ k t ∉ S.ramification) {p q : X}
    (hp : p ∉ S.ramification) (hq : q ∉ S.ramification) :
    ∑ k, integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) =
      ∑ a ∈ S.ramification, (∑ k, integralAlong (S.bergman a) (γ k)) * S.bergman p a *
        S.bergman q a / (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a) := by
  set c : X → ℂ := fun a => S.bergman p a * S.bergman q a /
    (deriv (chartCoeff S.du a) (extChartAt 𝓘(ℂ) a a) * S.dv a)
  have h1 (k) : integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) =
      ∑ a ∈ S.ramification, c a * integralAlong (S.bergman a) (γ k) := by
    have h2 : integralAlong (fun r => S.form 0 3 ![r, p, q]) (γ k) =
        ∫ t in (0 : ℝ)..1, ∑ a ∈ S.ramification, c a * formAlong (S.bergman a) (γ k) t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le zero_le_one] at ht
      have h3 := SpectralCurve.form_zero_three (S := S) hv (p := ![γ k t, p, q])
        (by simp [Fin.forall_fin_succ, hp, hq, hγ' k t ht])
      refine (congrArg (· * velocity (γ k) t) h3).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [c, formAlong, Matrix.cons_val, S.isNormalised.symm (γ k t) a]
      ring
    rw [h2, intervalIntegral.integral_finsetSum fun a ha => ?_]
    · exact Finset.sum_congr rfl fun a _ => intervalIntegral.integral_const_mul _ _
    · refine (continuousOn_formAlong (hγ k) fun t ht => ?_).intervalIntegrable.const_mul _
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact S.isNormalised.analyticAt _ _ (ne_of_mem_of_not_mem ha (hγ' k t ht)).symm
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.mul_sum]
  simp only [c]
  ring

end RefinedNotions.TopologicalRecursion

end

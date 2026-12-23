/-
The one-forms of the topological recursion are combinations of the polar forms.
-/
import Canon.Lemmas.Supplements.RamifiedRoot.PathKernel
import Canon.Lemmas.TopologicalRecursion.Symmetry.RootCoordinate

/-!
# The one-forms of the recursion and the polar forms

The Taylor coefficients of the Bergman kernel at a ramification point in a square root coordinate
are combinations of those in a chart.

## Main result

* `TopologicalRecursion.Symmetry.exists_evenForm_eq`: this combination.
-/

noncomputable section

open Set Supplements.RamifiedRoot
open scoped Topology Manifold

namespace TopologicalRecursion.Symmetry

/-- A Taylor coefficient in another coordinate is a combination of Taylor coefficients. -/
theorem exists_coeff_taylorSeries_comp {ψ g : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) : ∃ k : ℕ → ℂ, ∀ f, AnalyticAt ℂ f (ψ 0) →
      PowerSeries.coeff n (taylorSeries fun ζ => f (ψ ζ) * g ζ) =
        ∑ l ∈ Finset.range (n + 1), k l * taylorCoeff (ψ 0) l f := by
  induction n generalizing g with
  | zero =>
    refine ⟨fun _ => g 0, fun f _ => ?_⟩
    simp [taylorCoeff_zero, mul_comm]
  | succ n ih =>
    have hd : AnalyticAt ℂ (dslope ψ 0) 0 := analyticAt_dslope_self hψ
    obtain ⟨k, hk⟩ := ih (hd.fun_mul hg)
    refine ⟨fun l => Nat.casesOn l (PowerSeries.coeff (n + 1) (taylorSeries g)) k, fun f hf => ?_⟩
    have hf' : AnalyticAt ℂ (dslope f (ψ 0)) (ψ 0) := analyticAt_dslope_self hf
    have h1 : (fun ζ => f (ψ ζ) * g ζ) = fun ζ =>
        f (ψ 0) * g ζ + ζ * (dslope f (ψ 0) (ψ ζ) * (dslope ψ 0 ζ * g ζ)) := funext fun ζ => by
      have h2 := sub_smul_dslope f (ψ 0) (ψ ζ)
      have h3 := sub_smul_dslope ψ 0 ζ
      simp only [smul_eq_mul, sub_zero] at h2 h3
      linear_combination (-g ζ) * h2 - (g ζ * dslope f (ψ 0) (ψ ζ)) * h3
    have h2 : AnalyticAt ℂ (fun ζ => dslope f (ψ 0) (ψ ζ) * (dslope ψ 0 ζ * g ζ)) 0 :=
      (AnalyticAt.fun_comp hf' hψ).fun_mul (hd.fun_mul hg)
    have h3 : AnalyticAt ℂ (fun ζ : ℂ => ζ) 0 := analyticAt_id
    rw [h1, taylorSeries_add (analyticAt_const.fun_mul hg) (h3.fun_mul h2),
      taylorSeries_mul analyticAt_const hg, taylorSeries_mul h3 h2, taylorSeries_const,
      taylorSeries_id, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hk _ hf',
      Finset.sum_range_succ' _ (n + 1), taylorCoeff_zero]
    simp only [taylorCoeff_dslope hf]
    exact (add_comm _ _).trans (congrArg _ (mul_comm _ _))

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {x ℓ : X → ℂ} {A B : Fin g → ℝ → X} {d : ℕ}
  (S : EynardOrantin.SpectralCurve x ℓ A B d)

/-- **The one-forms of the recursion** are combinations of the polar forms. -/
theorem exists_evenForm_eq (i : S.ramification × ℕ) : ∃ (N : ℕ) (k : ℕ → ℂ), ∀ q ∉ S.ramification,
    evenForm S i q = ∑ l ∈ Finset.range N, k l * polarForm S.bergman i.1 l q := by
  obtain ⟨k, hk⟩ := exists_coeff_taylorSeries_comp (analyticAt_rootParam S i.1)
    (analyticAt_rootParam S i.1).deriv (2 * i.2)
  refine ⟨2 * i.2 + 1, k, fun q hq => ?_⟩
  have h1 := S.isNormalised.analyticAt i.1 q fun h => hq (h ▸ i.1.2)
  rw [rootParam_zero] at hk
  exact hk _ h1

/-- The one-forms are continuous along a path that meets no ramification point. -/
theorem continuousOn_evenForm (i : S.ramification × ℕ) {c : ℝ → X}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 c) {s : Set ℝ} (hS : ∀ t ∈ s, c t ∉ S.ramification) :
    ContinuousOn (formAlong (evenForm S i) c) s := by
  obtain ⟨N, k, hk⟩ := exists_evenForm_eq S i
  have h1 (l : ℕ) : ContinuousOn (formAlong (polarForm S.bergman i.1 l) c) s :=
    continuousOn_formAlong hc fun t ht =>
      analyticAt_polarForm S.isNormalised (ne_of_mem_of_not_mem i.1.2 (hS t ht)).symm l
  refine (continuousOn_finsetSum (Finset.range N) fun l _ => (h1 l).const_mul (k l)).congr
    fun t ht => ?_
  simp only [formAlong, hk _ (hS t ht), Finset.sum_mul, mul_assoc]

end TopologicalRecursion.Symmetry

end

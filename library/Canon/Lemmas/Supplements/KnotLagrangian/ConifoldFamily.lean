/-
The Kähler forms between the form of the cone and one of the resolved conifold.
-/
import Canon.Lemmas.Geometry.Conifold.ChartForms
import Canon.Lemmas.Geometry.Conifold.StandardForm

/-!
# The forms of the conifold transition

The conifold transition pulls a Kähler form `η` of the resolved conifold back to a form `ω₀ + β` of
`T^*S³ ∖ S³`.  For `0 < u ≤ 1` the form `ω₀ + u β` is the pullback of a Kähler form too: `η` is
mixed with the form of the cone.  For this one the area of the zero section is `u` times as large.

## Main results

* `Supplements.conifoldDiscrepancy_mix`: the pullback of the mixed form is `ω₀ + u β`.
* `Supplements.isAsymptoticToConeForm_mix`: it is asymptotic to the form of the cone.
* `Supplements.zeroSectionArea_mix`: the area of the zero section.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest
open scoped ContDiff

namespace Supplements

variable {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
  ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}

/-- Mixing a form with that of the cone divides the discrepancy. -/
theorem conifoldDiscrepancy_mix (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) (u : ℝ)
    {b : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hb : b ∈ regularSet) :
    conifoldDiscrepancy (fun x => (1 - u) • coneForm + u • η x) b =
      u • conifoldDiscrepancy η b := by
  have h := conifoldDiscrepancy_standardForm 0 b hb
  refine twoForm_ext fun v w => ?_
  replace h : conifoldDiscrepancy (standardForm 0) b ![v, w] = 0 := by
    rw [h, linePart, zero_smul]
    rfl
  simp only [conifoldDiscrepancy, zero_smul, ContinuousAlternatingMap.sub_apply,
    pullbackTwoForm_apply, standardForm, ContinuousAlternatingMap.add_apply, add_zero,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (1 - u) * h

/-- A form mixed with that of the cone is asymptotic to it if the form is. -/
theorem isAsymptoticToConeForm_mix (hη : ContDiff ℝ ∞ η) (h : IsAsymptoticToConeForm η) (u : ℝ) :
    IsAsymptoticToConeForm fun x => (1 - u) • coneForm + u • η x := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, fun k => ?_⟩
  obtain ⟨C, hC⟩ := h k
  refine ⟨|u| * C, fun s hs a ha hp => ?_⟩
  have hreg := mem_regularSet a ha fun h => by simp [h] at hp
  have heq : pullbackTwoForm (liouvilleFlow s)
      (conifoldDiscrepancy fun x => (1 - u) • coneForm + u • η x) =ᶠ[nhds a]
        fun y => u • pullbackTwoForm (liouvilleFlow s) (conifoldDiscrepancy η) y := by
    filter_upwards [isOpen_regularSet.mem_nhds hreg] with y hy
    rw [pullbackTwoForm, conifoldDiscrepancy_mix η u ((liouvilleFlow_regularSet s y).2 hy)]
    rfl
  have hl := (liouvilleFlow_regularSet s a).2 hreg
  have hL : ContDiff ℝ ∞ (liouvilleFlow s) := contDiff_fst.prodMk (contDiff_snd.const_smul _)
  rw [(heq.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_const_smul_apply'
    ((contDiffAt_pullbackTwoForm (contDiffAt_conifoldDiscrepancy hη hl.1 hl.2)
      hL.contDiffAt).of_le (mod_cast le_top)), norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC s hs a ha hp) (abs_nonneg u)

/-- The area of the zero section depends only on the values of the form along it. -/
theorem zeroSectionArea_congr {η κ : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ∀ n u v, η (n, 0) ![(u, 0), (v, 0)] = κ (n, 0) ![(u, 0), (v, 0)]) :
    zeroSectionArea η = zeroSectionArea κ := by
  have h1 (f : ℝ → Fin 3 → ℝ) (t : ℝ) : deriv (fun t => (f t, (0 : Fin 2 → Fin 2 → ℂ))) t =
      ((deriv (fun t => (f t, (0 : Fin 2 → Fin 2 → ℂ))) t).1, 0) := by
    refine Prod.ext rfl ?_
    by_cases hf : DifferentiableAt ℝ (fun t => (f t, (0 : Fin 2 → Fin 2 → ℂ))) t
    · exact ((ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt).unique
        (hasDerivAt_const t 0)
    · rw [deriv_zero_of_not_differentiableAt hf, Prod.snd_zero]
  simp only [zeroSectionArea, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  rw [h1, h1 (fun t => sphericalPoint θ t), h]

/-- The form of the cone does not see the zero section. -/
theorem zeroSectionArea_mix (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ) (u : ℝ) :
    zeroSectionArea (fun x => (1 - u) • coneForm + u • η x) = u * zeroSectionArea η := by
  rw [zeroSectionArea_congr (κ := fun x => u • η x) fun n v w => by simp [coneForm_apply]]
  simp [zeroSectionArea, sphereIntegral]

end Supplements

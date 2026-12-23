/-
The weight of a tetrahedron as a limit of ordinary integrals.
-/
import Canon.Lemmas.QuantumTeichmuller.DeltaFactor
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Weight
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# The delta function in the weight of a tetrahedron

The weight of a tetrahedron in the Teichmüller TQFT has Dirac's delta function of `x₀ + x₂ - x₁` as
a factor.  With functions that tend to the delta function in the place of it, the integrals tend to
those against `QuantumTeichmuller.deltaFactor`, so `QuantumTeichmuller.tetrahedralWeight` is the
distribution of the formula of Andersen and Kashaev.

## Main results

* `QuantumTeichmuller.tendsto_integral_deltaFactor`
* `QuantumTeichmuller.tendsto_integral_tetrahedralWeight`
* `QuantumTeichmuller.tetrahedralWeight_conj`
-/

open Complex Filter MeasureTheory Metric Set
open scoped ComplexConjugate Real Topology

namespace QuantumTeichmuller

/-- The shear `(y, r) ↦ (y₀, y₀ + y₁ - r, y₁, y₂)` preserves Lebesgue measure. -/
theorem measurePreserving_shear : MeasurePreserving
    (fun p : (Fin 3 → ℝ) × ℝ => (![p.1 0, p.1 0 + p.1 1 - p.2, p.1 1, p.1 2] : Fin 4 → ℝ)) := by
  have h₁ : MeasurePreserving (fun p : (Fin 3 → ℝ) × ℝ => (p.1, p.1 0 + p.1 1 - p.2)) :=
    (MeasurePreserving.id volume).skew_product (g := fun (y : Fin 3 → ℝ) r => y 0 + y 1 - r)
      (by unfold Function.uncurry; fun_prop)
      (Filter.Eventually.of_forall fun y =>
        (Measure.measurePreserving_sub_left volume (y 0 + y 1)).map_eq)
  have h₂ := ((volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 1).symm _).comp
    (Measure.measurePreserving_swap.comp h₁)
  convert h₂ using 1
  funext p i
  fin_cases i <;> rfl

/-- **The delta factor is the delta function** `δ(x₀ + x₂ - x₁)`: with functions that tend to the
delta function in the place of it, the integrals tend to those against the delta factor. -/
theorem tendsto_integral_deltaFactor {ρ : ℝ → ℝ} (hρ : Continuous ρ) (hρc : HasCompactSupport ρ)
    (hρ₀ : ∀ t, 0 ≤ ρ t) (hρ₁ : ∫ t, ρ t = 1) {φ : (Fin 4 → ℝ) → ℂ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Tendsto (fun c : ℝ => ∫ x, (c * ρ (c * (x 0 + x 2 - x 1)) : ℝ) * φ x) atTop
      (𝓝 (∫ x, φ x ∂deltaFactor)) := by
  let S (p : (Fin 3 → ℝ) × ℝ) : Fin 4 → ℝ := ![p.1 0, p.1 0 + p.1 1 - p.2, p.1 1, p.1 2]
  have hS : Continuous S := continuous_pi fun i => by fin_cases i <;> simp [S] <;> fun_prop
  have hp : MeasurePreserving S := measurePreserving_shear
  have hS₀ (p) : S p 0 + S p 2 - S p 1 = p.2 := by simp [S]
  -- the integral of `φ` over the translates of the hyperplane
  let g (r : ℝ) : ℂ := ∫ y, φ (S (y, r))
  have hφi : Integrable (fun p => φ (S p)) :=
    hp.integrable_comp_of_integrable (hφ.integrable_of_hasCompactSupport hφc)
  have hg : Integrable g := hφi.integral_prod_right
  have hg₀ : ContinuousAt g 0 := by
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
    let K := (fun x : Fin 4 → ℝ => ![x 0, x 2, x 3]) '' tsupport φ
    have hK : IsCompact K := hφc.isCompact.image
      (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    refine continuousAt_of_dominated (bound := K.indicator fun _ => C)
      (.of_forall fun r => (by fun_prop : Continuous _).aestronglyMeasurable)
      (.of_forall fun r => .of_forall fun y => ?_)
      ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
      (.of_forall fun y => (by fun_prop : Continuous _).continuousAt)
    by_cases hy : S (y, r) ∈ tsupport φ
    · have hyK : y ∈ K := ⟨S (y, r), hy, by funext i; fin_cases i <;> simp [S]⟩
      rw [indicator_of_mem hyK]
      exact hC _
    · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
      exact indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hC 0)) y
  have h := tendsto_integral_comp_smul_smul_of_integrable (μ := volume) (φ := ρ) hρ₀ hρ₁ ?_ hg hg₀
  · have h₀ : g 0 = ∫ x, φ x ∂deltaFactor := by
      rw [integral_deltaFactor]
      simp only [g, S, sub_zero]
    rw [h₀] at h
    refine h.congr fun c => ?_
    obtain ⟨C, hC⟩ := hρ.bounded_above_of_compact_support hρc
    have hi := hφi.bdd_mul (c := |c| * C) (f := fun p => ((c * ρ (c * p.2) : ℝ) : ℂ))
      (by fun_prop : Continuous _).aestronglyMeasurable (.of_forall fun p => by
        rw [Complex.norm_real, norm_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg c))
    calc _ = ∫ r, ∫ y, ((c * ρ (c * r) : ℝ) : ℂ) * φ (S (y, r)) := by
          simp only [Module.finrank_self, pow_one, smul_eq_mul, integral_const_mul, real_smul, g]
      _ = ∫ p, ((c * ρ (c * p.2) : ℝ) : ℂ) * φ (S p) := (integral_prod_symm _ hi).symm
      _ = ∫ p, ((c * ρ (c * (S p 0 + S p 2 - S p 1)) : ℝ) : ℂ) * φ (S p) := by simp only [hS₀]
      _ = _ := by
          have hq : Continuous fun x : Fin 4 → ℝ =>
              ((c * ρ (c * (x 0 + x 2 - x 1)) : ℝ) : ℂ) * φ x := by fun_prop
          rw [← hp.map_eq]
          exact (integral_map hp.measurable.aemeasurable hq.aestronglyMeasurable).symm
  · rw [cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    exact tendsto_const_nhds.congr' ((hasCompactSupport_iff_eventuallyEq.1 hρc).mono fun y hy =>
      (mul_eq_zero_of_right _ hy).symm)

/-- The factor of the delta function in the weight of a tetrahedron is continuous. -/
theorem continuous_tetrahedralFactor {Q : ℝ} (hQ : 0 < Q) {b : ℂ} (hb : b + b⁻¹ = (Q : ℂ))
    (ε : ℤˣ) {a₁ : ℝ} (h₀ : 0 < a₁) (h₁ : a₁ ≤ 1) (a₃ : ℝ) :
    Continuous (tetrahedralFactor b ε a₁ a₃) := by
  rw [show tetrahedralFactor b ε a₁ a₃ = _ from
    funext fun x => tetrahedralFactor_eq_extWeight hQ hb ε a₁ a₃ x]
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hq : Continuous fun x : Fin 4 → ℝ => ((((x 3 - x 2 : ℝ) : ℂ), (x 0 : ℂ)) : ℂ × ℂ) := by
    fun_prop
  have hs := continuousAt_extWeight hQ hb ε a₁ a₃ (q := (((x 3 - x 2 : ℝ) : ℂ), (x 0 : ℂ)))
    (by simpa using abs_shift_lt hQ h₀ h₁)
  have h := ContinuousAt.comp_of_eq hs hq.continuousAt rfl
  exact h

/-- **The weight of a positive tetrahedron** with the angles `π a₁`, `π a₃` is the distribution
`δ(x₀ + x₂ - x₁) exp (2πi (x₃ - x₂)(x₀ + a₃/(2i√ℏ)) + πi φ/(4ℏ)) / Φ_b(x₃ - x₂ + (1 - a₁)/(2i√ℏ))`,
where `φ = a₁ a₃ + (a₁ - a₃)/3 - (2ℏ + 1)/6`: with functions that tend to the delta function in the
place of it, the integrals tend to the weight. -/
theorem tendsto_integral_tetrahedralWeight {ħ : ℝ} (hħ : 0 < ħ) {b : ℂ}
    (hb : b + b⁻¹ = ((√ħ)⁻¹ : ℝ)) {a₁ a₃ : ℝ} (h₀ : 0 < a₁) (h₁ : a₁ ≤ 1) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hρ₀ : ∀ t, 0 ≤ ρ t) (hρ₁ : ∫ t, ρ t = 1)
    {φ : (Fin 4 → ℝ) → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun c : ℝ => ∫ x : Fin 4 → ℝ, (c * ρ (c * (x 0 + x 2 - x 1)) : ℝ) *
      (exp (2 * π * I * (x 3 - x 2) * (x 0 + a₃ / (2 * I * √ħ)) +
          π * I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * ħ + 1) / 6) / (4 * ħ)) /
        faddeevPhiC b (x 3 - x 2 + (1 - a₁) / (2 * I * √ħ)) * φ x)) atTop
      (𝓝 (tetrahedralWeight b 1 a₁ a₃ φ)) := by
  have hQ : 0 < (√ħ)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hħ)
  have hħ' : ((b + b⁻¹) ^ 2)⁻¹ = ħ := by
    rw [hb, ← ofReal_pow, ← ofReal_inv, inv_pow, inv_inv, Real.sq_sqrt hħ.le]
  have hf (x : Fin 4 → ℝ) : exp (2 * π * I * (x 3 - x 2) * (x 0 + a₃ / (2 * I * √ħ)) +
      π * I * (a₁ * a₃ + (a₁ - a₃) / 3 - (2 * ħ + 1) / 6) / (4 * ħ)) /
        faddeevPhiC b (x 3 - x 2 + (1 - a₁) / (2 * I * √ħ)) =
      tetrahedralFactor b 1 a₁ a₃ x := by
    rw [tetrahedralFactor, if_pos rfl, hħ', hb]
    push_cast
    congr 3 <;> ring
  simp only [hf]
  exact tendsto_integral_deltaFactor hρ hρc hρ₀ hρ₁
    ((continuous_tetrahedralFactor hQ hb 1 h₀ h₁ a₃).mul hφ) hφc.mul_left

/-- The weight of a negative tetrahedron is the complex conjugate of that of the positive one. -/
theorem tetrahedralWeight_conj (b : ℂ) (a₁ a₃ : ℝ) (φ : (Fin 4 → ℝ) → ℂ) :
    conj (tetrahedralWeight b 1 a₁ a₃ φ) = tetrahedralWeight b (-1) a₁ a₃ fun x => conj (φ x) := by
  simp only [tetrahedralWeight, ← integral_conj, map_mul, tetrahedralFactor, if_pos,
    show (-1 : ℤˣ) ≠ 1 by decide, if_false]

end QuantumTeichmuller

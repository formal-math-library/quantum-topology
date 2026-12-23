import Canon.Lemmas.Analysis.StripTranslation
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Admissible.Damped

/-!
# Gauge invariance of damped limits

A gauge transformation is an imaginary translation of the face variables.  It moves the Gaussian
damping too, which gives the damped integral an additional phase and factor that tend to one with
the damping.

## Main results

* `OrderedTriangulation.Shape.damped_eq_of_isBasedGaugeEquivalent`
-/

noncomputable section

open MeasureTheory Filter Topology Complex Finset
open scoped Real SchwartzMap

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation} {b : ℂ} {Q : ℝ} {α β : X.Shape} {g : X.Edge → ℝ}

/-- The Gaussian damping along the complex line `z ↦ x + z δ`. -/
def complexDamping (ε : ℝ) (δ : X.Face → ℝ) (z : ℂ) (x : X.Face → ℝ) : ℂ :=
  exp (-ε * ∑ f, ((x f : ℂ) + z * δ f) ^ 2)

theorem complexDamping_zero (ε : ℝ) (δ x : X.Face → ℝ) :
    complexDamping ε δ 0 x = (gaussianDamping ε x : ℝ) := by
  simp [complexDamping, gaussianDamping]

theorem complexDamping_mul_I (ε τ : ℝ) (δ x : X.Face → ℝ) :
    complexDamping ε δ (τ * I) x = (gaussianDamping ε x : ℝ) *
      (exp ((-(2 * ε * τ) * ∑ f, δ f * x f : ℝ) * I) *
        (Real.exp (ε * τ ^ 2 * ∑ f, δ f ^ 2) : ℝ)) := by
  rw [complexDamping, gaussianDamping, ofReal_exp, ofReal_exp, ← exp_add, ← exp_add]
  congr 1
  push_cast
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  linear_combination (-(ε * τ ^ 2 * (δ f : ℂ) ^ 2)) * I_sq

/-- A real translation of the damping. -/
theorem complexDamping_add (ε : ℝ) (δ : X.Face → ℝ) (z : ℂ) (r : ℝ) (x : X.Face → ℝ) :
    complexDamping ε δ (z + r) x = complexDamping ε δ z (x + r • δ) := by
  simp only [complexDamping, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 2
  refine sum_congr rfl fun f _ => ?_
  push_cast
  ring

variable (hang : ∀ t j, β.angle t j = α.angle t j + π * X.cyclicDiff t (X.pairSum g t) j)
include hang

/-- The damped integral of one shape as one of a gauge equivalent shape. -/
theorem Shape.integral_gaussianDamping_eq (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) (hX : X.IsNondegenerate)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x ∂X.constraintMeasure =
      exp (((π * Q ^ 2 / 4 * ∑ x : X.Tet × TuraevViro.TetEdge,
          g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) : ℝ) : ℂ) * I) *
        ∫ x, β.integrand b x * φ (X.boundaryValues x) *
          complexDamping ε (gaugeShift Q g) I x ∂X.constraintMeasure := by
  obtain ⟨μ', hμ'⟩ := exists_isSliceMeasure hX.1
  have hμ := hμ'.eq_constraintMeasure hX.1
  have hsf : SFinite X.constraintMeasure := hμ.symm ▸ hμ'.sfinite
  have hae : ∀ᵐ x ∂X.constraintMeasure, X.faceForms x = 0 := hμ.symm ▸ hμ'.ae_eq_zero
  obtain ⟨C, hC⟩ := exists_norm_interWeight_le hQ hb α β
  obtain ⟨Bα, -, hBα⟩ := α.exists_norm_integral_gaussianDamping_le hQ hb hX
  obtain ⟨Bβ, -, hBβ⟩ := β.exists_norm_integral_gaussianDamping_le hQ hb hX
  set δ := gaugeShift Q g with hδ
  set D : ℝ := Real.exp (ε * ∑ f, δ f ^ 2)
  have h := MeasureTheory.integral_eq_integral_of_strip (μ := X.constraintMeasure) δ
    (fun r => measurePreserving_add_right_constraintMeasure hX.1
      (by rw [map_smul, faceForms_gaugeShift, smul_zero]))
    (F := fun z x => α.extIntegrand b Q δ z x * φ (X.boundaryValues x) * complexDamping ε δ z x)
    (G := fun x => C * D *
      (‖α.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x‖ +
        ‖β.integrand b x * φ (X.boundaryValues x) * gaussianDamping ε x‖))
    (((hBα φ ε hε).1.norm.add (hBβ φ ε hε).1.norm).const_mul _) ?_ ?_ ?_ ?_
  · have h0 : ∀ x, α.extIntegrand b Q δ 0 x = α.integrand b x := fun x => by
      rw [← ofReal_zero, α.extIntegrand_ofReal hQ hb, zero_smul, add_zero]
    simp only [h0, complexDamping_zero] at h
    rw [h, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hδ, Shape.extIntegrand_I hang hQ hb hg hx]
    ring
  · intro z r x
    simp only [α.extIntegrand_add, boundaryValues_add_gaugeShift hg, complexDamping_add, hδ]
  · intro p h0 h1
    refine ((continuousAt_extIntegrand hang hQ hb h0 h1).mul
      ((φ.continuous.comp (continuous_pi fun s =>
        (continuous_apply _).comp continuous_snd)).continuousAt)).mul ?_
    refine Continuous.continuousAt ?_
    unfold complexDamping
    fun_prop
  · intro x z h0 h1
    refine ((differentiableAt_extIntegrand hang hQ hb x h0 h1).mul
      (differentiableAt_const _)).mul ?_
    unfold complexDamping
    fun_prop
  · filter_upwards [hae] with x hx τ h0 h1
    have hD : Real.exp (ε * τ ^ 2 * ∑ f, δ f ^ 2) ≤ D := by
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun f _ => sq_nonneg _))
      exact mul_le_of_le_one_right hε.le (pow_le_one₀ h0 h1)
    have hC0 : 0 ≤ C * (‖α.integrand b x‖ + ‖β.integrand b x‖) :=
      (norm_nonneg _).trans (hC τ h0 h1 x)
    have e := Shape.extIntegrand_mul_I (b := b) hang hQ hg τ hx
    rw [← hδ] at e
    simp only [e, complexDamping_mul_I, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [norm_real (Real.exp _), Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ (C * (‖α.integrand b x‖ + ‖β.integrand b x‖)) * ‖φ (X.boundaryValues x)‖ *
          (‖((gaussianDamping ε x : ℝ) : ℂ)‖ * D) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (hC τ h0 h1 x) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg hC0 (norm_nonneg _))
      _ = _ := by ring

/-- **Gauge transformations of non-degenerate triangulations**: the partition functions differ by
the phase of the change of the level. -/
theorem Shape.partitionFunction_eq_of_gauge (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    (hg : ∀ d, ¬ X.IsInternalEdge d → g d = 0) (hX : X.IsNondegenerate)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    α.partitionFunction b φ =
      exp (((π * Q ^ 2 / 4 * ∑ x : X.Tet × TuraevViro.TetEdge,
          g (X.edge x.1 x.2) * (1 / 3 - α.angle x.1 x.2.parameterIndex / π) : ℝ) : ℂ) * I) *
        β.partitionFunction b φ := by
  set δ := gaugeShift Q g with hδ
  have h1 : Tendsto (fun ε : ℝ => ∫ x, β.integrand b x * φ (X.boundaryValues x) *
      complexDamping ε δ I x ∂X.constraintMeasure) (𝓝[>] 0) (𝓝 (β.partitionFunction b φ)) := by
    let ℓ : (X.Face → ℝ) →L[ℝ] ℝ :=
      ∑ f, δ f • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X.Face => ℝ) f
    have hℓ : ∀ x, ℓ x = ∑ f, δ f * x f := fun x => by simp [ℓ]
    have hc : Continuous fun v => β.integrand b v * φ (X.boundaryValues v) :=
      (β.continuous_integrand hQ hb).mul (φ.continuous.comp continuous_boundaryValues)
    obtain ⟨K, hK0, hK⟩ := β.exists_norm_integrand_mul_le hQ hb X.decayExponent
    set S := ∑ f, δ f ^ 2 with hS
    let F : ℝ → (X.Face → ℝ) → ℂ := fun ε x => β.integrand b x * φ (X.boundaryValues x) *
      (exp ((-(2 * ε) * ℓ x : ℝ) * I) * (Real.exp (ε * S) : ℝ))
    have h2 := β.tendsto_integral_damped hQ hb hX φ (J := ℝ) (E := EuclideanSpace ℝ X.Face)
      (l := 𝓝[>] 0) (C := dampingMap) (w := fun _ => 0)
      (η := fun ε => (-(2 * ε)) • ℓ) (F := F)
      (K := K * (Finset.Iic (X.decayExponent, 0)).sup
        (schwartzSeminormFamily ℂ (X.BoundaryFace → ℝ) ℂ) φ * Real.exp S)
      ?_ tendsto_dampingMap tendsto_const_nhds ?_ ?_ ?_ ?_ ?_
    · refine h2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have e := complexDamping_mul_I ε 1 δ x
      simp only [ofReal_one, one_mul, mul_one, one_pow] at e
      simp only [← gaussianDamping_eq (le_of_lt hε), e, F, hℓ]
      ring
    · exact eventually_mem_nhdsWithin.mono fun ε hε n _ hn =>
        eq_zero_of_dampingMap hε hn
    · have h3 : Continuous fun ε : ℝ => (-(2 * ε)) • ℓ := by fun_prop
      exact (h3.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · exact Eventually.of_forall fun ε => by fun_prop
    · refine Eventually.of_forall fun ε v n hn => ?_
      simp only [F]
      rw [β.integrand_mul_add hQ hb φ v hn, map_add, mul_add, ofReal_add, ofReal_add, add_mul,
        add_mul, exp_add, exp_add, smul_apply, smul_eq_mul]
      ring
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε v
      have hS0 : 0 ≤ S := sum_nonneg fun f _ => sq_nonneg _
      have h3 : Real.exp (ε * S) ≤ Real.exp S :=
        Real.exp_le_exp.2 (mul_le_of_le_one_left hS0 hε.2.le)
      simp only [F, norm_mul _ (exp _ * _), norm_mul (exp _), norm_exp_ofReal_mul_I, one_mul]
      rw [norm_real (Real.exp _), Real.norm_of_nonneg (Real.exp_pos _).le,
        mul_right_comm _ _ (_ ^ _)]
      exact mul_le_mul (hK φ v) h3 (Real.exp_pos _).le ((norm_nonneg _).trans (hK φ v))
    · intro v
      have h3 : Continuous fun p : ℝ × (X.Face → ℝ) => F p.1 p.2 :=
        (hc.comp continuous_snd).mul (by fun_prop)
      have h4 := (h3.tendsto' (0, v) (β.integrand b v * φ (X.boundaryValues v)) (by simp [F]))
      rw [nhds_prod_eq] at h4
      exact h4.mono_left (prod_mono nhdsWithin_le_nhds le_rfl)
  refine tendsto_nhds_unique (α.tendsto_gaussianDamping hQ hb hX φ) ((h1.const_mul _).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (Shape.integral_gaussianDamping_eq hang hQ hb hg hX φ hε).symm

omit hang in
/-- **Gauge invariance** for non-degenerate triangulations: `exp (πiℓ/(4ħ)) Z` is unchanged,
`1/ħ` being `Q²`. -/
theorem Shape.damped_eq_of_isBasedGaugeEquivalent (hQ : 0 < Q) (hb : b + b⁻¹ = (Q : ℂ))
    {ℓ ℓ' : ℝ} (h : α.IsBasedGaugeEquivalent β ℓ ℓ') (hX : X.IsNondegenerate)
    (φ : 𝓢(X.BoundaryFace → ℝ, ℂ)) :
    exp (((π * Q ^ 2 / 4 * ℓ : ℝ) : ℂ) * I) * α.partitionFunction b φ =
      exp (((π * Q ^ 2 / 4 * ℓ' : ℝ) : ℂ) * I) * β.partitionFunction b φ := by
  obtain ⟨g, hg, hang, hlev⟩ := h
  rw [Shape.partitionFunction_eq_of_gauge hang hQ hb hg hX φ, ← mul_assoc, ← exp_add, hlev]
  congr 2
  push_cast
  ring

end QuantumTeichmuller.OrderedTriangulation

end

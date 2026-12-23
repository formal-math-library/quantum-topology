/-
The constraint measure is the product of the delta functions.
-/
import Canon.Lemmas.QuantumTeichmuller.TeichmullerTQFT.Functor.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# The constraint measure is the product of the delta functions

The delta function is the limit of the functions `t ↦ c ρ(c t)`, for a function `ρ` with integral
one.  The product of the delta functions of the forms `x(∂₀t) - x(∂₁t) + x(∂₂t)` of the tetrahedra
of a triangulation is the limit of the products of such functions: it is the constraint measure.

## Main result

* `QuantumTeichmuller.OrderedTriangulation.tendsto_integral_prod_faceForms`: the limit.
-/

open Filter MeasureTheory Metric Module Set Topology

namespace QuantumTeichmuller.OrderedTriangulation

variable {X : OrderedTriangulation}

/-- The constraint measure is finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_constraintMeasure (hX : Function.Surjective X.faceForms) :
    IsFiniteMeasureOnCompacts X.constraintMeasure := by
  obtain ⟨ν, hν, h⟩ := exists_map_subtype_eq_constraintMeasure hX
  have hc : _root_.IsClosed (LinearMap.ker X.faceForms : Set (X.Face → ℝ)) :=
    (LinearMap.ker X.faceForms).closed_of_finiteDimensional
  refine ⟨fun K hK => ?_⟩
  rw [← h, Measure.map_apply measurable_subtype_coe hK.measurableSet]
  exact (hc.isClosedEmbedding_subtypeVal.isCompact_preimage hK).measure_lt_top

/-- **The constraint measure is the product of the delta functions** `δ(x(∂₀t) - x(∂₁t) + x(∂₂t))`
of all tetrahedra `t`: with functions that tend to the delta function in the place of it, the
product tends to the constraint measure. -/
theorem tendsto_integral_prod_faceForms (hX : Function.Surjective X.faceForms) {ρ : ℝ → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) (hρ₀ : ∀ t, 0 ≤ ρ t) (hρ₁ : ∫ t, ρ t = 1)
    {φ : (X.Face → ℝ) → ℂ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Tendsto (fun c : ℝ => ∫ x, (∏ t, c * ρ (c * X.faceForms x t) : ℝ) * φ x) atTop
      (𝓝 (∫ x, φ x ∂X.constraintMeasure)) := by
  obtain ⟨μ, hμ⟩ := exists_isSliceMeasure hX
  have := isFiniteMeasureOnCompacts_constraintMeasure hX
  rw [hμ.eq_constraintMeasure hX] at this ⊢
  have := hμ.sfinite
  obtain ⟨s, hs⟩ := X.faceForms.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hX)
  have hF : Continuous X.faceForms := X.faceForms.continuous_of_finiteDimensional
  have hsc : Continuous s := s.continuous_of_finiteDimensional
  have hp := hμ.measurePreserving s hs
  -- the product of the functions `ρ`
  let D (y : X.Tet → ℝ) : ℝ := ∏ t, ρ (y t)
  have hD : Continuous D := by fun_prop
  have hDc : HasCompactSupport D :=
    .intro (isCompact_univ_pi fun _ => hρc) fun y hy => by
      obtain ⟨t, ht⟩ := not_forall.1 fun h => hy fun t _ => h t
      exact Finset.prod_eq_zero (Finset.mem_univ t) (image_eq_zero_of_notMem_tsupport ht)
  -- the integral of `φ` over the translates of the zero set
  let g (y : X.Tet → ℝ) : ℂ := ∫ x, φ (x + s y) ∂μ
  have hφi : Integrable (fun p : (X.Face → ℝ) × (X.Tet → ℝ) => φ (p.1 + s p.2)) (μ.prod volume) :=
    hp.integrable_comp_of_integrable (hφ.integrable_of_hasCompactSupport hφc)
  have hg : Integrable g := hφi.integral_prod_right
  have hg₀ : ContinuousAt g 0 := by
    obtain ⟨C, hC⟩ := hφ.bounded_above_of_compact_support hφc
    let K := (fun q : (X.Face → ℝ) × (X.Tet → ℝ) => q.1 - s q.2) '' (tsupport φ ×ˢ closedBall 0 1)
    have hK : IsCompact K := (hφc.isCompact.prod (isCompact_closedBall 0 1)).image (by fun_prop)
    refine continuousAt_of_dominated (bound := K.indicator fun _ => C)
      (.of_forall fun y => (by fun_prop : Continuous _).aestronglyMeasurable) ?_
      ((integrable_indicator_iff hK.measurableSet).2 (integrableOn_const hK.measure_lt_top.ne))
      (.of_forall fun x => (by fun_prop : Continuous _).continuousAt)
    filter_upwards [closedBall_mem_nhds (0 : X.Tet → ℝ) one_pos] with y hy
    refine .of_forall fun x => ?_
    by_cases hx : x + s y ∈ tsupport φ
    · have hxK : x ∈ K := ⟨(x + s y, y), ⟨hx, hy⟩, add_sub_cancel_right _ _⟩
      rw [indicator_of_mem hxK]
      exact hC _
    · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
      exact indicator_nonneg (fun _ _ => (norm_nonneg _).trans (hC 0)) x
  have h := tendsto_integral_comp_smul_smul_of_integrable (μ := volume) (φ := D)
    (fun y => Finset.prod_nonneg fun t _ => hρ₀ _)
    (by rw [integral_fintype_prod_volume_eq_pow, hρ₁, one_pow]) ?_ hg hg₀
  · simp only [g, map_zero, add_zero] at h
    refine h.congr fun c => ?_
    have hm : Continuous fun p : (X.Face → ℝ) × (X.Tet → ℝ) =>
        ((∏ t, c * ρ (c * p.2 t) : ℝ) : ℂ) := by fun_prop
    obtain ⟨C, hC⟩ := hD.bounded_above_of_compact_support hDc
    have hDm (y : X.Tet → ℝ) : c ^ finrank ℝ (X.Tet → ℝ) * D (c • y) = ∏ t, c * ρ (c * y t) := by
      rw [finrank_fintype_fun_eq_card, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rfl
    have hi := hφi.bdd_mul (c := |c| ^ finrank ℝ (X.Tet → ℝ) * C) hm.aestronglyMeasurable
      (.of_forall fun p => by
        rw [← hDm, Complex.norm_real, norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_left (hC _) (by positivity))
    calc _ = ∫ y, ∫ x, ((∏ t, c * ρ (c * y t) : ℝ) : ℂ) * φ (x + s y) ∂μ := by
          simp only [hDm, integral_const_mul, Complex.real_smul]
      _ = ∫ p : (X.Face → ℝ) × (X.Tet → ℝ),
            ((∏ t, c * ρ (c * p.2 t) : ℝ) : ℂ) * φ (p.1 + s p.2) ∂μ.prod volume :=
          (integral_prod_symm _ hi).symm
      _ = ∫ p : (X.Face → ℝ) × (X.Tet → ℝ),
            ((∏ t, c * ρ (c * X.faceForms (p.1 + s p.2) t) : ℝ) : ℂ) * φ (p.1 + s p.2)
              ∂μ.prod volume := by
          refine integral_congr_ae ?_
          filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.ae_eq_zero] with p hp₀
          rw [map_add, hp₀, zero_add, ← LinearMap.comp_apply, hs, LinearMap.id_apply]
      _ = _ := by
          have hq : Continuous fun x : X.Face → ℝ =>
              ((∏ t, c * ρ (c * X.faceForms x t) : ℝ) : ℂ) * φ x := by fun_prop
          rw [← hp.map_eq]
          exact (integral_map hp.measurable.aemeasurable hq.aestronglyMeasurable).symm
  · rw [cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
    exact tendsto_const_nhds.congr' ((hasCompactSupport_iff_eventuallyEq.1 hDc).mono fun y hy =>
      (mul_eq_zero_of_right _ hy).symm)

end QuantumTeichmuller.OrderedTriangulation

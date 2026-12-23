/-
The mass of the kernel of a seam and the cone form on its frame.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel

/-!
# The mass of the kernel of a seam

The kernel `seamKernel t` has over the seam the mass of the constant of the composition over `t`,
and the form `η ↦ det (v, η)` at a vector `v` of height one has value one on the frame of the seam.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.integral_seamKernel`: the mass of a kernel.
* `QuantisationTheory.BVBFV.CrossPropagator.coneForm_polar_frame`: the form on the frame.
-/

open MeasureTheory Real Set Function Module AngularForm
open QuantisationTheory.BVBFV.ClusterLimit

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

section Mass

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **The mass of a kernel.** -/
theorem integral_seamKernel {t : ℝ} (ht : 0 < t) :
    ∫ a : V, seamKernel t a = compositionConstant V / t := by
  have hp := halfDegree_pos V
  set f : V → ℝ → ℝ := fun a r => r ^ (halfDegree V - 1) * exp (-((‖a‖ ^ 2 + t ^ 2) * r))
  have hin : ∀ a, IntegrableOn (f a) (Ioi 0) ∧
      ∫ r in Ioi 0, f a r = Gamma (halfDegree V) * seamKernel t a := fun a => by
    have hx : 0 < ‖a‖ ^ 2 + t ^ 2 := by positivity
    have h := integral_rpow_mul_exp_neg_mul_Ioi hp hx
    refine ⟨Integrable.of_integral_ne_zero ?_, ?_⟩
    · rw [h]
      exact mul_ne_zero (by positivity) (Gamma_pos_of_pos hp).ne'
    · rw [h, one_div, inv_rpow hx.le, ← rpow_neg hx.le, mul_comm, seamKernel]
  have hint : Integrable (uncurry f)
      ((volume : Measure V).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff (by simp only [f]; fun_prop)).2
      ⟨ae_of_all _ fun a => (hin a).1, ?_⟩
    refine ((integrable_seamKernel ht).const_mul (Gamma (halfDegree V))).congr
      (ae_of_all _ fun a => (hin a).2.symm.trans ?_)
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    simp only [f, uncurry_apply_pair]
    rw [norm_of_nonneg]
    positivity
  have hout : ∀ r ∈ Ioi (0 : ℝ), ∫ a, f a r =
      π ^ ((finrank ℝ V : ℝ) / 2) * (r ^ ((1 : ℝ) / 2 - 1) * exp (-(t ^ 2 * r))) := fun r hr => by
    have hr' : 0 < r := hr
    have he : ∀ a : V, f a r = r ^ (halfDegree V - 1) * exp (-(t ^ 2 * r)) *
        exp (-r * ‖a‖ ^ 2) := fun a => by
      simp only [f]
      rw [mul_assoc, ← exp_add]
      ring_nf
    simp only [he]
    rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm hr',
      div_rpow pi_pos.le hr'.le, show halfDegree V - 1 =
        ((1 : ℝ) / 2 - 1) + (finrank ℝ V : ℝ) / 2 by rw [halfDegree]; ring,
      rpow_add hr']
    field_simp
  have h : Gamma (halfDegree V) * ∫ a : V, seamKernel t a = π ^ halfDegree V / t := by
    rw [← integral_const_mul, ← integral_congr_ae (ae_of_all _ fun a => (hin a).2),
      integral_integral_swap hint, setIntegral_congr_fun measurableSet_Ioi hout,
      integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by positivity),
      Gamma_one_half_eq, one_div (t ^ 2), inv_rpow (sq_nonneg t), ← sqrt_eq_rpow,
      sqrt_sq ht.le, halfDegree, show ((finrank ℝ V : ℝ) + 1) / 2 =
        (finrank ℝ V : ℝ) / 2 + 1 / 2 by ring, rpow_add pi_pos, sqrt_eq_rpow]
    ring
  rw [compositionConstant, div_right_comm, ← h,
    mul_div_cancel_left₀ _ (Gamma_pos_of_pos hp).ne']

end Mass

variable {n : ℕ}

/-- The form at a vector of height one on the frame of the seam. -/
theorem coneForm_polar_frame (b : Coord n) :
    coneForm (normalVector + seamInclusion b) (fun j => seamInclusion (seamFrame j)) = 1 := by
  have hb : seamInclusion b = ∑ j, b j • seamInclusion (seamFrame j) := by
    ext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [seamFrame]
  rw [map_add, hb, map_sum, ContinuousAlternatingMap.add_apply,
    show (normalVector : Coord (n + 1)) = (1 : ℝ) • normalVector from (one_smul _ _).symm,
    coneForm_smul_normalVector]
  simp only [one_smul, map_smul, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    comp_def, ContinuousLinearMap.comp_apply, horizontal_seamInclusion]
  rw [Finset.sum_eq_zero fun j _ => ?_, add_zero, detForm_apply,
    show (fun j => (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap (seamFrame (n := n) j)) =
      ⇑(Pi.basisFun ℝ (Fin n)) from funext fun j => by ext k; simp [seamFrame, Pi.single_apply],
    Basis.det_self]
  rw [coneForm_eq_zero_of_eq (η := fun k => seamInclusion (seamFrame k)) j 1
    (one_smul _ _).symm, smul_zero]

end QuantisationTheory.BVBFV.CrossPropagator

end

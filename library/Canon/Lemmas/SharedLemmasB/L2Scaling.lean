import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Scaling of the argument on `L²(ℝ^n)`

## Main results

* `SharedLemmasB.scaling`: the unitary operator `h ↦ |c| ^ (n / 2) h (c a)` of `L²(ℝ^n)`.
-/

namespace SharedLemmasB

open MeasureTheory Schrodinger

variable {I : Type*} [Fintype I]

/-- Equality almost everywhere is kept when the argument is scaled. -/
theorem ae_eq_comp_smul {c : ℝ} (hc : c ≠ 0) {f g : (I → ℝ) → ℂ} (h : f =ᵐ[volume] g) :
    (fun a => f (c • a)) =ᵐ[volume] fun a => g (c • a) := by
  have hq : Measure.QuasiMeasurePreserving (fun a : I → ℝ => c • a) volume volume :=
    ⟨by fun_prop, by
      rw [Measure.map_addHaar_smul volume hc]
      exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  exact hq.ae_eq_comp h

/-- A square integrable function stays one when its argument is scaled. -/
theorem memLp_scaling {c : ℝ} (hc : c ≠ 0) (h : L2 I) :
    MemLp (fun a => (√|c ^ Fintype.card I| : ℂ) * h (c • a)) 2 volume := by
  refine (MemLp.comp_of_map (f := fun a => c • a) ?_ (by fun_prop)).const_mul _
  rw [Measure.map_addHaar_smul volume hc]
  exact (Lp.memLp h).smul_measure ENNReal.ofReal_ne_top

/-- The operator `h ↦ |c| ^ (|I| / 2) h (c a)` of `L²(ℝ^I)` is an isometry. -/
noncomputable def scalingₗᵢ {c : ℝ} (hc : c ≠ 0) : L2 I →ₗᵢ[ℂ] L2 I where
  toFun h := (memLp_scaling hc h).toLp
  map_add' f g := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_eq_comp_smul hc (Lp.coeFn_add f g)] with a ha
    rw [ha]
    simp [mul_add]
  map_smul' r f := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [ae_eq_comp_smul hc (Lp.coeFn_smul r f)] with a ha
    rw [ha]
    simp [mul_left_comm]
  norm_map' f := by
    have h0 : 0 < |c ^ Fintype.card I| := abs_pos.2 (pow_ne_zero _ hc)
    have hn (g : L2 I) : ‖g‖ ^ 2 = ∫ a, ‖g a‖ ^ 2 := by
      rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner g g)]
      simp only [inner_self_eq_norm_sq]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [hn, hn]
    refine (integral_congr_ae ((memLp_scaling hc f).coeFn_toLp.fun_comp fun z => ‖z‖ ^ 2)).trans ?_
    simp only [Function.comp_apply, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt h0.le]
    rw [integral_const_mul, Measure.integral_comp_smul volume (fun a => ‖f a‖ ^ 2),
      Module.finrank_fintype_fun_eq_card, smul_eq_mul, abs_inv, mul_inv_cancel_left₀ h0.ne']

/-- The unitary operator `h ↦ |c| ^ (|I| / 2) h (c a)` of `L²(ℝ^I)`. -/
noncomputable def scaling {c : ℝ} (hc : c ≠ 0) : L2 I ≃ₗᵢ[ℂ] L2 I :=
  LinearIsometryEquiv.ofSurjective (scalingₗᵢ hc) fun h => ⟨scalingₗᵢ (inv_ne_zero hc) h, by
    refine Lp.ext ?_
    filter_upwards [(memLp_scaling hc (scalingₗᵢ (inv_ne_zero hc) h)).coeFn_toLp,
      ae_eq_comp_smul hc (memLp_scaling (inv_ne_zero hc) h).coeFn_toLp] with a h1 h2
    refine h1.trans ((congrArg _ h2).trans ?_)
    have h0 : 0 < |c ^ Fintype.card I| := abs_pos.2 (pow_ne_zero _ hc)
    rw [inv_smul_smul₀ hc, ← mul_assoc, ← Complex.ofReal_mul, inv_pow, abs_inv,
      ← Real.sqrt_mul h0.le, mul_inv_cancel₀ h0.ne', Real.sqrt_one, Complex.ofReal_one, one_mul]⟩

/-- The scaling almost everywhere. -/
theorem coeFn_scaling {c : ℝ} (hc : c ≠ 0) {h : L2 I} {f : (I → ℝ) → ℂ} (hf : h =ᵐ[volume] f) :
    (scaling hc h : (I → ℝ) → ℂ) =ᵐ[volume] fun a =>
      (√|c ^ Fintype.card I| : ℂ) * f (c • a) := by
  filter_upwards [(memLp_scaling hc h).coeFn_toLp, ae_eq_comp_smul hc hf] with a h1 h2
  exact h1.trans (congrArg _ h2)

end SharedLemmasB

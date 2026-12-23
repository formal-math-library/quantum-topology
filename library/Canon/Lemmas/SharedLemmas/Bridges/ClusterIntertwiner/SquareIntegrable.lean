/-
Functions of operators, translations and changes of scale on spaces of square integrable functions.
-/
import Canon.Analysis.UnitaryGroup.FunctionalCalculus
import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multiplications, translations and changes of scale on `L²`

A function of the generator of a unitary group is computed by a unitary operator that turns the
group into multiplications, and the Fourier transform does so for the translations of `ℝ^I`.

## Main definitions

* `SharedLemmas.ClusterIntertwiner.fourierPi`: the Fourier transform on `L²(ℝ^I)`.
* `SharedLemmas.ClusterIntertwiner.dilation`: the unitary operator of a change of scale.

## Main results

* `SharedLemmas.ClusterIntertwiner.functionalCalculus_eq_circleMul`: functions of a multiplication.
* `SharedLemmas.ClusterIntertwiner.fourierPi_translation`: translations become multiplications.
-/

noncomputable section

open MeasureTheory
open scoped BoundedContinuousFunction InnerProductSpace FourierTransform SchwartzMap

namespace SharedLemmas.ClusterIntertwiner

section Multiplication

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  {μ : Measure α}

/-- The expectation of a multiplication operator is an integral against the image of the density
`|w| ^ 2`. -/
theorem inner_circleMul_comp (ℓ : C(α, ℝ)) (Φ : C(ℝ, Circle)) (w : Lp ℂ 2 μ) :
    ⟪w, Lp.circleMul (Φ.comp ℓ) w⟫_ℂ =
      ∫ x, (Φ x : ℂ) ∂(μ.withDensity fun a => ‖w a‖ₑ ^ 2).map ℓ := by
  have hw : AEMeasurable (fun a => ‖w a‖ₑ ^ 2) μ :=
    (Lp.aestronglyMeasurable w).enorm.pow_const 2
  rw [L2.inner_def, integral_map ℓ.continuous.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_withDensity_eq_integral_toReal_smul₀ hw (.of_forall fun a => by finiteness)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_circleMul_apply (Φ.comp ℓ) w] with a ha
  rw [ha, RCLike.inner_apply, ENNReal.toReal_pow, toReal_enorm, mul_assoc, Complex.mul_conj',
    Complex.real_smul, mul_comm]
  push_cast
  rfl

omit [TopologicalSpace α] [OpensMeasurableSpace α] in
/-- The image of the density `|w| ^ 2` is a finite measure. -/
theorem isFiniteMeasure_density (ℓ : α → ℝ) (w : Lp ℂ 2 μ) :
    IsFiniteMeasure ((μ.withDensity fun a => ‖w a‖ₑ ^ 2).map ℓ) := by
  have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2) (μ := μ) (f := (w : α → ℂ))
    (by norm_num) (by norm_num) (Lp.eLpNorm_lt_top w)
  have : IsFiniteMeasure (μ.withDensity fun a => ‖w a‖ₑ ^ 2) :=
    isFiniteMeasure_withDensity (by simpa using h.ne)
  exact Measure.isFiniteMeasure_map _ ℓ

/-- If a unitary operator `S` turns the members `exp (i t A)` of a unitary group into the
multiplications by `exp (i t ℓ)`, it turns `Φ(A)` into the multiplication by `Φ ∘ ℓ`. -/
theorem functionalCalculus_eq_circleMul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {U : ℝ → H →L[ℂ] H} (hU : UnitaryGroup U) (S : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ)
    (ℓ : C(α, ℝ)) (hS : ∀ t v, S (U t v) = Lp.circleMul (Circle.exp.comp (t • ℓ)) (S v))
    (Φ : C(ℝ, Circle)) (f : ℝ →ᵇ ℂ) (hf : ∀ x, f x = Φ x) (v : H) :
    S (hU.functionalCalculus f v) = Lp.circleMul (Φ.comp ℓ) (S v) := by
  set T : H →L[ℂ] H :=
    (S.trans ((Lp.circleMul (Φ.comp ℓ)).trans S.symm)).toLinearIsometry.toContinuousLinearMap
    with hT
  have hTv : ∀ v, S (T v) = Lp.circleMul (Φ.comp ℓ) (S v) := fun v => by simp [hT]
  have key : T = hU.functionalCalculus f := by
    rw [hU.functionalCalculus_eq_calculus]
    refine hU.eq_calculus_of_inner fun v => ?_
    have := isFiniteMeasure_density ℓ (S v)
    rw [← hU.inner_calculus, hU.inner_calculus_of_charFun f
      (μ := (μ.withDensity fun a => ‖S v a‖ₑ ^ 2).map ℓ) fun t => ?_, ← S.inner_map_map, hTv,
      inner_circleMul_comp]
    · simp [hf]
    · rw [← S.inner_map_map, hS, show Circle.exp.comp (t • ℓ) =
        (Circle.exp.comp ⟨fun x : ℝ => t * x, by fun_prop⟩).comp ℓ from rfl, inner_circleMul_comp,
        charFun_apply_real]
      simp
  rw [← key, hTv]

end Multiplication

section Fourier

/-- The Fourier transform on `L²` turns the translation `f ↦ f (· + v)` into the multiplication by
`exp (2πi ⟪v, ·⟫)`. -/
theorem fourierTransform_translation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (v : E)
    (f : Lp ℂ 2 (volume : Measure E)) :
    Lp.fourierTransformₗᵢ E ℂ (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E => x + v)
        (measurePreserving_add_right volume v) f) =
      Lp.circleMul (Circle.exp.comp ⟨fun ξ => 2 * Real.pi * ⟪v, ξ⟫_ℝ, by fun_prop⟩)
        (Lp.fourierTransformₗᵢ E ℂ f) := by
  set m : C(E, Circle) := Circle.exp.comp ⟨fun ξ => 2 * Real.pi * ⟪v, ξ⟫_ℝ, by fun_prop⟩
  set T := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ (fun x : E => x + v)
    (measurePreserving_add_right volume v)
  refine (SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top).induction_on f (isClosed_eq ?_ ?_) fun φ => ?_
  · exact (LinearIsometryEquiv.continuous _).comp T.continuous
  · exact (LinearIsometryEquiv.continuous _).comp (LinearIsometryEquiv.continuous _)
  change 𝓕 (T (φ.toLp 2 volume)) = Lp.circleMul m (𝓕 (φ.toLp 2 volume))
  have hT : T (φ.toLp 2 volume) = (φ.compSubConstCLM ℂ (-v)).toLp 2 := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving (φ.toLp 2 volume)
        (measurePreserving_add_right volume v),
      (measurePreserving_add_right volume v).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2 volume), (φ.compSubConstCLM ℂ (-v)).coeFn_toLp 2 volume] with x h1 h2 h3
    rw [show (T (φ.toLp 2 volume) : E → ℂ) x = _ from h1, h2, h3,
      SchwartzMap.compSubConstCLM_apply, Function.comp_apply, sub_neg_eq_add]
  rw [hT, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_circleMul_apply m ((𝓕 φ).toLp 2 volume), (𝓕 φ).coeFn_toLp 2 volume,
    (𝓕 (φ.compSubConstCLM ℂ (-v))).coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe,
    show (φ.compSubConstCLM ℂ (-v) : E → ℂ) = fun x => φ (x + v) from funext fun x => by simp]
  refine (congrFun (VectorFourier.fourierIntegral_comp_add_right 𝐞 volume (innerₗ E)
    (φ : E → ℂ) v) ξ).trans ?_
  rw [Circle.smul_def, smul_eq_mul]
  rfl

/-- The Fourier transform on `L²(ℝ^I)`. -/
def fourierPi (I : Type*) [Fintype I] :
    Schrodinger.L2 I ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ I)) :=
  (Lp.compMeasurableEquiv (MeasurableEquiv.toLp 2 (I → ℝ))
    (PiLp.volume_preserving_toLp I)).symm.trans (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ I) ℂ)

/-- The Fourier transform turns the translations of `ℝ^I` into multiplications. -/
theorem fourierPi_translation {I : Type*} [Fintype I] (v : I → ℝ) (h : Schrodinger.L2 I) :
    fourierPi I (Schrodinger.translation v h) = Lp.circleMul (Circle.exp.comp
      ⟨fun ξ : EuclideanSpace ℝ I => 2 * Real.pi * ⟪WithLp.toLp 2 v, ξ⟫_ℝ, by fun_prop⟩)
        (fourierPi I h) := by
  have hP := PiLp.volume_preserving_toLp I
  have hv := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ I)) (WithLp.toLp 2 v)
  set T := Lp.compMeasurableEquiv (MeasurableEquiv.toLp 2 (I → ℝ)) hP
  obtain ⟨f, rfl⟩ := T.surjective h
  rw [fourierPi, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, ← fourierTransform_translation]
  congr 1
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine Lp.ext ?_
  filter_upwards [Schrodinger.coeFn_translation v (T f),
    (measurePreserving_add_right (volume : Measure (I → ℝ)) v).quasiMeasurePreserving.ae
      (Lp.coeFn_compMeasurePreserving f hP),
    Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℂ _ hv f) hP,
    hP.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f hv)] with y h1 h2 h3 h4
  exact (h1.trans h2).trans (h3.trans h4).symm

end Fourier

section Dilation

variable {I : Type*} [Fintype I]

/-- The image of Lebesgue measure under a change of scale. -/
theorem map_smul_volume (r : ℝˣ) : Measure.map (fun a : I → ℝ => (r : ℝ) • a) volume =
    ENNReal.ofReal |((r : ℝ) ^ Fintype.card I)⁻¹| • (volume : Measure (I → ℝ)) := by
  rw [Measure.map_addHaar_smul volume r.ne_zero, Module.finrank_fintype_fun_eq_card]

/-- Square integrable functions stay so after a change of scale. -/
theorem memLp_comp_smul (r : ℝˣ) (h : Schrodinger.L2 I) :
    MemLp (fun a => h ((r : ℝ) • a)) 2 (volume : Measure (I → ℝ)) := by
  have hm : MemLp h 2 (Measure.map (fun a : I → ℝ => (r : ℝ) • a) volume) := by
    rw [map_smul_volume]
    exact (Lp.memLp h).smul_measure ENNReal.ofReal_ne_top
  exact hm.comp_of_map (by fun_prop)

/-- Inverse images of null sets under a change of scale are null sets. -/
theorem quasiMeasurePreserving_smul (r : ℝˣ) :
    Measure.QuasiMeasurePreserving (fun a : I → ℝ => (r : ℝ) • a) volume volume :=
  ⟨by fun_prop, by rw [map_smul_volume]; exact Measure.smul_absolutelyContinuous⟩

/-- The change of scale `h ↦ |r| ^ (n / 2) h (r ·)` on `L²(ℝ^n)`, an isometry. -/
def dilationIsometry (r : ℝˣ) : Schrodinger.L2 I →ₗᵢ[ℂ] Schrodinger.L2 I where
  toFun h := ((Real.sqrt (|(r : ℝ)| ^ Fintype.card I) : ℝ) : ℂ) • (memLp_comp_smul r h).toLp _
  map_add' g h := by
    rw [← smul_add, ← MemLp.toLp_add]
    congr 1
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(quasiMeasurePreserving_smul r).ae (Lp.coeFn_add g h)] with a ha
    exact ha
  map_smul' c h := by
    rw [RingHom.id_apply, smul_comm, ← MemLp.toLp_const_smul c (memLp_comp_smul r h)]
    congr 1
    refine MemLp.toLp_congr _ _ ?_
    filter_upwards [(quasiMeasurePreserving_smul r).ae (Lp.coeFn_smul c h)] with a ha
    exact ha
  norm_map' h := by
    change ‖((Real.sqrt (|(r : ℝ)| ^ Fintype.card I) : ℝ) : ℂ) • (memLp_comp_smul r h).toLp _‖ = _
    rw [norm_smul, Lp.norm_toLp, Lp.norm_def]
    have hs : AEStronglyMeasurable h (Measure.map (fun a : I → ℝ => (r : ℝ) • a) volume) := by
      rw [map_smul_volume]
      exact (Lp.aestronglyMeasurable h).smul_measure _
    have e : eLpNorm (fun a => h ((r : ℝ) • a)) 2 (volume : Measure (I → ℝ)) =
        eLpNorm h 2 (Measure.map (fun a : I → ℝ => (r : ℝ) • a) volume) :=
      (eLpNorm_map_measure hs (by fun_prop)).symm
    have hr : 0 < |(r : ℝ)| ^ Fintype.card I := pow_pos (abs_pos.2 r.ne_zero) _
    have hc : Real.sqrt (|(r : ℝ)| ^ Fintype.card I) *
        (|(r : ℝ)| ^ Fintype.card I)⁻¹ ^ (1 / (2 : ENNReal)).toReal = 1 := by
      rw [show (1 / (2 : ENNReal)).toReal = 1 / 2 by simp, ← Real.sqrt_eq_rpow,
        ← Real.sqrt_mul hr.le, mul_inv_cancel₀ hr.ne', Real.sqrt_one]
    rw [e, map_smul_volume, eLpNorm_smul_measure_of_ne_top (by norm_num), smul_eq_mul,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (abs_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_inv, abs_pow, ← mul_assoc,
      hc, one_mul]

/-- The values of a change of scale, almost everywhere. -/
theorem coeFn_dilationIsometry (r : ℝˣ) (h : Schrodinger.L2 I) :
    (dilationIsometry r h : (I → ℝ) → ℂ) =ᵐ[volume]
      fun a => Real.sqrt (|(r : ℝ)| ^ Fintype.card I) * h ((r : ℝ) • a) := by
  filter_upwards [Lp.coeFn_smul ((Real.sqrt (|(r : ℝ)| ^ Fintype.card I) : ℝ) : ℂ)
    ((memLp_comp_smul r h).toLp _), (memLp_comp_smul r h).coeFn_toLp] with a h1 h2
  rw [show (dilationIsometry r h : (I → ℝ) → ℂ) a = _ from h1, Pi.smul_apply, h2, smul_eq_mul]

/-- Opposite changes of scale cancel. -/
theorem dilationIsometry_apply_inv (r : ℝˣ) (h : Schrodinger.L2 I) :
    dilationIsometry r (dilationIsometry r⁻¹ h) = h := by
  refine Lp.ext ?_
  filter_upwards [coeFn_dilationIsometry r (dilationIsometry r⁻¹ h),
    (quasiMeasurePreserving_smul r).ae (coeFn_dilationIsometry r⁻¹ h)] with a h1 h2
  have hr : 0 < |(r : ℝ)| ^ Fintype.card I := pow_pos (abs_pos.2 r.ne_zero) _
  rw [h1, h2, ← mul_assoc, ← Complex.ofReal_mul, ← Real.sqrt_mul hr.le, ← mul_pow, ← abs_mul,
    smul_smul]
  simp

/-- The change of scale `h ↦ |r| ^ (n / 2) h (r ·)` as a unitary operator on `L²(ℝ^n)`. -/
def dilation (r : ℝˣ) : Schrodinger.L2 I ≃ₗᵢ[ℂ] Schrodinger.L2 I :=
  LinearIsometryEquiv.ofSurjective (dilationIsometry r) fun h =>
    ⟨_, dilationIsometry_apply_inv r h⟩

end Dilation

end SharedLemmas.ClusterIntertwiner

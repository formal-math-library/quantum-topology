import Canon.Other.Proofs.Lemmas.Analysis.CompactParameterIntegral
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.Barycentre
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.BoundaryCoupling
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FormOrthogonal

/-!
# The equation of the barycentres

The barycentre of the measure of a point, as a function of a form `t` of the point, is the zero `u`
of `∫ poisson t θ • ⟨u, η⟩⁻¹ • η - u`, a continuously differentiable map of pairs of timelike forms.
Its derivative in `u` is injective at a barycentre when the measure has no atoms, as the average of
`(⟨v, η⟩ / ⟨y, η⟩)²` is then less than the square of `v` negated.

## Main definitions

* `Canon.UpperHalfSpace3.barycentreDefect`

## Main results

* `Canon.UpperHalfSpace3.contDiffOn_barycentreDefect`
* `Canon.UpperHalfSpace3.integral_formInner_sq_div_lt`
* `Canon.UpperHalfSpace3.IsBarycentre.eq_zero_of_linearised`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Canon.UpperHalfSpace3

/-- The integrand of the equation of the barycentres at a pair of forms. -/
def defectKernel (q : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (z : IdealSphere × IdealSphere) : Fin 4 → ℝ :=
  (formInner q.1 q.1 / (formInner q.1 z.1.1 ^ 2 * formInner q.2 z.2.1)) • z.2.1

/-- The derivative of the integrand. -/
def defectKernelDeriv (q : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (z : IdealSphere × IdealSphere) :
    ((Fin 4 → ℝ) × (Fin 4 → ℝ)) →L[ℝ] Fin 4 → ℝ :=
  ((2 / (formInner q.1 z.1.1 ^ 2 * formInner q.2 z.2.1)) •
      (formCLM q.1).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) -
    (2 * formInner q.1 q.1 / (formInner q.1 z.1.1 ^ 3 * formInner q.2 z.2.1)) •
      (formCLM z.1.1).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) -
    (formInner q.1 q.1 / (formInner q.1 z.1.1 ^ 2 * formInner q.2 z.2.1 ^ 2)) •
      (formCLM z.2.1).comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).smulRight z.2.1

/-- The derivative of the integrand, applied. -/
theorem defectKernelDeriv_apply (q : (Fin 4 → ℝ) × (Fin 4 → ℝ)) (z : IdealSphere × IdealSphere)
    (a b : Fin 4 → ℝ) : defectKernelDeriv q z (a, b) =
      (2 / (formInner q.1 z.1.1 ^ 2 * formInner q.2 z.2.1) * formInner q.1 a -
        2 * formInner q.1 q.1 / (formInner q.1 z.1.1 ^ 3 * formInner q.2 z.2.1) *
          formInner z.1.1 a -
        formInner q.1 q.1 / (formInner q.1 z.1.1 ^ 2 * formInner q.2 z.2.1 ^ 2) *
          formInner z.2.1 b) • z.2.1 := by
  simp [defectKernelDeriv]

/-- The defect of a pair of forms from the equation of the barycentres. -/
def barycentreDefect (P : Measure (IdealSphere × IdealSphere))
    (q : (Fin 4 → ℝ) × (Fin 4 → ℝ)) : Fin 4 → ℝ :=
  ∫ z, defectKernel q z ∂P - q.2

variable {P : Measure (IdealSphere × IdealSphere)} [IsFiniteMeasure P]
  {q : (Fin 4 → ℝ) × (Fin 4 → ℝ)}

/-- The integrand is continuous on the pairs of ideal points. -/
theorem continuous_defectKernel (hq : q ∈ timelike ×ˢ timelike) :
    Continuous (defectKernel q) := by
  have hd : ∀ z : IdealSphere × IdealSphere,
      formInner q.1 z.1.1 ^ 2 * formInner q.2 z.2.1 ≠ 0 := fun z =>
    (mul_pos (pow_pos (formInner_pos hq.1 z.1.isConeForm) 2)
      (formInner_pos hq.2 z.2.isConeForm)).ne'
  unfold defectKernel
  fun_prop (disch := exact hd)

/-- The derivative of the integrand is continuous in both variables. -/
theorem continuousOn_defectKernelDeriv : ContinuousOn defectKernelDeriv.uncurry
    ((timelike ×ˢ timelike) ×ˢ (univ : Set (IdealSphere × IdealSphere))) := by
  refine continuousOn_iff_continuous_domRestrict.2 (continuous_clm_apply.2 fun b => ?_)
  obtain ⟨a, b⟩ := b
  simp only [Function.uncurry, domRestrict_apply, defectKernelDeriv_apply]
  have h1 := fun r : ↥((timelike ×ˢ timelike) ×ˢ (univ : Set (IdealSphere × IdealSphere))) =>
    formInner_pos r.2.1.1 r.1.2.1.isConeForm
  have h2 := fun r : ↥((timelike ×ˢ timelike) ×ˢ (univ : Set (IdealSphere × IdealSphere))) =>
    formInner_pos r.2.1.2 r.1.2.2.isConeForm
  have d1 := fun r n => mul_ne_zero (pow_ne_zero n (h1 r).ne') (h2 r).ne'
  have d2 := fun r n m => mul_ne_zero (pow_ne_zero n (h1 r).ne') (pow_ne_zero m (h2 r).ne')
  fun_prop (disch := first | exact fun r => d1 r _ | exact fun r => d2 r _ _)

/-- `defectKernelDeriv` is the derivative of the integrand. -/
theorem hasFDerivAt_defectKernel (hq : q ∈ timelike ×ˢ timelike)
    (z : IdealSphere × IdealSphere) :
    HasFDerivAt (defectKernel · z) (defectKernelDeriv q z) q := by
  have hT := (formInner_pos hq.1 z.1.isConeForm).ne'
  have hU := (formInner_pos hq.2 z.2.isConeForm).ne'
  have h0 : HasFDerivAt (fun r : (Fin 4 → ℝ) × (Fin 4 → ℝ) => formCLM r.1 r.1)
      ((formCLM q.1).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) +
        (formCLM.comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))).flip q.1) q :=
    ((formCLM.hasFDerivAt).comp q hasFDerivAt_fst).clm_apply hasFDerivAt_fst
  have h1 : HasFDerivAt (fun r : (Fin 4 → ℝ) × (Fin 4 → ℝ) => formCLM z.1.1 r.1)
      ((formCLM z.1.1).comp (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) q :=
    ((formCLM z.1.1).hasFDerivAt).comp q hasFDerivAt_fst
  have h2 : HasFDerivAt (fun r : (Fin 4 → ℝ) × (Fin 4 → ℝ) => formCLM z.2.1 r.2)
      ((formCLM z.2.1).comp (ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ))) q :=
    ((formCLM z.2.1).hasFDerivAt).comp q hasFDerivAt_snd
  have hne : formCLM z.1.1 q.1 ^ 2 * formCLM z.2.1 q.2 ≠ 0 := by
    simp [formInner_comm z.1.1, formInner_comm z.2.1, hT, hU]
  have := (h0.mul ((hasFDerivAt_inv hne).comp q ((h1.pow 2).mul h2))).smul_const z.2.1
  refine (this.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)).congr_fderiv ?_
  · simp [defectKernel, div_eq_mul_inv, formInner_comm z.1.1, formInner_comm z.2.1]
  · refine ContinuousLinearMap.ext fun ab => ?_
    obtain ⟨a, b⟩ := ab
    rw [defectKernelDeriv_apply]
    simp only [ContinuousLinearMap.smulRight_apply, add_apply, smul_apply, Pi.mul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, formCLM_apply,
      formInner_comm z.1.1 q.1, formInner_comm z.2.1 q.2, formInner_comm a q.1]
    congr 1
    field_simp
    ring

/-- The defect is continuously differentiable on pairs of timelike forms. -/
theorem contDiffOn_barycentreDefect :
    ContDiffOn ℝ 1 (barycentreDefect P) (timelike ×ˢ timelike) :=
  (contDiffOn_integral_of_compactSpace (isOpen_timelike.prod isOpen_timelike)
    (fun _ hq => continuous_defectKernel hq) continuousOn_defectKernelDeriv
    fun _ hq z => hasFDerivAt_defectKernel hq z).sub contDiff_snd.contDiffOn

/-- The derivative of the defect. -/
theorem hasFDerivAt_barycentreDefect (hq : q ∈ timelike ×ˢ timelike) :
    HasFDerivAt (barycentreDefect P)
      (∫ z, defectKernelDeriv q z ∂P - ContinuousLinearMap.snd ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)) q :=
  (hasFDerivAt_integral_of_compactSpace (isOpen_timelike.prod isOpen_timelike)
    (fun _ hq => continuous_defectKernel hq) continuousOn_defectKernelDeriv
    (fun _ hq z => hasFDerivAt_defectKernel hq z) hq).sub hasFDerivAt_snd

/-- The derivative of the integrand is integrable. -/
theorem integrable_defectKernelDeriv (hq : q ∈ timelike ×ˢ timelike) :
    Integrable (defectKernelDeriv q) P :=
  (continuousOn_defectKernelDeriv.comp_continuous (Continuous.prodMk_right q) fun _ =>
    ⟨hq, trivial⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [IsFiniteMeasure P] in
/-- Integrals against the measure of a point, on the pairs. -/
theorem integral_targetMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : UpperHalfSpace3) {g : IdealSphere → E} (hg : Continuous g) :
    ∫ η, g η ∂targetMeasure P x = ∫ z, poisson x z.1 • g z.2 ∂P := by
  rw [targetMeasure, integral_map measurable_snd.aemeasurable
      hg.stronglyMeasurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (poisson_pos _ _).le]

/-- The kernel at the point of a form. -/
theorem poisson_rayPoint {t : Fin 4 → ℝ} (ht : t ∈ timelike) (θ : IdealSphere) :
    poisson (rayPoint t) θ = formInner t t / formInner t θ.1 ^ 2 := by
  have hs := Real.sqrt_pos.2 (formInner_self_pos ht)
  have e : formInner t θ.1 = √(formInner t t) * formInner (lorentzPoint (rayPoint t)) θ.1 := by
    conv_lhs => rw [eq_smul_lorentzPoint ht, ← one_smul ℝ θ.1]
    rw [formInner_smul_smul, mul_one]
  have := (θ.formInner_pos (rayPoint t)).ne'
  rw [poisson, e, mul_pow, Real.sq_sqrt (formInner_self_pos ht).le,
    div_mul_cancel_left₀ (formInner_self_pos ht).ne']

omit [IsFiniteMeasure P] in
/-- The defect through the measure of the point of the first form. -/
theorem barycentreDefect_eq {t u : Fin 4 → ℝ} (ht : t ∈ timelike) (hu : u ∈ timelike) :
    barycentreDefect P (t, u) =
      ∫ η, (formInner u η.1)⁻¹ • η.1 ∂targetMeasure P (rayPoint t) - u := by
  have hd : ∀ η : IdealSphere, formInner u η.1 ≠ 0 := fun η => (formInner_pos hu η.isConeForm).ne'
  rw [barycentreDefect, integral_targetMeasure _ (by fun_prop (disch := exact hd))]
  simp only [defectKernel, poisson_rayPoint ht, smul_smul, ← div_eq_mul_inv, div_div]

/-- Without atoms the bound on the product with a form orthogonal to a point is strict on
average. -/
theorem integral_formInner_sq_div_lt {σ : Measure IdealSphere} [IsProbabilityMeasure σ]
    [NullSingletonClass σ] (y : UpperHalfSpace3) {v : Fin 4 → ℝ}
    (horth : formInner (lorentzPoint y) v = 0) (hne : v ≠ 0) :
    ∫ η, formInner v η.1 ^ 2 / formInner (lorentzPoint y) η.1 ^ 2 ∂σ < -formInner v v := by
  set Y := lorentzPoint y with hY
  have hd : ∀ η : IdealSphere, formInner Y η.1 ≠ 0 := fun η => (η.formInner_pos y).ne'
  set f : IdealSphere → ℝ := fun η => formInner v η.1 ^ 2 / formInner Y η.1 ^ 2
  have hfc : Continuous f := by
    fun_prop (disch := exact fun η => pow_ne_zero 2 (hd η))
  have hle : ∀ η, f η ≤ -formInner v v := fun η =>
    (div_le_iff₀ (pow_pos (η.formInner_pos y) 2)).2 (formInner_sq_le_of_orthogonal y η horth)
  have hfi : Integrable f σ :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine lt_of_le_of_ne ((integral_mono hfi (integrable_const _) hle).trans_eq ?_) fun he => ?_
  · rw [integral_const, probReal_univ, one_smul]
  have hae : ∀ᵐ η ∂σ, -formInner v v - f η = 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun η => sub_nonneg.2 (hle η))
      ((integrable_const _).sub hfi)).1 ?_
    rw [integral_sub (integrable_const _) hfi, he, integral_const, probReal_univ, one_smul,
      sub_self]
  have hfin := (finite_setOf_formInner_sq_eq y horth hne).measure_zero σ
  have hnull : σ univ = 0 := by
    refine le_antisymm ?_ bot_le
    rw [← hfin]
    refine measure_mono_ae ?_
    filter_upwards [hae] with η hη _
    have := sub_eq_zero.1 hη
    simp only [f] at this
    rw [eq_div_iff (pow_ne_zero 2 (hd η))] at this
    exact this.symm
  simp at hnull

/-- An injectivity of the linearised equation at a barycentre. -/
theorem IsBarycentre.eq_zero_of_linearised {σ : Measure IdealSphere} [IsProbabilityMeasure σ]
    [NullSingletonClass σ] {y : UpperHalfSpace3} (hy : IsBarycentre σ y) {v : Fin 4 → ℝ}
    (hv : ∫ η, (formInner v η.1 / formInner (lorentzPoint y) η.1 ^ 2) • η.1 ∂σ + v = 0) :
    v = 0 := by
  set Y := lorentzPoint y with hY
  have hd : ∀ η : IdealSphere, formInner Y η.1 ≠ 0 := fun η => (η.formInner_pos y).ne'
  have hint : Continuous fun η : IdealSphere => (formInner v η.1 / formInner Y η.1 ^ 2) • η.1 := by
    fun_prop (disch := exact fun η => pow_ne_zero 2 (hd η))
  have hI : Integrable (fun η : IdealSphere => (formInner v η.1 / formInner Y η.1 ^ 2) • η.1) σ :=
    hint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have key : ∀ w, ∫ η, formInner v η.1 / formInner Y η.1 ^ 2 * formInner w η.1 ∂σ =
      -formInner w v := fun w => by
    have := congrArg (formCLM w) hv
    rw [map_add, map_zero, ← (formCLM w).integral_comp_comm hI] at this
    simp only [_root_.map_smul, formCLM_apply, smul_eq_mul] at this
    linarith
  have hb : ∫ η, (formInner Y η.1)⁻¹ * formInner v η.1 ∂σ = formInner v Y := by
    have := congrArg (formCLM v) hy
    rw [← (formCLM v).integral_comp_comm
      ((show Continuous fun η : IdealSphere => (formInner Y η.1)⁻¹ • η.1 by
        fun_prop (disch := exact hd)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))] at this
    simpa only [_root_.map_smul, formCLM_apply, smul_eq_mul] using this
  have horth : formInner Y v = 0 := by
    have := key Y
    rw [show (fun η : IdealSphere => formInner v η.1 / formInner Y η.1 ^ 2 * formInner Y η.1) =
      fun η => (formInner Y η.1)⁻¹ * formInner v η.1 from funext fun η => by
        have := hd η; field_simp, hb, formInner_comm v Y] at this
    linarith
  by_contra hne
  refine (integral_formInner_sq_div_lt (σ := σ) y horth hne).ne ?_
  rw [show (fun η : IdealSphere => formInner v η.1 ^ 2 / formInner Y η.1 ^ 2) =
    fun η => formInner v η.1 / formInner Y η.1 ^ 2 * formInner v η.1 from
      funext fun η => by ring, key v]

end Canon.UpperHalfSpace3

end

import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.FormOrthogonal
import Canon.Other.Proofs.Lemmas.MeasureTheory.WeakLimit
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Barycentres of measures on the sphere at infinity

A point is the barycentre of a measure when the null forms, scaled to product one with the form of
the point, average to that form: there the gradient of the averaged Busemann function vanishes.

A probability measure without atoms has exactly one barycentre: two would make the reverse
Cauchy–Schwarz inequality an equality almost everywhere, and the averaged Busemann function is
proper, so has a least value. The barycentre is continuous in the measure.

## Main definitions

* `Canon.UpperHalfSpace3.IsBarycentre`

## Main results

* `Canon.UpperHalfSpace3.existsUnique_isBarycentre`
* `Canon.UpperHalfSpace3.tendsto_isBarycentre`
-/

noncomputable section

open MeasureTheory Set Filter Topology

namespace Canon.UpperHalfSpace3

/-- The null forms scaled at the point average to its form. -/
def IsBarycentre (σ : Measure IdealSphere) (y : UpperHalfSpace3) : Prop :=
  ∫ η, (formInner (lorentzPoint y) η.1)⁻¹ • η.1 ∂σ = lorentzPoint y

namespace IdealSphere

/-- A form of the cone of trace two is orthogonal to at most one point of the sphere. -/
theorem subsingleton_formInner_nonpos {b : Fin 4 → ℝ} (hb : IsConeForm b) (ht : formTrace b = 2) :
    {η : IdealSphere | formInner b η.1 ≤ 0}.Subsingleton := by
  suffices h : ∀ η : IdealSphere, formInner b η.1 ≤ 0 → η.1 = b from
    fun η hη η' hη' => Subtype.ext ((h η hη).trans (h η' hη').symm)
  intro η hη
  have h0 : formInner b η.1 = 0 := le_antisymm hη (formInner_nonneg hb η.isConeForm)
  have hbb : formInner b b = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (formInner_nonneg hb hb)
    exact (UpperHalfSpace3.formInner_pos (hb.mem_timelike hpos) η.isConeForm).ne' h0
  rw [eq_smul_of_formInner_eq_zero hbb hb.2.2.2.ne' h0, ht, div_self two_ne_zero, one_smul]

end IdealSphere

/-- The part of the form of a point orthogonal to the form of another, and its square. -/
theorem formInner_sub_cosh_smul (p q : UpperHalfSpace3) :
    formInner (lorentzPoint p)
        (lorentzPoint q + -Real.cosh (dist p q) • lorentzPoint p) = 0 ∧
      formInner (lorentzPoint q + -Real.cosh (dist p q) • lorentzPoint p)
        (lorentzPoint q + -Real.cosh (dist p q) • lorentzPoint p) =
          1 - Real.cosh (dist p q) ^ 2 := by
  constructor
  · rw [formInner_add_right, formInner_smul_right, formInner_lorentzPoint, formInner_lorentzPoint,
      dist_self, Real.cosh_zero]
    ring
  · rw [formInner_add_smul_self, formInner_lorentzPoint_self, formInner_lorentzPoint_self,
      formInner_lorentzPoint, dist_comm q p]
    ring

/-- The ratio `r` of the products with two points has `r + r⁻¹` at most twice the hyperbolic
cosine of their distance. -/
theorem ratio_sq_add_one_le (p q : UpperHalfSpace3) (η : IdealSphere) :
    let r := formInner (lorentzPoint q) η.1 / formInner (lorentzPoint p) η.1
    r ^ 2 + 1 ≤ 2 * r * Real.cosh (dist p q) ∧
      (r ^ 2 + 1 = 2 * r * Real.cosh (dist p q) →
        formInner (lorentzPoint q + -Real.cosh (dist p q) • lorentzPoint p) η.1 ^ 2 =
          -formInner (lorentzPoint q + -Real.cosh (dist p q) • lorentzPoint p)
              (lorentzPoint q + -Real.cosh (dist p q) • lorentzPoint p) *
            formInner (lorentzPoint p) η.1 ^ 2) := by
  intro r
  obtain ⟨ho, hq⟩ := formInner_sub_cosh_smul p q
  have h := formInner_sq_le_of_orthogonal p η ho
  set c := Real.cosh (dist p q)
  have hs := η.formInner_pos p
  have he : formInner (lorentzPoint q + -c • lorentzPoint p) η.1 =
      (r - c) * formInner (lorentzPoint p) η.1 := by
    rw [formInner_comm, formInner_add_right, formInner_smul_right, formInner_comm η.1,
      formInner_comm η.1, sub_mul, div_mul_cancel₀ _ hs.ne']
    ring
  rw [he, hq, mul_pow] at h ⊢
  refine ⟨by linarith [le_of_mul_le_mul_right h (pow_pos hs 2)], fun h' => ?_⟩
  congr 1
  linarith

/-- The product with the form of a point is at least half the inverse of the hyperbolic cosine
of the distance of the point from `(0, 1)`. -/
theorem one_le_formInner_mul (p : UpperHalfSpace3) (η : IdealSphere) :
    1 ≤ 2 * formInner (lorentzPoint p) η.1 * Real.cosh (dist default p) := by
  have h := (ratio_sq_add_one_le default p η).1
  rw [η.formInner_default, div_one] at h
  nlinarith [sq_nonneg (formInner (lorentzPoint p) η.1)]

variable {σ : Measure IdealSphere} {y : UpperHalfSpace3}

/-- The scaled null forms are continuous in the ideal point. -/
theorem continuous_scaled (y : UpperHalfSpace3) :
    Continuous fun η : IdealSphere => (formInner (lorentzPoint y) η.1)⁻¹ • η.1 :=
  ((continuous_formInner continuous_const IdealSphere.continuous_val).inv₀
    fun η => (η.formInner_pos y).ne').smul IdealSphere.continuous_val

/-- The scaled null forms of a barycentre are integrable. -/
theorem IsBarycentre.integrable (h : IsBarycentre σ y) :
    Integrable (fun η : IdealSphere => (formInner (lorentzPoint y) η.1)⁻¹ • η.1) σ := by
  refine Classical.byContradiction fun hn => ?_
  have h1 := formInner_lorentzPoint_self y
  rw [← h.trans rfl, integral_undef hn] at h1
  simp [formInner] at h1

/-- Isometries carry barycentres to barycentres. -/
theorem IsBarycentre.map_smul (h : IsBarycentre σ y) (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :
    IsBarycentre (σ.map (e • ·)) (e y) := by
  have hm : Measurable fun η : IdealSphere => e • η := (continuous_const_smul e).measurable
  rw [IsBarycentre, integral_map hm.aemeasurable (continuous_scaled _).aestronglyMeasurable,
    ← formAction_lorentzPoint e y]
  conv_rhs => rw [← h, ← ContinuousLinearMap.integral_comp_comm _ h.integrable]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  have ht := (IdealSphere.formTrace_formAction_pos e η).ne'
  have hp := (η.formInner_pos y).ne'
  simp only [IdealSphere.coe_smul, formInner_smul_right, formInner_formAction, _root_.map_smul,
    smul_smul]
  congr 1
  field_simp

/-- Pairing the equation of a barycentre with a form. -/
theorem IsBarycentre.integral_formInner (h : IsBarycentre σ y) (v : Fin 4 → ℝ) :
    ∫ η, formInner v η.1 / formInner (lorentzPoint y) η.1 ∂σ = formInner v (lorentzPoint y) := by
  conv_rhs => rw [← formCLM_apply, ← h, ← (formCLM v).integral_comp_comm h.integrable]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  simp only [formCLM_apply, formInner_smul_right, div_eq_inv_mul]

variable [IsProbabilityMeasure σ] [NullSingletonClass σ]

/-- The ratio of two products is continuous in the ideal point. -/
theorem continuous_ratio (v : Fin 4 → ℝ) (y : UpperHalfSpace3) :
    Continuous fun η : IdealSphere => formInner v η.1 / formInner (lorentzPoint y) η.1 :=
  (continuous_formInner continuous_const IdealSphere.continuous_val).div
    (continuous_formInner continuous_const IdealSphere.continuous_val)
    fun η => (η.formInner_pos y).ne'

/-- Continuous functions on the sphere are integrable. -/
theorem IdealSphere.integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {μ : Measure IdealSphere}
    [IsFiniteMeasure μ] {f : IdealSphere → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- A measure without atoms has at most one barycentre. -/
theorem IsBarycentre.eq {y' : UpperHalfSpace3} (h : IsBarycentre σ y) (h' : IsBarycentre σ y') :
    y = y' := by
  by_contra hne
  set P := lorentzPoint y
  set Q := lorentzPoint y'
  set c := Real.cosh (dist y y')
  have hc : 1 < c := Real.one_lt_cosh.2 (dist_ne_zero.2 hne)
  set r : IdealSphere → ℝ := fun η => formInner Q η.1 / formInner P η.1
  set r' : IdealSphere → ℝ := fun η => formInner P η.1 / formInner Q η.1
  have hrp : ∀ η, 0 < r η := fun η => div_pos (η.formInner_pos y') (η.formInner_pos y)
  have hr' : ∀ η, r' η = (r η)⁻¹ := fun η => (inv_div _ _).symm
  have hnn : ∀ η, 0 ≤ 2 * c - r η - r' η := fun η => by
    have := (ratio_sq_add_one_le y y' η).1
    have hr0 := (hrp η).ne'
    have e : 2 * c - r η - r' η = (2 * r η * c - (r η ^ 2 + 1)) / r η := by
      rw [hr']; field_simp; ring
    rw [e]
    exact div_nonneg (sub_nonneg.2 this) (hrp η).le
  have hi : Integrable r σ := IdealSphere.integrable_of_continuous (continuous_ratio Q y)
  have hi' : Integrable r' σ := IdealSphere.integrable_of_continuous (continuous_ratio P y')
  have hint : ∫ η, 2 * c - r η - r' η ∂σ = 0 := by
    rw [integral_sub ((integrable_const (2 * c)).sub' hi) hi', integral_sub (integrable_const _) hi,
      h.integral_formInner, h'.integral_formInner, integral_const, formInner_lorentzPoint,
      formInner_lorentzPoint, dist_comm y' y, probReal_univ, one_smul]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
    (((integrable_const _).sub hi).sub hi')).1 hint
  obtain ⟨ho, hq⟩ := formInner_sub_cosh_smul y y'
  have hu : Q + -c • P ≠ 0 := fun h0 => by
    rw [h0] at hq
    simp [formInner] at hq
    nlinarith
  have hfin := (finite_setOf_formInner_sq_eq y ho hu).measure_zero σ
  have hnull : σ univ = 0 := by
    refine le_antisymm ((measure_mono_ae ?_).trans hfin.le) bot_le
    filter_upwards [hae] with η hη _
    refine (ratio_sq_add_one_le y y' η).2 ?_
    have hη' : 2 * c - r η - (r η)⁻¹ = 0 := by simpa [hr'] using hη
    have := (hrp η).ne'
    field_simp at hη'
    linarith
  simp at hnull

/-- The ideal points nearly orthogonal to a form of the cone have small measure. -/
theorem exists_small_formInner {b : Fin 4 → ℝ} (hb : IsConeForm b) (ht : formTrace b = 2)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > (0 : ℝ), σ.real {η | formInner b η.1 ≤ δ} < ε := by
  have hd : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun n => by positivity
  set S : ℕ → Set IdealSphere := fun n => {η | formInner b η.1 ≤ ((n : ℝ) + 1)⁻¹}
  have hlim := tendsto_measure_iInter_atTop (μ := σ) (s := S)
    (fun n => ((isClosed_le (continuous_formInner
      continuous_const IdealSphere.continuous_val)
      continuous_const).measurableSet).nullMeasurableSet)
    (fun m n hmn η (hη : formInner b η.1 ≤ ((n : ℝ) + 1)⁻¹) =>
      show formInner b η.1 ≤ ((m : ℝ) + 1)⁻¹ from hη.trans (inv_anti₀ (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hmn 1))) ⟨0, measure_ne_top σ _⟩
  have h0 : σ (⋂ n, S n) = 0 := by
    refine Subsingleton.measure_zero ((IdealSphere.subsingleton_formInner_nonpos hb ht).anti
      fun η hη => ?_) σ
    rw [mem_iInter] at hη
    exact ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (Eventually.of_forall fun n => by rw [one_div]; exact hη n)
  rw [h0] at hlim
  obtain ⟨n, hn⟩ := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).eventually_lt_const
    (u := ε) (by simpa using hε)).exists
  exact ⟨_, hd n, hn⟩

/-- Uniformly in the form, the ideal points nearly orthogonal to it have small measure. -/
theorem exists_small_formInner_uniform :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ b, IsConeForm b → formTrace b = 2 →
      σ.real {η | formInner b η.1 ≤ δ} < 1 / 4 := by
  obtain ⟨δ, hδ, h⟩ := isCompact_coneForm.induction_on
    (p := fun S => ∃ δ > (0 : ℝ), ∀ b ∈ S, σ.real {η | formInner b η.1 ≤ δ} < 1 / 4)
    ⟨1, one_pos, by simp⟩ (fun S S' hS ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun b hb => h b (hS hb)⟩)
    (fun S S' ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', fun b hb => by
      rcases hb with hb | hb
      · exact (measureReal_mono (s₂ := {η : IdealSphere | formInner b η.1 ≤ δ})
          fun η (hη : formInner b η.1 ≤ _) => hη.trans (min_le_left _ _)).trans_lt (h b hb)
      · exact (measureReal_mono (s₂ := {η : IdealSphere | formInner b η.1 ≤ δ'})
          fun η (hη : formInner b η.1 ≤ _) => hη.trans (min_le_right _ _)).trans_lt (h' b hb)⟩)
    (fun b₀ hb₀ => by
      obtain ⟨δ, hδ, h⟩ := exists_small_formInner (σ := σ) hb₀.1 hb₀.2
        (by norm_num : (0 : ℝ) < 1 / 4)
      have hc : Continuous fun z : (Fin 4 → ℝ) × IdealSphere => formInner z.1 z.2.1 := by fun_prop
      have hev : ∀ᶠ b in 𝓝 b₀, ∀ η ∈ (univ : Set IdealSphere),
          formInner b₀ η.1 < formInner b η.1 + δ / 2 := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun η _ => ?_
        exact (continuous_formInner continuous_const
          (IdealSphere.continuous_val.comp continuous_snd)).continuousAt.eventually_lt
          (hc.add continuous_const).continuousAt (by simp; linarith)
      refine ⟨_, mem_nhdsWithin_of_mem_nhds hev, δ / 2, by linarith, fun b hb => ?_⟩
      refine (measureReal_mono fun η hη => ?_).trans_lt h
      have := hb η (mem_univ _)
      show formInner b₀ η.1 ≤ δ
      linarith [show formInner b η.1 ≤ δ / 2 from hη])
  exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun b hb ht =>
    (measureReal_mono (s₂ := {η : IdealSphere | formInner b η.1 ≤ δ})
      fun η (hη : formInner b η.1 ≤ _) => hη.trans (min_le_left _ _)).trans_lt
      (h b ⟨hb, ht⟩)⟩

/-- The form of a point scaled to trace two. -/
theorem traceTwo_lorentzPoint (p : UpperHalfSpace3) :
    IsConeForm ((Real.cosh (dist default p))⁻¹ • lorentzPoint p) ∧
      formTrace ((Real.cosh (dist default p))⁻¹ • lorentzPoint p) = 2 := by
  have h := formTrace_lorentzPoint p
  refine ⟨(lorentzPoint_mem p).1.smul (inv_pos.2 (Real.cosh_pos _)), ?_⟩
  rw [_root_.map_smul, h, smul_eq_mul]
  field_simp [(Real.cosh_pos (dist default p)).ne']

/-- The logarithm of the product is continuous in the point and the ideal point. -/
theorem continuous_log_formInner : Continuous fun z : UpperHalfSpace3 × IdealSphere =>
    Real.log (formInner (lorentzPoint z.1) z.2.1) :=
  (continuous_formInner (continuous_lorentzPoint.comp continuous_fst)
    (IdealSphere.continuous_val.comp continuous_snd)).log
    fun z => (z.2.formInner_pos z.1).ne'

/-- The logarithm of the product with one point is integrable. -/
theorem integrable_log_formInner (y : UpperHalfSpace3) {μ : Measure IdealSphere}
    [IsFiniteMeasure μ] :
    Integrable (fun η : IdealSphere => Real.log (formInner (lorentzPoint y) η.1)) μ :=
  IdealSphere.integrable_of_continuous
    ((continuous_formInner continuous_const IdealSphere.continuous_val).log
    fun η => (η.formInner_pos y).ne')

/-- The averaged Busemann function has a least value. -/
theorem exists_forall_integral_log_le :
    ∃ y, ∀ z, ∫ η, Real.log (formInner (lorentzPoint y) η.1) ∂σ ≤
      ∫ η, Real.log (formInner (lorentzPoint z) η.1) ∂σ := by
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := exists_small_formInner_uniform (σ := σ)
  set h : UpperHalfSpace3 → ℝ := fun y => ∫ η, Real.log (formInner (lorentzPoint y) η.1) ∂σ
  have hpc := continuous_log_formInner
  have hcont : Continuous h := by
    have := continuous_parametric_integral_of_continuous (μ := σ)
      (f := fun y η => Real.log (formInner (lorentzPoint y) η.1)) hpc isCompact_univ
    simpa [setIntegral_univ] using this
  have hone : h default = 0 := by
    simp only [h, IdealSphere.formInner_default, Real.log_one, integral_zero]
  have hev : ∀ᶠ y in cocompact UpperHalfSpace3, h default ≤ h y := by
    set R := 2 * (-Real.log δ + Real.log 2) + Real.log 2
    refine mem_of_superset (isCompact_closedBall default R).compl_mem_cocompact fun y hy => ?_
    simp only [mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm y] at hy
    show h default ≤ h y
    set C := Real.cosh (dist default y) with hC
    have hCp : 0 < C := Real.cosh_pos _
    have hC1 : 1 ≤ C := Real.one_le_cosh _
    have hlog : dist default y - Real.log 2 ≤ Real.log C := by
      rw [← Real.log_exp (dist default y), ← Real.log_div (Real.exp_ne_zero _) two_ne_zero]
      exact Real.log_le_log (by positivity) (by
        rw [hC, Real.cosh_eq]; linarith [Real.exp_pos (-dist default y)])
    obtain ⟨hb, hbt⟩ := traceTwo_lorentzPoint y
    set S := {η : IdealSphere | formInner (C⁻¹ • lorentzPoint y) η.1 ≤ δ}
    have hS : MeasurableSet S := (isClosed_le (continuous_formInner
      continuous_const IdealSphere.continuous_val) continuous_const).measurableSet
    have hlow : ∀ η : IdealSphere, Real.log C + Real.log δ -
        S.indicator (fun _ => 2 * Real.log C + Real.log 2) η ≤
          Real.log (formInner (lorentzPoint y) η.1) := by
      intro η
      have hp := η.formInner_pos y
      by_cases hη : η ∈ S
      · rw [indicator_of_mem hη]
        have h1 : 0 ≤ Real.log (2 * formInner (lorentzPoint y) η.1 * C) :=
          Real.log_nonneg (one_le_formInner_mul y η)
        rw [Real.log_mul (by positivity) hCp.ne', Real.log_mul two_ne_zero hp.ne'] at h1
        linarith [Real.log_nonpos hδ.le hδ1]
      · rw [indicator_of_notMem hη, sub_zero, ← Real.log_mul hCp.ne' hδ.ne']
        refine Real.log_le_log (by positivity) ?_
        have hlt : δ < formInner (C⁻¹ • lorentzPoint y) η.1 := not_le.1 hη
        rw [formInner_comm, formInner_smul_right, formInner_comm, ← div_eq_inv_mul,
          lt_div_iff₀ hCp] at hlt
        linarith
    have hi : Integrable (fun η : IdealSphere => Real.log C + Real.log δ -
        S.indicator (fun _ => 2 * Real.log C + Real.log 2) η) σ :=
      (integrable_const _).sub ((integrable_const _).indicator hS)
    have hle : ∫ η, Real.log C + Real.log δ -
        S.indicator (fun _ => 2 * Real.log C + Real.log 2) η ∂σ ≤ h y :=
      integral_mono hi (integrable_log_formInner y) hlow
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator hS),
      integral_const, integral_indicator_const _ hS, probReal_univ, one_smul, smul_eq_mul] at hle
    have hq := hsmall _ hb hbt
    have hpos : 0 ≤ 2 * Real.log C + Real.log 2 := by
      linarith [Real.log_nonneg hC1, Real.log_pos one_lt_two]
    rw [hone]
    have hm : σ.real S * (2 * Real.log C + Real.log 2) ≤ 1 / 4 * (2 * Real.log C + Real.log 2) :=
      mul_le_mul_of_nonneg_right hq.le hpos
    simp only [R] at hy
    linarith [Real.log_pos one_lt_two]
  exact hcont.exists_forall_le' default hev

omit [NullSingletonClass σ] in
/-- At a least value of the averaged Busemann function its first variation vanishes. -/
theorem integral_formInner_div_eq_of_forall_le {y : UpperHalfSpace3}
    (hy : ∀ z, ∫ η, Real.log (formInner (lorentzPoint y) η.1) ∂σ ≤
      ∫ η, Real.log (formInner (lorentzPoint z) η.1) ∂σ) (v : Fin 4 → ℝ) :
    ∫ η, formInner v η.1 / formInner (lorentzPoint y) η.1 ∂σ = formInner v (lorentzPoint y) := by
  set Y := lorentzPoint y
  set a : IdealSphere → ℝ := fun η => formInner v η.1 / formInner Y η.1
  have hac : Continuous a := continuous_ratio v y
  set A := ∫ η, a η ∂σ
  set b := formInner Y v
  set c := formInner v v
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hac.continuousOn
  set φ : ℝ → ℝ := fun t => A - (b + t * c / 2) / (1 + 2 * t * b + t ^ 2 * c)
  have hq0 : ContinuousAt (fun t : ℝ => 1 + 2 * t * b + t ^ 2 * c) 0 := by fun_prop
  have hφ : ContinuousAt φ 0 :=
    continuousAt_const.sub ((by fun_prop : ContinuousAt (fun t => b + t * c / 2) (0 : ℝ)).div
      hq0 (by simp))
  have hYv : Continuous fun t : ℝ => Y + t • v := by fun_prop
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), Y + t • v ∈ timelike :=
    hYv.continuousAt.eventually_mem (isOpen_timelike.mem_nhds (by
      simpa using lorentzPoint_timelike y))
  have hsmallt : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * (|M| + 1) < 1 :=
    (by fun_prop : Continuous fun t : ℝ => |t| * (|M| + 1)).continuousAt.eventually_lt_const
      (by simp)
  have hsign : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * φ t := by
    filter_upwards [hmem, hsmallt] with t ht ht1
    set q := formInner (Y + t • v) (Y + t • v)
    have hqe : q = 1 + 2 * t * b + t ^ 2 * c := by
      simp only [q, formInner_add_smul_self, Y, formInner_lorentzPoint_self, b, c]
    have hq : 0 < q := formInner_self_pos ht
    set z := rayPoint (Y + t • v)
    have hta : ∀ η, 0 < 1 + t * a η := fun η => by
      have := hM η (mem_univ _)
      rw [Real.norm_eq_abs] at this
      have h2 : |t * a η| ≤ |t| * (|M| + 1) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (this.trans ((le_abs_self M).trans (by linarith)))
          (abs_nonneg t)
      linarith [neg_abs_le (t * a η)]
    have hz : ∀ η : IdealSphere, Real.log (formInner (lorentzPoint z) η.1) =
        Real.log (formInner Y η.1) + Real.log (1 + t * a η) - Real.log q / 2 := by
      intro η
      have hp := η.formInner_pos y
      have e : formInner (Y + t • v) η.1 = formInner Y η.1 * (1 + t * a η) := by
        rw [formInner_comm, formInner_add_right, formInner_smul_right, formInner_comm η.1,
          formInner_comm η.1]
        simp only [a]
        rw [mul_add, mul_one, mul_left_comm, mul_div_cancel₀ _ hp.ne']
      rw [eq_smul_lorentzPoint ht, formInner_smul_left] at e
      have := congrArg Real.log e
      rw [Real.log_mul (Real.sqrt_ne_zero'.2 hq) (η.formInner_pos z).ne',
        Real.log_mul hp.ne' (hta η).ne', Real.log_sqrt hq.le] at this
      linarith
    have hl : Continuous fun η => Real.log (1 + t * a η) :=
      (continuous_const.add (continuous_const.mul hac)).log fun η => (hta η).ne'
    have hY : Integrable (fun η : IdealSphere => Real.log (formInner Y η.1)) σ :=
      integrable_log_formInner y
    have hzy : ∫ η, Real.log (formInner (lorentzPoint z) η.1) ∂σ =
        ∫ η, Real.log (formInner Y η.1) ∂σ + ∫ η, Real.log (1 + t * a η) ∂σ - Real.log q / 2 := by
      simp only [hz]
      rw [integral_sub (hY.fun_add (IdealSphere.integrable_of_continuous hl)) (integrable_const _),
        integral_add hY (IdealSphere.integrable_of_continuous hl), integral_const, probReal_univ,
        one_smul]
    have hle : ∫ η, Real.log (1 + t * a η) ∂σ ≤ t * A := by
      rw [← integral_const_mul]
      exact integral_mono (IdealSphere.integrable_of_continuous hl)
        ((IdealSphere.integrable_of_continuous hac).const_mul t)
        fun η => (Real.log_le_sub_one_of_pos (hta η)).trans (by simp)
    have hlq : 1 - q⁻¹ ≤ Real.log q := Real.one_sub_inv_le_log_of_pos hq
    have hy' := hy z
    have hid : t * φ t = t * A - (1 - q⁻¹) / 2 := by
      simp only [φ, ← hqe]
      field_simp [hq.ne']
      rw [hqe]
      ring
    rw [hid]
    linarith
  have h0 : φ 0 = 0 := by
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto (hφ.tendsto.mono_left nhdsWithin_le_nhds : Tendsto φ (𝓝[<] 0) _) ?_
      filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with t ht (htn : t < 0)
      nlinarith
    · refine ge_of_tendsto (hφ.tendsto.mono_left nhdsWithin_le_nhds : Tendsto φ (𝓝[>] 0) _) ?_
      filter_upwards [nhdsWithin_le_nhds hsign, self_mem_nhdsWithin] with t ht (htp : 0 < t)
      nlinarith
  simp [φ] at h0
  rw [formInner_comm]
  linarith

/-- A probability measure without atoms has a barycentre. -/
theorem exists_isBarycentre (σ : Measure IdealSphere) [IsProbabilityMeasure σ]
    [NullSingletonClass σ] : ∃ y, IsBarycentre σ y := by
  obtain ⟨y, hy⟩ := exists_forall_integral_log_le (σ := σ)
  refine ⟨y, ?_⟩
  have key := integral_formInner_div_eq_of_forall_le hy
  set Y := lorentzPoint y
  have hint : Integrable (fun η : IdealSphere => (formInner Y η.1)⁻¹ • η.1) σ :=
    IdealSphere.integrable_of_continuous (continuous_scaled y)
  set X := ∫ η, (formInner Y η.1)⁻¹ • η.1 ∂σ with hX
  have hv : ∀ v, formInner v X = formInner v Y := fun v => by
    rw [← key v, hX]
    rw [← formCLM_apply]
    rw [← ContinuousLinearMap.integral_comp_comm _ hint]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    show formInner v _ = _
    rw [formInner_smul_right]
    exact (div_eq_inv_mul _ _).symm
  show X = Y
  funext k
  have := hv ![0, 1, 0, 0]
  have := hv ![1, 0, 0, 0]
  have := hv ![0, 0, 1, 0]
  have := hv ![0, 0, 0, 1]
  fin_cases k <;> simp [formInner] at * <;> linarith

/-- A probability measure without atoms has exactly one barycentre. -/
theorem existsUnique_isBarycentre (σ : Measure IdealSphere) [IsProbabilityMeasure σ]
    [NullSingletonClass σ] : ∃! y, IsBarycentre σ y :=
  let ⟨y, hy⟩ := exists_isBarycentre σ
  ⟨y, hy, fun _ h => h.eq hy⟩

/-- Barycentres are continuous in the measure, at measures without atoms. -/
theorem tendsto_isBarycentre {ι : Type*} {l : Filter ι} {σ : ι → ProbabilityMeasure IdealSphere}
    {σ₀ : ProbabilityMeasure IdealSphere} [NullSingletonClass (σ₀ : Measure IdealSphere)]
    (hσ : Tendsto σ l (𝓝 σ₀)) {y : ι → UpperHalfSpace3}
    (hy : ∀ i, IsBarycentre (σ i : Measure IdealSphere) (y i)) {y₀ : UpperHalfSpace3}
    (h₀ : IsBarycentre (σ₀ : Measure IdealSphere) y₀) : Tendsto y l (𝓝 y₀) := by
  rw [tendsto_iff_ultrafilter]
  intro u hu
  replace hσ := hσ.mono_left hu
  set C : ι → ℝ := fun i => Real.cosh (dist default (y i))
  set B : ι → Fin 4 → ℝ := fun i => (C i)⁻¹ • lorentzPoint (y i)
  obtain ⟨b, ⟨hbc, hbt⟩, hb⟩ := isCompact_coneForm.ultrafilter_le_nhds (u.map B)
    (by
      rw [le_principal_iff, Ultrafilter.coe_map, mem_map]
      exact univ_mem' fun i => traceTwo_lorentzPoint (y i))
  replace hb : Tendsto B u (𝓝 b) := hb
  have hCp : ∀ i, 0 < (C i)⁻¹ := fun i => inv_pos.2 (Real.cosh_pos _)
  by_cases hbb : 0 < formInner b b
  · obtain ⟨b0, b1, b2, -⟩ := hbc
    have hlt : b 2 ^ 2 + b 3 ^ 2 < b 0 * b 1 := by simp only [formInner] at hbb; linarith
    have hbtl : b ∈ timelike :=
      ⟨b1.lt_of_ne fun he => by rw [← he] at hlt; nlinarith, hlt⟩
    have hyu : Tendsto y u (𝓝 (rayPoint b)) :=
      ((continuousOn_rayPoint.continuousAt (isOpen_timelike.mem_nhds hbtl)).tendsto.comp hb).congr
        fun i => rayPoint_smul_lorentzPoint (hCp i) (y i)
    suffices h : IsBarycentre (σ₀ : Measure IdealSphere) (rayPoint b) by rwa [h.eq h₀] at hyu
    funext k
    have hcont : Continuous (fun z : UpperHalfSpace3 × IdealSphere =>
        (formInner (lorentzPoint z.1) z.2.1)⁻¹ * z.2.1 k) :=
      ((continuous_formInner (continuous_lorentzPoint.comp continuous_fst)
        (IdealSphere.continuous_val.comp continuous_snd)).inv₀
        fun z => (z.2.formInner_pos z.1).ne').mul
        ((continuous_apply k).comp (IdealSphere.continuous_val.comp continuous_snd))
    let L : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj k
    let G : C(UpperHalfSpace3, C(IdealSphere, ℝ)) := ContinuousMap.curry ⟨_, hcont⟩
    have hlim : Tendsto (fun i => ∫ η, (formInner (lorentzPoint (y i)) η.1)⁻¹ * η.1 k
        ∂(σ i : Measure IdealSphere)) _ _ :=
      tendsto_integral_of_tendsto hσ ((G.continuous.tendsto _).comp hyu)
    have heq : ∀ i, ∫ η, (formInner (lorentzPoint (y i)) η.1)⁻¹ * η.1 k
        ∂(σ i : Measure IdealSphere) = lorentzPoint (y i) k := fun i => by
      show _ = L (lorentzPoint (y i))
      conv_rhs => rw [← hy i, ← L.integral_comp_comm (hy i).integrable]
      rfl
    simp only [heq] at hlim
    have h2 := tendsto_nhds_unique hlim
      ((((continuous_apply k).comp continuous_lorentzPoint).tendsto _).comp hyu)
    show L (∫ η, _ ∂(σ₀ : Measure IdealSphere)) = _
    rw [← L.integral_comp_comm (IdealSphere.integrable_of_continuous (continuous_scaled _))]
    exact h2
  · exfalso
    have hge : 0 ≤ formInner b b := formInner_nonneg hbc hbc
    have hq : Tendsto (fun i => formInner (B i) (B i)) u (𝓝 0) := by
      have := ((continuous_formInner continuous_id continuous_id).tendsto b).comp hb
      simpa [Function.comp_def, le_antisymm (not_lt.1 hbb) hge] using this
    have hqC : ∀ i, formInner (B i) (B i) = (C i)⁻¹ ^ 2 := fun i => by
      simp only [B, formInner_smul_smul, formInner_lorentzPoint_self, mul_one, sq]
    have hone : ∀ i, ∫ η, formInner (B i) (B i) / formInner (B i) η.1
        ∂(σ i : Measure IdealSphere) = 1 := fun i => by
      have h1 := (hy i).integral_formInner (lorentzPoint default)
      simp only [IdealSphere.formInner_default, formInner_lorentzPoint] at h1
      have e : ∀ η : IdealSphere, formInner (B i) (B i) / formInner (B i) η.1 =
          (C i)⁻¹ * (1 / formInner (lorentzPoint (y i)) η.1) := fun η => by
        rw [hqC, show formInner (B i) η.1 = (C i)⁻¹ * formInner (lorentzPoint (y i)) η.1 by
          rw [formInner_comm, formInner_smul_right, formInner_comm]]
        field_simp [(hCp i).ne', (η.formInner_pos (y i)).ne']
      simp only [e, integral_const_mul, h1]
      exact inv_mul_cancel₀ (Real.cosh_pos _).ne'
    obtain ⟨δ, hδ, hsm⟩ := exists_small_formInner (σ := (σ₀ : Measure IdealSphere)) hbc hbt
      (by norm_num : (0 : ℝ) < 1 / 4)
    set χ : IdealSphere → ℝ := fun η => max 0 (1 - formInner b η.1 / δ)
    have hχ : Continuous χ := continuous_const.max (continuous_const.sub
      ((continuous_formInner continuous_const IdealSphere.continuous_val).div_const δ))
    have hev : ∀ᶠ i in (u : Filter ι), ∀ η ∈ (univ : Set IdealSphere),
        formInner b η.1 < formInner (B i) η.1 + δ / 4 := by
      refine hb.eventually (p := fun x : Fin 4 → ℝ => ∀ η ∈ (univ : Set IdealSphere),
          formInner b η.1 < formInner x η.1 + δ / 4)
        (isCompact_univ.eventually_forall_of_forall_eventually fun η _ => ?_)
      exact (continuous_formInner continuous_const
        (IdealSphere.continuous_val.comp continuous_snd)).continuousAt.eventually_lt
        ((continuous_formInner continuous_fst
          (IdealSphere.continuous_val.comp continuous_snd)).add continuous_const).continuousAt
        (by simp; linarith)
    have hbound : ∀ᶠ i in (u : Filter ι), (1 : ℝ) ≤ 4 * (∫ η, χ η ∂(σ i : Measure IdealSphere)) +
        4 / δ * formInner (B i) (B i) := by
      filter_upwards [hev] with i hi
      rw [← hone i, ← integral_const_mul]
      calc _ ≤ ∫ η, 4 * χ η + 4 / δ * formInner (B i) (B i) ∂(σ i : Measure IdealSphere) := by
            refine integral_mono (IdealSphere.integrable_of_continuous (continuous_const.div
              (continuous_formInner continuous_const IdealSphere.continuous_val)
              fun η => ?_))
              (((IdealSphere.integrable_of_continuous hχ).const_mul 4).fun_add (integrable_const _))
              fun η => ?_
            · rw [formInner_smul_left]
              exact mul_ne_zero (hCp i).ne' (η.formInner_pos (y i)).ne'
            · have hq0 : 0 ≤ formInner (B i) (B i) := by rw [hqC]; positivity
              have hpos : 0 < formInner (B i) η.1 := by
                rw [formInner_comm, formInner_smul_right, formInner_comm]
                exact mul_pos (hCp i) (η.formInner_pos (y i))
              have hχ0 : 0 ≤ χ η := le_max_left _ _
              rcases le_or_gt (formInner b η.1) (δ / 2) with hle | hgt
              · have h2 : 1 / 2 ≤ χ η := le_trans (by
                  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hδ]; linarith)
                  (le_max_right _ _)
                have h3 : formInner (B i) (B i) / formInner (B i) η.1 ≤ 2 := by
                  rw [div_le_iff₀ hpos, hqC, formInner_comm, formInner_smul_right, formInner_comm]
                  have := one_le_formInner_mul (y i) η
                  have hC' : (C i)⁻¹ * C i = 1 := inv_mul_cancel₀ (Real.cosh_pos _).ne'
                  nlinarith [mul_le_mul_of_nonneg_left this (mul_pos (hCp i) (hCp i)).le]
                have : 0 ≤ 4 / δ * formInner (B i) (B i) := by positivity
                linarith
              · have hd : δ / 4 ≤ formInner (B i) η.1 := by linarith [hi η (mem_univ _)]
                have h3 : formInner (B i) (B i) / formInner (B i) η.1 ≤
                    4 / δ * formInner (B i) (B i) := by
                  refine (div_le_div_of_nonneg_left hq0 (by positivity) hd).trans_eq ?_
                  field_simp
                linarith
        _ = _ := by
          rw [integral_add ((IdealSphere.integrable_of_continuous hχ).const_mul 4)
            (integrable_const _),
            integral_const, probReal_univ, one_smul]
    have hlim : Tendsto (fun i => 4 * (∫ η, χ η ∂(σ i : Measure IdealSphere)) +
        4 / δ * formInner (B i) (B i)) u
        (𝓝 (4 * (∫ η, χ η ∂(σ₀ : Measure IdealSphere)) + 4 / δ * 0)) :=
      (((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hσ
        (BoundedContinuousFunction.mkOfCompact ⟨χ, hχ⟩))).const_mul 4).add (hq.const_mul _)
    have h1 := ge_of_tendsto hlim hbound
    rw [mul_zero, add_zero] at h1
    set S := {η : IdealSphere | formInner b η.1 ≤ δ}
    have hS : MeasurableSet S := (isClosed_le (continuous_formInner
      continuous_const IdealSphere.continuous_val) continuous_const).measurableSet
    have h2 : ∫ η, χ η ∂(σ₀ : Measure IdealSphere) ≤ (σ₀ : Measure IdealSphere).real S := by
      rw [← integral_indicator_one hS]
      refine integral_mono (IdealSphere.integrable_of_continuous hχ)
        ((integrable_const (1 : ℝ)).indicator hS) fun η => ?_
      have h0 : 0 ≤ formInner b η.1 / δ :=
        div_nonneg (formInner_nonneg hbc η.isConeForm) hδ.le
      by_cases hη : η ∈ S
      · rw [indicator_of_mem hη]
        exact max_le zero_le_one (by rw [Pi.one_apply]; linarith)
      · rw [indicator_of_notMem hη]
        refine max_le le_rfl ?_
        rw [sub_nonpos, one_le_div₀ hδ]
        exact (not_le.1 hη).le
    linarith

end Canon.UpperHalfSpace3

end

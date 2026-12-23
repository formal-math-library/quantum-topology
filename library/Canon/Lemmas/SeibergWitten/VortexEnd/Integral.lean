/-
Integrals over a period of a cylinder times the plane.
-/
import Canon.Lemmas.Analysis.ParametricSetIntegral
import Canon.Lemmas.SeibergWitten.VortexEnd.Derivative

/-!
# Integrals over an end

Functions on the quotient of `ℂ × ℂ` by a rotation along the cylinder are integrated over a period.
If their support is compact, then the integrals of their derivatives vanish.

## Main definitions

* `SeibergWitten.VortexEnd.HasEndSupport`: the support is compact in the quotient.
* `SeibergWitten.VortexEnd.period`: one period.

## Main results

* `SeibergWitten.VortexEnd.endIntegral_eq`: the integral over the quotient is one over a period.
* `SeibergWitten.VortexEnd.HasEndSupport.contDiff_integral`: integrals over the plane are smooth.
* `SeibergWitten.VortexEnd.HasEndSupport.integral_wirtingerBar`: integrals of derivatives vanish.
-/

open Complex Filter MeasureTheory Set Metric Topology SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

variable {V : Type*} [NormedAddCommGroup V] {τ φ S : ℝ}

/-- The function vanishes off a set of the form `S' ≤ re b ≤ R`, `‖z‖ ≤ R` with `S < S'`. -/
def HasEndSupport (S : ℝ) (f : ℂ × ℂ → V) : Prop :=
  ∃ S' R : ℝ, S < S' ∧ ∀ p : ℂ × ℂ, p.1.re ≤ S' ∨ R ≤ p.1.re ∨ R ≤ ‖p.2‖ → f p = 0

/-- One period of the cylinder, times the plane. -/
def period (τ : ℝ) : Set (ℂ × ℂ) := {b | b.im ∈ Ioc 0 τ} ×ˢ univ

theorem measurableSet_period (τ : ℝ) : MeasurableSet (period τ) :=
  (measurableSet_Ioc.preimage measurable_im).prod .univ

/-- Functions with support in the end are integrable. -/
theorem HasEndSupport.integrableOn {f : ℂ × ℂ → V} (h : HasEndSupport S f) (hf : Continuous f) :
    IntegrableOn f (period τ) := by
  obtain ⟨S', R, -, h0⟩ := h
  have hK : IsCompact ((Icc S' R ×ℂ Icc 0 τ) ×ˢ closedBall (0 : ℂ) R) :=
    (isCompact_Icc.reProdIm isCompact_Icc).prod (isCompact_closedBall 0 R)
  refine (hf.continuousOn.integrableOn_compact hK).of_forall_sdiff_eq_zero
    (measurableSet_period τ) fun p hp => h0 p ?_
  by_contra! H
  exact hp.2 ⟨⟨⟨H.1.le, H.2.1.le⟩, Ioc_subset_Icc_self hp.1.1⟩, mem_closedBall_zero_iff.2 H.2.2.le⟩

/-- An integral over a period, by the base. -/
theorem HasEndSupport.setIntegral_period [NormedSpace ℝ V] {f : ℂ × ℂ → V} (h : HasEndSupport S f)
    (hf : Continuous f) : ∫ p in period τ, f p = ∫ s : ℝ, ∫ t in Ioc 0 τ, ∫ z, f (⟨s, t⟩, z) ∧
      ∫ p in period τ, f p = ∫ t in Ioc 0 τ, ∫ s : ℝ, ∫ z, f (⟨s, t⟩, z) := by
  have h1 := h.integrableOn (τ := τ) hf
  rw [period, Measure.volume_eq_prod] at h1 ⊢
  have h2 : IntegrableOn (fun b => ∫ z, f (b, z)) {b | b.im ∈ Ioc 0 τ} := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h1
    exact h1.integral_prod_left
  have h3 : measurableEquivRealProd.symm ⁻¹' {b | b.im ∈ Ioc 0 τ} = univ ×ˢ Ioc 0 τ := by
    ext p
    simp [measurableEquivRealProd_symm_apply]
  have h4 := volume_preserving_equiv_real_prod.symm
  have h5 := (h4.integrableOn_comp_preimage measurableEquivRealProd.symm.measurableEmbedding).2 h2
  rw [h3, Measure.volume_eq_prod] at h5
  rw [setIntegral_prod _ h1]
  simp only [setIntegral_univ]
  rw [← h4.setIntegral_preimage_emb measurableEquivRealProd.symm.measurableEmbedding, h3]
  refine ⟨(setIntegral_prod _ h5).trans setIntegral_univ, ?_⟩
  rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] at h5
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact integral_prod_symm _ h5

/-- The integral over the quotient is one over a period. -/
theorem endIntegral_eq {f : ℂ × ℂ → ℝ} (hτ : 0 ≤ τ) (h : HasEndSupport S f) (hf : Continuous f) :
    endIntegral τ (fun b z => f (b, z)) = ∫ p in period τ, f p := by
  rw [(h.setIntegral_period hf).1]
  simp only [endIntegral, intervalIntegral.integral_of_le hτ]

/-- What a local operator makes of a function with support in the end. -/
theorem HasEndSupport.of_eventuallyEq {V' : Type*} [NormedAddCommGroup V'] {f : ℂ × ℂ → V}
    (h : HasEndSupport S f) {f' : ℂ × ℂ → V'}
    (h' : ∀ p, f =ᶠ[𝓝 p] 0 → f' p = 0) : HasEndSupport S f' := by
  obtain ⟨S₁, R, hS, h0⟩ := h
  obtain ⟨S₂, hS₂, hS₁⟩ := exists_between hS
  refine ⟨S₂, R + 1, hS₂, fun p hp => h' p ?_⟩
  obtain hp | hp | hp := hp
  · filter_upwards [(continuous_re.comp continuous_fst).continuousAt.eventually_lt_const
      (hp.trans_lt hS₁)] with q hq using h0 q (.inl (le_of_lt hq))
  · filter_upwards [(continuous_re.comp continuous_fst).continuousAt.eventually_const_lt
      ((lt_add_one R).trans_le hp)] with q hq using h0 q (.inr (.inl (le_of_lt hq)))
  · filter_upwards [(continuous_norm.comp continuous_snd).continuousAt.eventually_const_lt
      ((lt_add_one R).trans_le hp)] with q hq using h0 q (.inr (.inr (le_of_lt hq)))

/-- Functions with support in the end are smooth if they are smooth there. -/
theorem HasEndSupport.contDiff [NormedSpace ℝ V] {f : ℂ × ℂ → V} (h : HasEndSupport S f)
    (hf : ContDiffOn ℝ ∞ f {p | S < p.1.re}) : ContDiff ℝ ∞ f := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : S < p.1.re
  · exact hf.contDiffAt ((isOpen_end S).mem_nhds hp)
  · obtain ⟨S₁, R, hS, h0⟩ := h
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_re.comp continuous_fst).continuousAt.eventually_lt_const
      ((not_lt.1 hp).trans_lt hS)] with q hq using h0 q (.inl (le_of_lt hq))

/-- What a function makes of two functions with support in the end. -/
theorem HasEndSupport.map₂ {V' W : Type*} [NormedAddCommGroup V'] [NormedAddCommGroup W]
    {f : ℂ × ℂ → V} {f' : ℂ × ℂ → V'} (h : HasEndSupport S f)
    (h' : HasEndSupport S f') {F : V → V' → W} (hF : F 0 0 = 0) :
    HasEndSupport S fun p => F (f p) (f' p) := by
  obtain ⟨S₁, R₁, hS₁, h1⟩ := h
  obtain ⟨S₂, R₂, hS₂, h2⟩ := h'
  refine ⟨min S₁ S₂, max R₁ R₂, lt_min hS₁ hS₂, fun p hp => ?_⟩
  simp only [le_min_iff, max_le_iff] at hp
  beta_reduce
  rw [h1 p (hp.imp And.left (Or.imp And.left And.left)),
    h2 p (hp.imp And.right (Or.imp And.right And.right)), hF]

/-- The derivatives of a function with support in the end. -/
theorem HasEndSupport.fderiv_apply [NormedSpace ℝ V] {f : ℂ × ℂ → V} (h : HasEndSupport S f)
    (v : ℂ × ℂ) : HasEndSupport S fun p => fderiv ℝ f p v :=
  h.of_eventuallyEq fun p hp => by
    rw [hp.fderiv_eq]
    simp

/-- The integral over the plane after a rotation. -/
theorem integral_comp_rotation [NormedSpace ℝ V] (φ : ℝ) (f : ℂ → V) :
    ∫ z, f (exp (-(φ * I)) * z) = ∫ z, f z := by
  simpa only [rotation_apply, Circle.coe_exp, ofReal_neg, neg_mul] using
    (rotation (Circle.exp (-φ))).measurePreserving.integral_comp
      (rotation (Circle.exp (-φ))).toHomeomorph.measurableEmbedding f

/-- The support lies over a bounded part of the cylinder. -/
theorem HasEndSupport.exists_eq_zero {f : ℂ × ℂ → V} (h : HasEndSupport S f) :
    ∃ R : ℝ, ∀ b : ℂ, R ≤ |b.re| → ∀ z, f (b, z) = 0 := by
  obtain ⟨S', R, -, h0⟩ := h
  refine ⟨max (-S') R, fun b hb z => h0 (b, z) ?_⟩
  obtain hb | hb := le_abs.1 hb
  · exact .inr (.inl ((le_max_right _ _).trans hb))
  · exact .inl (neg_le_neg_iff.1 ((le_max_left _ _).trans hb))

/-- On each plane the support is compact. -/
theorem HasEndSupport.hasCompactSupport {f : ℂ × ℂ → V} (h : HasEndSupport S f) (b : ℂ) :
    HasCompactSupport fun z => f (b, z) := by
  obtain ⟨S', R, -, h0⟩ := h
  exact .intro (isCompact_closedBall (0 : ℂ) R) fun z hz =>
    h0 _ (.inr (.inr (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le))

/-- Functions with support in the end are integrable over each plane. -/
theorem HasEndSupport.integrable {f : ℂ × ℂ → V} (h : HasEndSupport S f) (hf : Continuous f)
    (b : ℂ) : Integrable fun z => f (b, z) :=
  (hf.comp (Continuous.prodMk_right b)).integrable_of_hasCompactSupport (h.hasCompactSupport b)

/-- Integrals over the plane are smooth, and are differentiated under the integral sign. -/
theorem HasEndSupport.contDiff_integral {f : ℂ × ℂ → ℂ} (h : HasEndSupport S f)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (fun b => ∫ z, f (b, z)) ∧ ∀ b v,
      fderiv ℝ (fun b => ∫ z, f (b, z)) b v = ∫ z, fderiv ℝ f (b, z) (v, 0) := by
  obtain ⟨S', R, -, h0⟩ := h
  have h1 {f : ℂ × ℂ → ℂ} (h0 : ∀ p : ℂ × ℂ, R ≤ ‖p.2‖ → f p = 0) (b : ℂ) :
      ∫ z, f (b, z) = ∫ z in closedBall 0 R, (1 : ℝ) • f (b, z) := by
    simp only [one_smul]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
      h0 (b, z) (not_le.1 fun h => hz (mem_closedBall_zero_iff.2 h)).le).symm
  have h2 (p : ℂ × ℂ) (hp : R ≤ ‖p.2‖) : f p = 0 := h0 p (.inr (.inr hp))
  have h3 := ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) (U := univ) (S := univ)
    (w := fun _ => 1) isOpen_univ uniqueDiffOn_univ (isCompact_closedBall (0 : ℂ) R) (subset_univ _)
    continuousOn_const hf.contDiffOn
  simp only [h1 h2]
  refine ⟨contDiffOn_univ.1 h3, fun b v => ?_⟩
  have h4 := ParametricSetIntegral.fderiv_setIntegral_apply (μ := volume) (U := univ) (S := univ)
    (w := fun _ => 1) isOpen_univ uniqueDiffOn_univ (isCompact_closedBall (0 : ℂ) R) (subset_univ _)
    continuousOn_const (hf.of_le (by simp)).contDiffOn (mem_univ b) v
  simp only [univ_prod_univ, fderivWithin_univ] at h4
  rw [h4, h1 (f := fun p => fderiv ℝ f p (v, 0)) fun p hp => ?_]
  rw [← fderiv_base (x := fun b z => f (b, z)) (hf.differentiable (by simp) p),
    show (fun c => f (c, p.2)) = fun _ => 0 from funext fun c => h2 (c, p.2) hp]
  simp

/-- The Wirtinger derivatives of an integral over the plane. -/
theorem HasEndSupport.wirtinger_integral {f : ℂ × ℂ → ℂ} (h : HasEndSupport S f)
    (hf : ContDiff ℝ ∞ f) (b : ℂ) :
    2 * wirtinger (fun b => ∫ z, f (b, z)) b = ∫ z, 2 * wirtinger (fun c => f (c, z)) b ∧
      2 * wirtingerBar (fun b => ∫ z, f (b, z)) b =
        ∫ z, 2 * wirtingerBar (fun c => f (c, z)) b := by
  have h1 (v : ℂ) := (h.fderiv_apply (v, 0)).integrable
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const) b
  have h2 (z v : ℂ) : fderiv ℝ (fun c => f (c, z)) b v = fderiv ℝ f (b, z) (v, 0) :=
    fderiv_base (x := fun b z => f (b, z)) (hf.differentiable (by simp) (b, z)) v
  simp only [wirtinger, wirtingerBar, (h.contDiff_integral hf).2, h2,
    mul_div_cancel₀ _ (two_ne_zero' ℂ)]
  rw [integral_sub (h1 1) ((h1 I).const_mul I), integral_add (h1 1) ((h1 I).const_mul I),
    integral_const_mul]
  exact ⟨rfl, rfl⟩

/-- The integral of a derivative along the base vanishes, for functions on the quotient. -/
theorem HasEndSupport.integral_fderiv_base {f : ℂ × ℂ → ℂ} (h : HasEndSupport S f)
    (hf : ContDiff ℝ ∞ f) (hτ : 0 ≤ τ)
    (hper : ∀ b z, f (b + τ * I, exp (-(φ * I)) * z) = f (b, z)) (v : ℂ) :
    ∫ p in period τ, fderiv ℝ f p (v, 0) = 0 := by
  have hc (v : ℂ × ℂ) : Continuous fun p => fderiv ℝ f p v :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hi (v : ℂ × ℂ) : IntegrableOn (fun p => fderiv ℝ f p v) (period τ) :=
    (h.fderiv_apply v).integrableOn (hc v)
  -- the derivative of the integral over the plane
  obtain ⟨hF, hF'⟩ := h.contDiff_integral hf
  have hd (b v : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => ∫ z, f (b + t * v, z))
      (∫ z, fderiv ℝ f (b + t * v, z) (v, 0)) t := by
    have h2 : HasDerivAt (fun t : ℝ => b + t * v) v t := by
      simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add b
    rw [← hF']
    exact (hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h2
  have hdc (b v : ℂ) : Continuous fun t : ℝ => ∫ z, fderiv ℝ f (b + t * v, z) (v, 0) := by
    simp only [← hF']
    exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).comp (by fun_prop)
  have h1 : ∫ p in period τ, fderiv ℝ f p (1, 0) = 0 := by
    rw [((h.fderiv_apply (1, 0)).setIntegral_period (hc _)).2]
    have h2 (t : ℝ) : ∫ s : ℝ, ∫ z, fderiv ℝ f (⟨s, t⟩, z) (1, 0) = 0 := by
      have h3 (s : ℝ) : (⟨s, t⟩ : ℂ) = t * I + s * 1 := by apply Complex.ext <;> simp
      have hK {f : ℂ × ℂ → ℂ} (h : HasEndSupport S f) :
          HasCompactSupport fun s : ℝ => ∫ z, f (⟨s, t⟩, z) := by
        obtain ⟨S', R, -, h0⟩ := h
        refine .intro (isCompact_Icc (a := S') (b := R)) fun s hs => ?_
        have h4 : s ≤ S' ∨ R ≤ s := by
          by_contra! h4
          exact hs ⟨h4.1.le, h4.2.le⟩
        simp [fun z => h0 (⟨s, t⟩, z) (h4.elim .inl fun h => .inr (.inl h))]
      have h4 := hK h
      have h5 := hK (h.fderiv_apply (1, 0))
      simp only [h3] at h4 h5 ⊢
      exact integral_eq_zero_of_hasDerivAt_of_integrable (hd (t * I) 1)
        ((hdc _ 1).integrable_of_hasCompactSupport h5)
        ((continuous_iff_continuousAt.2 fun s =>
          (hd (t * I) 1 s).continuousAt).integrable_of_hasCompactSupport h4)
    simp [h2]
  have h2 : ∫ p in period τ, fderiv ℝ f p (I, 0) = 0 := by
    rw [((h.fderiv_apply (I, 0)).setIntegral_period (hc _)).1]
    have h2 (s : ℝ) : ∫ t in Ioc 0 τ, ∫ z, fderiv ℝ f (⟨s, t⟩, z) (I, 0) = 0 := by
      have h3 (t : ℝ) : (⟨s, t⟩ : ℂ) = s + t * I := by apply Complex.ext <;> simp
      simp only [h3, ← intervalIntegral.integral_of_le hτ]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd s I t)
        ((hdc s I).intervalIntegrable _ _), ofReal_zero, zero_mul, add_zero, sub_eq_zero]
      simp only [← integral_comp_rotation φ fun z => f (s + τ * I, z), hper]
    simp [h2]
  have h3 (p : ℂ × ℂ) : fderiv ℝ f p (v, 0) =
      v.re • fderiv ℝ f p (1, 0) + v.im • fderiv ℝ f p (I, 0) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp
  simp only [h3]
  refine (integral_add ((hi (1, 0)).smul v.re) ((hi (I, 0)).smul v.im)).trans ?_
  simp only [Pi.smul_apply, integral_smul, h1, h2, smul_zero, add_zero]

/-- The integral of a Wirtinger derivative along the cylinder vanishes. -/
theorem HasEndSupport.integral_wirtingerBar {f : ℂ → ℂ → ℂ}
    (h : HasEndSupport S fun p : ℂ × ℂ => f p.1 p.2) (hf : ContDiff ℝ ∞ fun p : ℂ × ℂ => f p.1 p.2)
    (hτ : 0 ≤ τ) (hper : ∀ b z, f (b + τ * I) (exp (-(φ * I)) * z) = f b z) :
    IntegrableOn (fun p : ℂ × ℂ => 2 * wirtingerBar (fun c => f c p.2) p.1) (period τ) ∧
      ∫ p in period τ, 2 * wirtingerBar (fun c => f c p.2) p.1 = 0 := by
  have h1 (p : ℂ × ℂ) : 2 * wirtingerBar (fun c => f c p.2) p.1 =
      fderiv ℝ (fun p : ℂ × ℂ => f p.1 p.2) p (1, 0) +
        I * fderiv ℝ (fun p : ℂ × ℂ => f p.1 p.2) p (I, 0) := by
    rw [wirtingerBar, fderiv_base (hf.differentiable (by simp) p),
      fderiv_base (hf.differentiable (by simp) p), mul_div_cancel₀ _ two_ne_zero]
  have h2 (v : ℂ) := (h.fderiv_apply (v, 0)).integrableOn (τ := τ)
    ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)
  simp only [h1]
  refine ⟨(h2 1).add ((h2 I).const_mul I), (integral_add (h2 1) ((h2 I).const_mul I)).trans ?_⟩
  rw [integral_const_mul, h.integral_fderiv_base hf hτ hper, h.integral_fderiv_base hf hτ hper,
    mul_zero, add_zero]

end SeibergWitten.VortexEnd

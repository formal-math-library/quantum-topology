/-
Integrals over tubes about a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# Integrals over tubes about a curve

Functions of the centres of normal discs are integrable over a tube about a holomorphic curve. Their
integrals are at most a multiple of the area of the discs and the integral over the curve.

## Main result

* `SeibergWitten.VortexSurface.IsCurveSetting.exists_integral_foot_le`: the bound.
-/

open Manifold MeasureTheory Set
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Discs of different radii, for measures with a radial vector field of divergence near two. -/
private theorem measureReal_le {X : Type*} [MeasurableSpace X] {r δ : X → ℝ} {C b : ℝ}
    {ν : Measure X} [IsFiniteMeasure ν] (h : IsDiscMeasure r δ b ν) (hC : 0 ≤ C)
    (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x) (hδ : ∀ x, r x ^ 2 < b → |δ x - 2| ≤ C * r x)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htb : t ^ 2 ≤ b) :
    ν.real {x | r x < t} ≤
      Real.exp (C * t) * (1 + C * s) * (t / s) ^ 2 * ν.real {x | r x ≤ s} := by
  have hm1 (t : ℝ) : MeasurableSet {x | r x < t} := measurableSet_lt hr measurable_const
  have hm2 (s : ℝ) : MeasurableSet {x | r x ≤ s} := measurableSet_le hr measurable_const
  have hi {S : Set X} (hS : MeasurableSet S) {T : ℝ} (hT : ∀ x ∈ S, r x ≤ T) :
      IntegrableOn (fun x => 2 + C * r x) S ν := by
    refine .of_bound (measure_lt_top ν S) ((hr.const_mul C).const_add 2).aestronglyMeasurable
      (2 + C * T) ((ae_restrict_mem hS).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (add_nonneg zero_le_two (mul_nonneg hC (hr0 x)))]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hT x hx) hC) 2
  have h1 := h.mul_integral_le hr hr0 (a := 1) (c := C) (fun x hx => by
    linarith [(abs_le.1 (hδ x hx)).2]) hs hst htb fun y hy =>
      add_nonneg zero_le_two (mul_nonneg hC (hs.le.trans hy.1))
  rw [one_mul, one_mul] at h1
  have h2 : 2 * ν.real {x | r x < t} ≤ ∫ x in {x | r x < t}, (2 + C * r x) ∂ν := by
    refine le_of_eq_of_le ?_ (setIntegral_mono_on integrableOn_const (hi (hm1 t) fun x hx =>
      le_of_lt hx) (hm1 t) fun x _ => le_add_of_nonneg_right (mul_nonneg hC (hr0 x)))
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have h3 : ∫ x in {x | r x ≤ s}, (2 + C * r x) ∂ν ≤ (2 + C * s) * ν.real {x | r x ≤ s} := by
    refine (setIntegral_mono_on (hi (hm2 s) fun x hx => hx) integrableOn_const (hm2 s)
      fun x hx => add_le_add_right (mul_le_mul_of_nonneg_left hx hC) 2).trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have ht : 0 < t := hs.trans hst
  have h4 := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (h1.trans
    (mul_le_mul_of_nonneg_left h3 (by positivity)))
  have h5 : Real.exp (-(C * s)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have h6 : Real.exp (C * t) * Real.exp (-(C * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h7 : ν.real {x | r x < t} = Real.exp (C * t) * t ^ 2 / 2 *
      (Real.exp (-(C * t)) / t ^ 2 * (2 * ν.real {x | r x < t})) := by
    have h8 : Real.exp (C * t) * t ^ 2 / 2 *
      (Real.exp (-(C * t)) / t ^ 2 * (2 * ν.real {x | r x < t})) =
        (Real.exp (C * t) * Real.exp (-(C * t))) * ν.real {x | r x < t} := by
      field_simp
    rw [h8, h6, one_mul]
  rw [h7]
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h9 : Real.exp (-(C * s)) / s ^ 2 * ((2 + C * s) * ν.real {x | r x ≤ s}) ≤
      1 / s ^ 2 * ((2 + 2 * C * s) * ν.real {x | r x ≤ s}) := by
    gcongr
    nlinarith
  refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq ?_
  field_simp

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

open Classical in
/-- Functions of the centre as densities on smaller tubes. -/
private theorem exists_density (h : IsCurveSetting he u v Ω σ P B d foot R)
    {f : ℝ × Y → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ p, 0 ≤ f p)
    (hfΩ : closure ({p | σ p.1 p.2 = 0} ∩ Function.support f) ⊆ Ω) {t : ℝ} (ht : 0 < t)
    (htd : t < d) : ∃ W : ℝ × Y → ℝ, Continuous W ∧ HasCompactSupport W ∧ (∀ p, 0 ≤ W p) ∧
      (∀ p : ℝ × Y, ‖σ p.1 p.2‖ ≤ t → W p = f (foot p)) ∧
      IsDiscMeasure (fun p : ℝ × Y => ‖σ p.1 p.2‖)
        ((foot ⁻¹' regularSet e σ).piecewise (discDivergence he u v σ R) fun _ => 2) (t ^ 2)
          ((volume.prod (frameVolume e)).withDensity fun p => ENNReal.ofReal (W p)) := by
  have hσ := h.isNormalSection
  have hd := h.isRetraction
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap h.exists_norm_le
  obtain ⟨g, hg, hgc, hg0, hgr, hgf⟩ := exists_tsupport_subset_regularSet hn1 h.dotProduct_self hσ
    hf hfc hf0 hfΩ
  let w : ℝ → ℝ := fun r => Real.smoothTransition (((t + d) / 2 - r) / ((d - t) / 2))
  have hw : Continuous w := Real.smoothTransition.continuous.comp (by fun_prop)
  have htd' : 0 < (d - t) / 2 := by linarith
  have hw0 (r : ℝ) (hr : (t + d) / 2 ≤ r) : w r = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) htd'.le)
  have hw1 (r : ℝ) (hr : r ≤ t) : w r = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div htd').2 (by linarith))
  obtain ⟨h1, h2⟩ := continuous_disc hn hn1 h.contMDiff h.dotProduct_self hσ hd h.exists_norm_le hg
    hgc hgr hw (r := (t + d) / 2) (by linarith) hw0
  have h3 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ ≤ t) : w ‖σ p.1 p.2‖ * g (foot p) = g (foot p) := by
    rw [hw1 _ hp, one_mul]
  have h4 (p : ℝ × Y) : 0 ≤ w ‖σ p.1 p.2‖ * g (foot p) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (hg0 _)
  exact ⟨_, h1, h2, h4, fun p hp => (h3 p hp).trans (hgf _ (hd.eq_zero p (hp.trans_lt htd))),
    isDiscMeasure_withDensity hσ.contMDiff hσ.imQ_mul hn1 h.dotProduct_self hd hn h.contMDiff hC0 hC
      hg hgc hgr (pow_lt_pow_left₀ htd ht.le two_ne_zero) h1.measurable h4 fun p hp =>
        h3 p (le_of_sq_le_sq hp ht.le)⟩

/-- Functions of the centre are integrable over smaller tubes. -/
theorem IsCurveSetting.integrableOn_foot (h : IsCurveSetting he u v Ω σ P B d foot R)
    {f : ℝ × Y → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ p, 0 ≤ f p)
    (hfΩ : closure ({p | σ p.1 p.2 = 0} ∩ Function.support f) ⊆ Ω) {t : ℝ} (ht : t ∈ Ioo 0 d) :
    IntegrableOn (fun p => f (foot p)) {p | ‖σ p.1 p.2‖ < t} (volume.prod (frameVolume e)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨W, h1, h2, -, h3, -⟩ := exists_density h hf hfc hf0 hfΩ ht.1 ht.2
  exact (h1.integrable_of_hasCompactSupport h2).integrableOn.congr_fun (fun p hp =>
    h3 p (le_of_lt hp)) (measurableSet_lt h.isNormalSection.contMDiff.continuous.norm.measurable
      measurable_const)

/-- **Integrals over tubes** are bounded by integrals over the curve. -/
theorem IsCurveSetting.exists_integral_foot_le (h : IsCurveSetting he u v Ω σ P B d foot R) :
    ∃ K, 0 ≤ K ∧ ∀ f : ℝ × Y → ℝ, Continuous f → HasCompactSupport f → (∀ p, 0 ≤ f p) →
      closure ({p | σ p.1 p.2 = 0} ∩ Function.support f) ⊆ Ω → ∀ t ∈ Ioo 0 d,
        ∫ p in {p | ‖σ p.1 p.2‖ < t}, f (foot p) ∂(volume.prod (frameVolume e)) ≤
          K * t ^ 2 * curveIntegral e σ foot fun t y => f (t, y) := by
  classical
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  have := isLocallyFiniteMeasure_frameVolume he
  have hσ := h.isNormalSection
  have hd := h.isRetraction
  have hd0 := hd.pos
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨D, hD0, hD⟩ := exists_abs_discDivergence_le hσ.contMDiff
    (fun l => (hσ.exists_norm_le l).imp fun C hC t y => (hC t y).1)
    hσ.imQ_mul hn hn1 h.contMDiff h.exists_norm_pathDerivs_le h.dotProduct_self hd h.exists_norm_le
  have hδ (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < d) :
      |(foot ⁻¹' regularSet e σ).piecewise (discDivergence he u v σ R) (fun _ => 2) p - 2| ≤
        D * ‖σ p.1 p.2‖ := by
    by_cases hfp : p ∈ foot ⁻¹' regularSet e σ
    · rw [piecewise_eq_of_mem _ _ _ hfp]
      exact hD p hp hfp
    · rw [piecewise_eq_of_notMem _ _ _ hfp, sub_self, abs_zero]
      positivity
  have hm : Measurable fun p : ℝ × Y => ‖σ p.1 p.2‖ := hσ.contMDiff.continuous.norm.measurable
  obtain ⟨C, r₀, hr₀, hC⟩ := exists_tendsto_curveIntegral hn hn1 h.contMDiff
    h.exists_norm_pathDerivs_le h.dotProduct_self hσ hd h.exists_norm_le
  -- the bound for small radii
  have k1 {f : ℝ × Y → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (hf0 : ∀ p, 0 ≤ f p)
      (hfΩ : closure ({p | σ p.1 p.2 = 0} ∩ Function.support f) ⊆ Ω) :
      0 ≤ curveIntegral e σ foot (fun t y => f (t, y)) ∧ ∀ t, 0 < t → t < r₀ →
        ∫ p in {p | ‖σ p.1 p.2‖ < t}, f (foot p) ∂(volume.prod (frameVolume e)) ≤
          (Real.pi + |C| * r₀) * t ^ 2 * curveIntegral e σ foot fun t y => f (t, y) := by
    obtain ⟨h1, -, h2⟩ := hC (fun t y => f (t, y)) hf hfc (fun t y => hf0 _) hfΩ
    refine ⟨h1, fun t ht ht' => ?_⟩
    have h3 := (abs_le.1 (h2 t ht ht')).2
    have h4 : C * t ^ 3 ≤ |C| * r₀ * t ^ 2 := by
      have h5 : C * t ^ 3 = C * t * t ^ 2 := by ring
      rw [h5]
      refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_abs_self C) ht.le).trans
        (mul_le_mul_of_nonneg_left ht'.le (abs_nonneg C))) (sq_nonneg t)
    have h5 := mul_le_mul_of_nonneg_right h4 h1
    have h6 : (Real.pi + |C| * r₀) * t ^ 2 * curveIntegral e σ foot (fun t y => f (t, y)) =
      Real.pi * t ^ 2 * curveIntegral e σ foot (fun t y => f (t, y)) +
        |C| * r₀ * t ^ 2 * curveIntegral e σ foot (fun t y => f (t, y)) := by ring
    rw [h6]
    exact (sub_le_iff_le_add'.1 h3).trans (add_le_add_right h5 _)
  obtain ⟨s, hs, hsr⟩ : ∃ s, 0 < s ∧ 2 * s < r₀ := ⟨r₀ / 3, by positivity, by linarith⟩
  set K := (Real.pi + |C| * r₀) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max K (Real.exp (D * d) * (1 + D * s) * 4 * K), le_max_of_le_left hK0,
    fun f hf hfc hf0 hfΩ t ht => ?_⟩
  obtain ⟨k2, k3⟩ := k1 hf hfc hf0 hfΩ
  rcases lt_or_ge t r₀ with htr | htr
  · refine (k3 t ht.1 htr).trans ?_
    gcongr
    exact le_max_left _ _
  obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_density h hf hfc hf0 hfΩ ht.1 ht.2
  have h6 := isFiniteMeasure_withDensity_ofReal
    (h1.integrable_of_hasCompactSupport h2 (μ := volume.prod (frameVolume e))).2
  have h7 := measureReal_le h5 hD0 hm (fun p => norm_nonneg _)
    (fun p hp => hδ p ((lt_of_pow_lt_pow_left₀ 2 ht.1.le hp).trans ht.2)) hs (by linarith) le_rfl
  have h8 (r : ℝ) (hr : r ≤ t) : ∫ p in {p | ‖σ p.1 p.2‖ < r}, f (foot p)
      ∂(volume.prod (frameVolume e)) = ((volume.prod (frameVolume e)).withDensity fun p =>
        ENNReal.ofReal (W p)).real {p | ‖σ p.1 p.2‖ < r} := by
    have h9 := measurableSet_lt hm (measurable_const (a := r))
    rw [measureReal_withDensity_ofReal h1.measurable h3 h9]
    exact setIntegral_congr_fun h9 fun p hp => (h4 p ((le_of_lt hp).trans hr)).symm
  have h9 : ((volume.prod (frameVolume e)).withDensity fun p => ENNReal.ofReal (W p)).real
      {p | ‖σ p.1 p.2‖ ≤ s} ≤ K * (2 * s) ^ 2 * curveIntegral e σ foot fun t y => f (t, y) := by
    have h10 : {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ s} ⊆ {p | ‖σ p.1 p.2‖ < 2 * s} := fun p hp =>
      lt_of_le_of_lt hp (show s < 2 * s by linarith)
    exact (measureReal_mono h10).trans
      ((h8 (2 * s) (by linarith)).symm.trans_le (k3 (2 * s) (by positivity) hsr))
  rw [h8 t le_rfl]
  refine h7.trans ((mul_le_mul_of_nonneg_left h9 (by positivity)).trans ?_)
  have h10 : Real.exp (D * t) * (1 + D * s) * (t / s) ^ 2 *
      (K * (2 * s) ^ 2 * curveIntegral e σ foot fun t y => f (t, y)) =
        Real.exp (D * t) * (1 + D * s) * 4 * K * t ^ 2 *
          curveIntegral e σ foot fun t y => f (t, y) := by
    field_simp
    ring
  rw [h10]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _))
    (sq_nonneg t)) k2
  have h11 : Real.exp (D * t) ≤ Real.exp (D * d) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2.le hD0)
  gcongr

end SeibergWitten.VortexSurface

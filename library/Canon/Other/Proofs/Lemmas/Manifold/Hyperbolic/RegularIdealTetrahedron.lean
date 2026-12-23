import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Measure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The volume of an isosceles ideal tetrahedron

The open ideal tetrahedron with one vertex at infinity and the others at the vertices
`-1` and `exp (± 2θ i)` of an isosceles triangle in the unit circle, whose angle at `-1` is `2θ`,
has hyperbolic measure `2 Λ(θ)`. At `θ = π/6` it is regular and the measure is `3 Λ(π/3)`.
-/

noncomputable section

open MeasureTheory Set Real
open scoped ENNReal

namespace Canon.UpperHalfSpace3

/-- The open regular ideal tetrahedron with vertices `∞`, `-1` and `1/2 ± i √3/2`: the points
above the unit sphere over the triangle. -/
def regularIdealTetrahedron : Set UpperHalfSpace3 :=
  {p | p.base.re ∈ Ioo (-1) (1 / 2) ∧
    p.base.im ∈ Ioo (-((p.base.re + 1) / √3)) ((p.base.re + 1) / √3) ∧
    1 < p.base.re ^ 2 + p.base.im ^ 2 + p.height ^ 2}

/-- The tetrahedron is open. -/
theorem isOpen_regularIdealTetrahedron : IsOpen regularIdealTetrahedron := by
  have hr : Continuous fun p : UpperHalfSpace3 => p.base.re :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean
  have hi : Continuous fun p : UpperHalfSpace3 => p.base.im :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean
  have hh : Continuous fun p : UpperHalfSpace3 => p.height := continuous_height
  have hb : Continuous fun p : UpperHalfSpace3 => (p.base.re + 1) / √3 :=
    (hr.add continuous_const).div_const _
  refine ((isOpen_Ioo.preimage hr).inter ?_)
  exact ((isOpen_lt hb.neg hi).inter (isOpen_lt hi hb)).inter
    (isOpen_lt continuous_const (((hr.pow 2).add (hi.pow 2)).add (hh.pow 2)))

/-- The inner integral: for `0 ≤ b < a`, that of `1 / (2 (a² - y²))` over `|y| < b`. -/
theorem lintegral_Ioo_inv_two_mul_sub_sq {a b : ℝ} (hb : 0 ≤ b) (hab : b < a) :
    ∫⁻ y in Ioo (-b) b, ENNReal.ofReal (2 * (a ^ 2 - y ^ 2))⁻¹ =
      ENNReal.ofReal ((log (a + b) - log (a - b)) / (2 * a)) := by
  have ha : 0 < a := hb.trans_lt hab
  set G : ℝ → ℝ := fun y => (log (a + y) - log (a - y)) / (4 * a)
  have hG : ∀ y ∈ Icc (-b) b, HasDerivAt G (2 * (a ^ 2 - y ^ 2))⁻¹ y := by
    intro y hy
    have h1 : 0 < a + y := by linarith [hy.1]
    have h2 : 0 < a - y := by linarith [hy.2]
    have := ((((hasDerivAt_id y).const_add a).log h1.ne').sub
      (((hasDerivAt_id y).const_sub a).log h2.ne')).div_const (4 * a)
    refine this.congr_deriv ?_
    rw [show a ^ 2 - y ^ 2 = (a + y) * (a - y) by ring]
    simp only [id_eq]
    field_simp
    ring
  have hcont : ContinuousOn (fun y : ℝ => (2 * (a ^ 2 - y ^ 2))⁻¹) (Icc (-b) b) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun y hy => ?_
    have h1 : 0 < a + y := by linarith [hy.1]
    have h2 : 0 < a - y := by linarith [hy.2]
    rw [show a ^ 2 - y ^ 2 = (a + y) * (a - y) by ring]
    positivity
  have hint : IntegrableOn (fun y : ℝ => (2 * (a ^ 2 - y ^ 2))⁻¹) (Ioo (-b) b) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioo).2
    (.of_forall fun y hy => inv_nonneg.2 (by nlinarith [hy.1, hy.2]))),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := G)
      (fun y hy => hG y (by rwa [uIcc_of_le (by linarith)] at hy))
      (hcont.intervalIntegrable_of_Icc (by linarith))]
  congr 1
  simp only [G, sub_neg_eq_add, ← sub_eq_add_neg]
  field_simp
  ring

/-- The antiderivative of the last integral in the volume computation. -/
theorem hasDerivAt_tetrahedron_primitive {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) {x : ℝ}
    (hx : x ∈ Ioo (-1) (cos (2 * θ))) :
    HasDerivAt (fun x => lobachevsky (arccos x / 2 + θ) - lobachevsky (arccos x / 2 - θ))
      ((log (√(1 - x ^ 2) + (x + 1) * tan θ) - log (√(1 - x ^ 2) - (x + 1) * tan θ)) /
        (2 * √(1 - x ^ 2))) x ∧
      (x + 1) * tan θ < √(1 - x ^ 2) := by
  set h := arccos x / 2 with hh
  have hx1 : x < 1 := hx.2.trans_le (cos_le_one _)
  have hlo : θ < h := by
    have : arccos (cos (2 * θ)) < arccos x :=
      strictAntiOn_arccos ⟨hx.1.le, hx1.le⟩ ⟨neg_one_le_cos _, cos_le_one _⟩ hx.2
    rw [arccos_cos (by linarith [hθ.1]) (by linarith [hθ.2])] at this
    linarith
  have hhi : h < π / 2 := by
    have := arccos_lt_pi.2 hx.1
    linarith
  have hθc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hc : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hhi⟩
  have hp : 0 < sin (h + θ) := sin_pos_of_pos_of_lt_pi (by linarith [hθ.1])
    (by linarith [hθ.2])
  have hm : 0 < sin (h - θ) := sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [hθ.1, pi_pos])
  have hs : √(1 - x ^ 2) = 2 * sin h * cos h := by
    rw [← sin_arccos, ← sin_two_mul]; congr 1; ring
  have hx' : x + 1 = 2 * cos h ^ 2 := by
    have hcos : cos (2 * h) = x := by
      rw [show 2 * h = arccos x by ring]
      exact cos_arccos hx.1.le hx1.le
    rw [← hcos, cos_two_mul]; ring
  have eP : √(1 - x ^ 2) + (x + 1) * tan θ = cos h / cos θ * (2 * sin (h + θ)) := by
    rw [hs, hx', sin_add, tan_eq_sin_div_cos]
    field_simp
  have eM : √(1 - x ^ 2) - (x + 1) * tan θ = cos h / cos θ * (2 * sin (h - θ)) := by
    rw [hs, hx', sin_sub, tan_eq_sin_div_cos]
    field_simp
  refine ⟨?_, by linarith [eM, mul_pos (div_pos hc hθc) (mul_pos two_pos hm)]⟩
  have ha := (hasDerivAt_arccos hx.1.ne' hx1.ne).div_const 2
  have d₁ := (hasDerivAt_lobachevsky_of_sin_ne_zero (θ := h + θ) hp.ne').comp x
    (ha.add_const θ)
  have d₂ := (hasDerivAt_lobachevsky_of_sin_ne_zero (θ := h - θ) hm.ne').comp x
    (ha.sub_const θ)
  refine (d₁.sub d₂).congr_deriv ?_
  rw [eP, eM, log_mul (by positivity) (by positivity), log_mul (x := cos h / cos θ)
    (y := 2 * sin (h - θ)) (by positivity) (by positivity),
    abs_of_pos (by positivity), abs_of_pos (by positivity)]
  ring

/-- Coordinates `(height, (Re z, Im z))` are measure preserving. -/
theorem measurePreserving_heightBase :
    MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 3) => (v 2, v 0, v 1))
      volume (volume : Measure (ℝ × ℝ × ℝ)) := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).comp
    (PiLp.volume_preserving_ofLp (Fin 3))
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod (volume_preserving_finTwoArrow ℝ)).comp h1

/-- The hyperbolic measure of the region above a positive function over a planar set. -/
theorem hyperbolicMeasure_above {D : Set (ℝ × ℝ)} (hD : MeasurableSet D) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) (hpos : ∀ x ∈ D, 0 < f x) :
    hyperbolicMeasure {p | (p.base.re, p.base.im) ∈ D ∧ f (p.base.re, p.base.im) < p.height ^ 2} =
      ∫⁻ x in D, ENNReal.ofReal (2 * f x)⁻¹ := by
  have hm : Measurable fun p : UpperHalfSpace3 => (p.base.re, p.base.im) :=
    (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean).prodMk
      ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean)).measurable
  have hset : MeasurableSet
      {p : UpperHalfSpace3 | (p.base.re, p.base.im) ∈ D ∧
        f (p.base.re, p.base.im) < p.height ^ 2} :=
    (hm hD).inter (measurableSet_lt (hf.comp hm) (continuous_height.measurable.pow_const 2))
  set T : Set (ℝ × ℝ × ℝ) := {y | 0 < y.1 ∧ y.2 ∈ D ∧ f y.2 < y.1 ^ 2}
  have hT : MeasurableSet T := (measurableSet_lt measurable_const measurable_fst).inter
    ((measurable_snd hD).inter (measurableSet_lt (hf.comp measurable_snd)
      (measurable_fst.pow_const 2)))
  have himage : toEuclidean '' {p | (p.base.re, p.base.im) ∈ D ∧
      f (p.base.re, p.base.im) < p.height ^ 2} =
      (fun v : EuclideanSpace ℝ (Fin 3) => (v 2, v 0, v 1)) ⁻¹' T := by
    ext v
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.height_pos, hp⟩
    · rintro ⟨hv, hp⟩
      refine ⟨⟨⟨v 0, v 1⟩, v 2, hv⟩, hp, ?_⟩
      ext i
      fin_cases i <;> rfl
  rw [hyperbolicMeasure_apply hset, himage]
  refine (measurePreserving_heightBase.setLIntegral_comp_preimage hT
    (f := fun y : ℝ × ℝ × ℝ => ENNReal.ofReal (y.1 ^ 3)⁻¹) (by fun_prop)).trans ?_
  rw [← lintegral_indicator hT, Measure.volume_eq_prod,
    lintegral_prod_symm' _ ((by fun_prop : Measurable _).indicator hT),
    ← lintegral_indicator hD]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ D
  · rw [Set.indicator_of_mem hx]
    have hfx := hpos x hx
    have hIoi : ∀ t, T.indicator (fun y : ℝ × ℝ × ℝ => ENNReal.ofReal (y.1 ^ 3)⁻¹) (t, x) =
        (Ioi (√(f x))).indicator (fun t => ENNReal.ofReal (t ^ 3)⁻¹) t := by
      intro t
      have hiff : (t, x) ∈ T ↔ t ∈ Ioi (√(f x)) := by
        constructor
        · rintro ⟨ht, -, hlt⟩
          exact (sqrt_lt' ht).2 hlt
        · intro ht
          have ht0 : 0 < t := (sqrt_nonneg _).trans_lt ht
          exact ⟨ht0, hx, (sqrt_lt' ht0).1 ht⟩
      by_cases h : (t, x) ∈ T
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.2 h)]
    simp_rw [hIoi]
    rw [lintegral_indicator measurableSet_Ioi]
    have hs := Real.sqrt_pos.2 hfx
    have hcongr : ∀ t ∈ Ioi √(f x), ENNReal.ofReal (t ^ 3)⁻¹ = ENNReal.ofReal (t ^ (-3 : ℝ)) :=
      fun t ht => by
        rw [rpow_neg (hs.trans ht).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hs)
        ((ae_restrict_iff' measurableSet_Ioi).2
          (.of_forall fun t ht => rpow_nonneg (hs.trans ht).le _)),
      integral_Ioi_rpow_of_lt (by norm_num) hs]
    congr 1
    norm_num [rpow_neg hs.le, rpow_two, Real.sq_sqrt hfx.le]
    field_simp
  · rw [Set.indicator_of_notMem hx]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun t => ?_)
    exact Set.indicator_of_notMem (fun h => hx h.2.1) _

/-- The points above the unit sphere over the triangle with vertices `-1` and `exp (± 2θ i)`:
the open ideal tetrahedron with these vertices and infinity. -/
def isoscelesIdealTetrahedron (θ : ℝ) : Set UpperHalfSpace3 :=
  {p | p.base.re ∈ Ioo (-1) (cos (2 * θ)) ∧
    p.base.im ∈ Ioo (-((p.base.re + 1) * tan θ)) ((p.base.re + 1) * tan θ) ∧
    1 < p.base.re ^ 2 + p.base.im ^ 2 + p.height ^ 2}

/-- The isosceles ideal tetrahedron with apex angle `2θ` has volume `2 Λ(θ)`. -/
theorem hyperbolicMeasure_isoscelesIdealTetrahedron {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    hyperbolicMeasure (isoscelesIdealTetrahedron θ) = ENNReal.ofReal (2 * lobachevsky θ) := by
  set b : ℝ → ℝ := fun x => (x + 1) * tan θ with hb
  set e := cos (2 * θ) with he
  have he1 : -1 < e := by
    rw [he, ← cos_pi]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [hθ.1]) le_rfl (by linarith [hθ.2])
  set D : Set (ℝ × ℝ) := {x | x.1 ∈ Ioo (-1) e ∧ x.2 ∈ Ioo (-b x.1) (b x.1)} with hD
  have hDm : MeasurableSet D := by
    refine (measurable_fst measurableSet_Ioo).inter ?_
    exact (measurableSet_lt (by fun_prop) measurable_snd).inter
      (measurableSet_lt measurable_snd (by fun_prop))
  have hlt : ∀ x ∈ Ioo (-1 : ℝ) e, 0 ≤ b x ∧ b x < √(1 - x ^ 2) ∧ 0 < 1 - x ^ 2 :=
    fun x hx => ⟨mul_nonneg (by linarith [hx.1]) (tan_nonneg_of_nonneg_of_le_pi_div_two hθ.1.le
      hθ.2.le), (hasDerivAt_tetrahedron_primitive hθ hx).2,
      by nlinarith [hx.1, hx.2, he, cos_le_one (2 * θ)]⟩
  have hset : isoscelesIdealTetrahedron θ = {p : UpperHalfSpace3 | (p.base.re, p.base.im) ∈ D ∧
      1 - p.base.re ^ 2 - p.base.im ^ 2 < p.height ^ 2} := by
    ext p
    simp only [isoscelesIdealTetrahedron, hD, hb, he, mem_ofPred_eq, and_assoc]
    exact and_congr_right' (and_congr_right' ⟨fun h => by linarith, fun h => by linarith⟩)
  rw [hset, hyperbolicMeasure_above (f := fun x => 1 - x.1 ^ 2 - x.2 ^ 2) hDm (by fun_prop)
    fun x hx => by
      obtain ⟨h0, h1, h2⟩ := hlt x.1 hx.1
      have hy : |x.2| < √(1 - x.1 ^ 2) := (abs_lt.2 ⟨hx.2.1, hx.2.2⟩).trans h1
      have : |x.2| ^ 2 < √(1 - x.1 ^ 2) ^ 2 := pow_lt_pow_left₀ hy (abs_nonneg _) two_ne_zero
      rw [sq_abs, sq_sqrt h2.le] at this
      linarith]
  rw [← lintegral_indicator hDm, Measure.volume_eq_prod,
    lintegral_prod _ ((by fun_prop : Measurable _).indicator hDm).aemeasurable]
  set F : ℝ → ℝ := fun x => (log (√(1 - x ^ 2) + b x) - log (√(1 - x ^ 2) - b x)) /
    (2 * √(1 - x ^ 2))
  have hinner : ∀ x, ∫⁻ y, D.indicator
      (fun x : ℝ × ℝ => ENNReal.ofReal (2 * (1 - x.1 ^ 2 - x.2 ^ 2))⁻¹) (x, y) =
      (Ioo (-1 : ℝ) e).indicator (fun x => ENNReal.ofReal (F x)) x := by
    intro x
    by_cases hx : x ∈ Ioo (-1 : ℝ) e
    · obtain ⟨h0, h1, h2⟩ := hlt x hx
      rw [Set.indicator_of_mem hx, ← lintegral_Ioo_inv_two_mul_sub_sq h0 h1,
        ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ Ioo (-b x) (b x)
      · rw [Set.indicator_of_mem (show (x, y) ∈ D from ⟨hx, hy⟩), Set.indicator_of_mem hy,
          sq_sqrt h2.le]
      · rw [Set.indicator_of_notMem (fun h : (x, y) ∈ D => hy h.2), Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem hx]
      exact lintegral_eq_zero_of_ae_eq_zero
        (.of_forall fun y => Set.indicator_of_notMem (fun h => hx h.1) _)
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ioo]
  set Φ : ℝ → ℝ := fun x =>
    lobachevsky (arccos x / 2 + θ) - lobachevsky (arccos x / 2 - θ)
  have hLc : Continuous lobachevsky :=
    continuous_lobachevsky
  have hΦc : ContinuousOn Φ (Icc (-1) e) := by
    have := continuous_arccos
    exact Continuous.continuousOn (by fun_prop)
  have hΦd : ∀ x ∈ Ioo (-1 : ℝ) e, HasDerivAt Φ (F x) x := fun x hx =>
    (hasDerivAt_tetrahedron_primitive hθ hx).1
  have hFpos : ∀ x ∈ Ioo (-1 : ℝ) e, 0 ≤ F x := by
    intro x hx
    obtain ⟨h0, h1, -⟩ := hlt x hx
    exact div_nonneg (sub_nonneg.2 (log_le_log (by linarith) (by linarith))) (by positivity)
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hΦc hΦd hFpos
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall hFpos)), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le he1.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le he1.le hΦc hΦd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le he1.le).2 hint)]
  congr 1
  have e1 : arccos e = 2 * θ :=
    arccos_cos (by linarith [hθ.1]) (by linarith [hθ.2])
  simp only [Φ, e1, arccos_neg_one]
  have h2 := lobachevsky_pi_sub (π / 2 - θ)
  rw [show π - (π / 2 - θ) = π / 2 + θ by ring] at h2
  rw [show 2 * θ / 2 + θ = 2 * θ by ring, show 2 * θ / 2 - θ = 0 by ring, h2,
    show lobachevsky 0 = 0 by simp [lobachevsky]]
  linarith [lobachevsky_two_mul θ, h2, show lobachevsky (θ + π / 2) = -lobachevsky (π / 2 - θ) by
    rw [add_comm]; exact h2]

/-- The regular ideal tetrahedron is the isosceles one of apex angle `π / 3`. -/
theorem regularIdealTetrahedron_eq :
    regularIdealTetrahedron = isoscelesIdealTetrahedron (π / 6) := by
  unfold regularIdealTetrahedron isoscelesIdealTetrahedron
  rw [show 2 * (π / 6) = π / 3 by ring, cos_pi_div_three, tan_pi_div_six]
  simp only [mul_one_div]

/-- The regular ideal tetrahedron has volume `3 Λ(π/3)`. -/
theorem hyperbolicMeasure_regularIdealTetrahedron :
    hyperbolicMeasure regularIdealTetrahedron = ENNReal.ofReal regularIdealTetrahedronVolume := by
  rw [regularIdealTetrahedron_eq,
    hyperbolicMeasure_isoscelesIdealTetrahedron ⟨by positivity, by linarith [pi_pos]⟩,
    regularIdealTetrahedronVolume_eq]

end Canon.UpperHalfSpace3

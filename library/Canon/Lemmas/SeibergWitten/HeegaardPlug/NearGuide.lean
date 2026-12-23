/-
The field of a guide near its curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm

/-!
# The field of a guide near its curve

On its curve the field of a guide is the vector of length one. Near the curve it differs from this
vector by at most a multiple of the distance, in the lengths of the strips.

## Main results

* `SeibergWitten.HeegaardPlug.Guide.vector_eq_of_isGuide`: the field on the curve.
* `SeibergWitten.HeegaardPlug.Guide.bounds_of_isGuide`: the field near the curve.
* `SeibergWitten.HeegaardPlug.Guide.field_add_int_mul`: the field is periodic.
-/

open Complex Set Topology
open scoped Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Up to the time where the one-form begins the lines are not turned. -/
theorem curlField_eq_of_forall_le {φ : ℝ × ℂ × ℝ → ℝ × ℝ} {x : ℝ × ℂ × ℝ}
    (hφ : DifferentiableAt ℝ φ x) (h : ∀ᶠ y in 𝓝 x, y.2.2 ≤ x.2.2 → φ y = 0) :
    curlField φ x = (0, 1) := by
  set T : Set (ℝ × ℂ × ℝ) := {y | y.2.2 ≤ x.2.2}
  have h0 : Convex ℝ T := (convex_Iic x.2.2).is_linear_preimage
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))).isLinear
  have h1 : UniqueDiffWithinAt ℝ T x := by
    refine uniqueDiffWithinAt_convex h0 ⟨(0, 0, x.2.2 - 1), ?_⟩ (subset_closure (le_refl x.2.2))
    refine mem_interior.2 ⟨{y | y.2.2 < x.2.2}, fun y (hy : y.2.2 < x.2.2) => hy.le,
      isOpen_lt (by fun_prop) continuous_const, ?_⟩
    change x.2.2 - 1 < x.2.2
    linarith
  have h2 : HasFDerivWithinAt φ (0 : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ) T x := by
    refine (hasFDerivWithinAt_const (0 : ℝ × ℝ) x T).congr_of_eventuallyEq ?_
      (h.self_of_nhds le_rfl)
    exact eventually_nhdsWithin_iff.2 h
  have h3 := h1.eq hφ.hasFDerivAt.hasFDerivWithinAt h2
  simp [curlField, h3, Complex.ext_iff, Prod.ext_iff]

variable {σ K κ ℓ η μ d D : ℝ} {h : ℝ → ℝ} {V : ℝ × ℂ × ℝ → ℂ × ℝ}

/-- On the curve the field of a guide is the vector of length one. -/
theorem Guide.vector_eq_of_isGuide (E : Guide)
    (hV : IsGuide E.sign K κ ℓ η μ d D E.turn h E.curve V) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 D) :
    E.vector (s, t) = V (s, E.curve (s, t), t) := by
  obtain ⟨c, hc, h1⟩ := hV.exists_smul_eq s t ht
  have h2 := hV.turnSq_eq_one s t ht
  have h3 : E.vector (s, t) = (√(turnSq (E.turn (E.curve (s, t), t))
      (c • V (s, E.curve (s, t), t))))⁻¹ • c • V (s, E.curve (s, t), t) := by
    rw [h1]
    rfl
  rw [h3, turnSq_smul, h2, mul_one, Real.sqrt_sq hc.le, inv_smul_smul₀ hc.ne']

/-- The derivatives of this vector. -/
theorem Guide.hasFDerivAt_vector_of_isGuide (E : Guide)
    (hV : IsGuide E.sign K κ ℓ η μ d D E.turn h E.curve V) (hℓ : 0 ≤ ℓ) (hh : Continuous h) (s : ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 D) (hξ : |(E.curve (s, t)).im| < η * h t) :
    HasFDerivAt E.vector (fderiv ℝ V (s, E.curve (s, t), t) ∘L (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((fderiv ℝ E.curve (s, t)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) (s, t) := by
  have h1 : IsOpen (guideStrip η D h) := (isOpen_Ioo.preimage continuous_snd).inter
    (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (g := fun p => η * h p.2) (by fun_prop)
      (by fun_prop))
  have h2 := ((hV.contDiffOn_field.contDiffAt (x := (s, E.curve (s, t), t)) ((isOpen_univ.prod
    h1).mem_nhds ⟨mem_univ _, ht, hξ⟩)).differentiableAt (by simp)).hasFDerivAt
  have h3 := ((hV.contDiffOn_curve.contDiffAt (x := (s, t)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    ⟨mem_univ _, by linarith [ht.1], ht.2⟩)).differentiableAt (by simp)).hasFDerivAt
  refine (h2.comp (s, t) (hasFDerivAt_fst.prodMk
    (h3.prodMk hasFDerivAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with y hy
  exact E.vector_eq_of_isGuide hV y.1 hy

/-- The mean value inequality in the lengths of a strip. -/
theorem stripNorm_image_sub_le {F : ℂ → ℂ × ℝ} {g c : ℝ} {a u : ℂ}
    (hF : ∀ r ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ F (a + r * u))
    (hc : ∀ r ∈ Icc (0 : ℝ) 1, stripNorm g (fderiv ℝ F (a + r * u) u) ≤ c) :
    stripNorm g (F (a + u) - F a) ≤ 3 * c := by
  have h1 (L : ℂ × ℝ →L[ℝ] ℝ) (hL : ∀ v, |L v| ≤ stripNorm g v) : |L (F (a + u) - F a)| ≤ c := by
    have h2 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun r : ℝ => L (F (a + r * u)))
        (L (fderiv ℝ F (a + r * u) u)) r := by
      have h3 : HasDerivAt (fun r : ℝ => a + r * u) u r := by
        simpa using ((hasDerivAt_id r).ofReal_comp.mul_const u).const_add a
      exact L.hasFDerivAt.comp_hasDerivAt r ((hF r hr).hasFDerivAt.comp_hasDerivAt r h3)
    have h3 := norm_image_sub_le_of_norm_deriv_le_segment_01' (C := c)
      (fun r hr => (h2 r hr).hasDerivWithinAt) fun r hr => (hL _).trans (hc r ⟨hr.1, hr.2.le⟩)
    simpa using h3
  have h0 (v : ℂ × ℝ) : 0 ≤ √g * |v.1.re| ∧ 0 ≤ |v.1.im| / √g ∧ 0 ≤ |v.2| :=
    ⟨by positivity, by positivity, abs_nonneg _⟩
  have h2 := h1 (√g • reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) fun v => by
    obtain ⟨h3, h4, h5⟩ := h0 v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      reCLM_apply, smul_eq_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg g), stripNorm]
    linarith
  have h3 := h1 ((√g)⁻¹ • imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) fun v => by
    obtain ⟨h3, h4, h5⟩ := h0 v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      imCLM_apply, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg g)),
      stripNorm]
    rw [inv_mul_eq_div]
    linarith
  have h4 := h1 (ContinuousLinearMap.snd ℝ ℂ ℝ) fun v => by
    obtain ⟨h3, h4, h5⟩ := h0 v
    simp only [ContinuousLinearMap.coe_snd', stripNorm]
    linarith
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', imCLM_apply,
    reCLM_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg g), abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg g))]
    at h2 h3 h4
  rw [inv_mul_eq_div] at h3
  simp only [stripNorm]
  linarith

/-- The field of a guide is periodic. -/
theorem Guide.field_add_int_mul (E : Guide) (hw : E.period ≠ 0) (s t : ℝ) (z : ℂ) (n : ℤ) :
    E.field η μ h (s, z + n * E.period, t) = E.field η μ h (s, z, t) := by
  let a : ℝ × ℂ × ℝ := (0, (n * E.period : ℂ), 0)
  have h1 (r : ℝ → ℝ) (x : ℝ × ℂ × ℝ) : E.cutForm r (x + a) = E.cutForm r x := by
    have h2 : E.wave (x + a) = E.wave x := by
      have h3 : 2 * π * (x.2.1 + n * E.period - E.curve (x.1, x.2.2)).re / E.period =
          2 * π * (x.2.1 - E.curve (x.1, x.2.2)).re / E.period + n * (2 * π) := by
        rw [add_sub_right_comm]
        simp
        field_simp
      simp only [wave, a, Prod.fst_add, Prod.snd_add, add_zero, h3, Real.sin_add_int_mul_two_pi]
    simp only [cutForm, form, h2]
    simp [a]
  have h2 (r : ℝ → ℝ) : fderiv ℝ (E.cutForm r) (s, z + n * E.period, t) =
      fderiv ℝ (E.cutForm r) (s, z, t) := by
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := E.cutForm r) (x := (s, z, t)) a
    rw [funext (h1 r)] at h3
    rw [h3]
    simp [a]
  simp only [field, curlField, h2]

/-- **Bounds for a guide near its curve**, before the neck. -/
theorem Guide.bounds_of_isGuide (E : Guide)
    (hV : IsGuide E.sign K κ ℓ η μ d D E.turn h E.curve V) (hℓ : 0 ≤ ℓ) (hh : Continuous h)
    (hpos : ∀ t, 0 < h t) (hη : 0 < η) (s : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 D) (htd : t ≤ D - μ * d)
    (hξ : |(E.curve (s, t)).im| < η / 2 * h t) :
    DifferentiableAt ℝ E.vector (s, t) ∧
      (∀ a, |(fderiv ℝ E.vector (s, t) a).2| ≤
        K * |a.1| + K * stripNorm (h t) (fderiv ℝ E.curve (s, t) a, a.2)) ∧
      ∀ u, |(E.curve (s, t) + u).im| < η / 2 * h t →
        stripNorm (h t) (V (s, E.curve (s, t) + u, t) - E.vector (s, t)) ≤
          3 * (K * stripNorm (h t) (u, 0)) := by
  have hη2 : η / 2 * h t < η * h t := mul_lt_mul_of_pos_right (half_lt_self hη) (hpos t)
  have h1 := E.hasFDerivAt_vector_of_isGuide hV hℓ hh s ht (hξ.trans hη2)
  have h2 (z : ℂ) (hz : |z.im| < η / 2 * h t) := hV.stripNorm_fderiv_le s (z, t) ⟨ht, hz⟩
  simp only [if_pos htd] at h2
  refine ⟨h1.differentiableAt, fun a => ?_, fun u hu => ?_⟩
  · have h3 := h2 _ hξ a.1 (fderiv ℝ E.curve (s, t) a, a.2)
    rw [h1.fderiv]
    refine le_trans ?_ h3
    exact le_add_of_nonneg_left (by positivity)
  · rw [E.vector_eq_of_isGuide hV s ht]
    have h3 : IsOpen (guideStrip η D h) := (isOpen_Ioo.preimage continuous_snd).inter
      (isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (g := fun p => η * h p.2) (by fun_prop)
        (by fun_prop))
    have h4 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : |(E.curve (s, t) + r * u).im| < η / 2 * h t := by
      have h5 : (E.curve (s, t) + r * u).im =
          (1 - r) * (E.curve (s, t)).im + r * (E.curve (s, t) + u).im := by
        simp
        ring
      rw [h5, abs_lt]
      exact convex_Ioo _ _ (abs_lt.1 hξ) (abs_lt.1 hu) (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel _ _)
    have h5 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : HasFDerivAt (fun z => V (s, z, t))
        (fderiv ℝ V (s, E.curve (s, t) + r * u, t) ∘L
          (0 : ℂ →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ ℂ).prod 0)) (E.curve (s, t) + r * u) := by
      have h6 := ((hV.contDiffOn_field.contDiffAt (x := (s, E.curve (s, t) + r * u, t))
        ((isOpen_univ.prod h3).mem_nhds ⟨mem_univ _, ht, (h4 r hr).trans hη2⟩)).differentiableAt
          (by simp)).hasFDerivAt
      exact HasFDerivAt.comp (f := fun z => (s, z, t)) _ h6
        ((hasFDerivAt_const s _).prodMk ((hasFDerivAt_id _).prodMk (hasFDerivAt_const t _)))
    refine stripNorm_image_sub_le (F := fun z => V (s, z, t))
      (fun r hr => (h5 r hr).differentiableAt) fun r hr => ?_
    rw [(h5 r hr).fderiv]
    have h6 := h2 _ (h4 r hr) 0 (u, 0)
    rw [abs_zero, mul_zero, zero_add] at h6
    exact h6

end SeibergWitten.HeegaardPlug

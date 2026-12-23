import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.AdaptedMarking.TorusGenerators
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking.Model

/-!
# The surface of the model of a stabilisation as a punctured torus

The common surface of the two halves of the model is the torus less the point `1`. Where the
first angle is past a quarter turn the torus covers the boundary of the handle, elsewhere the
plane outside the two feet, in coordinates whose lines `β = const` are arcs through the feet. The
second circle through the point opposite the puncture bounds in the handle, the first in the upper
half.

## Main definitions

* `Canon.CassonHeegaard.StabilisedModel.torusMap`

## Main results

* `Canon.CassonHeegaard.StabilisedModel.injOn_torusMap`
* `Canon.CassonHeegaard.StabilisedModel.handle_subset_image_torusMap`,
  `Canon.CassonHeegaard.StabilisedModel.surface_subset_image_torusMap`
* `Canon.CassonHeegaard.StabilisedModel.lineMap_meridian_mem`,
  `Canon.CassonHeegaard.StabilisedModel.lineMap_longitude_mem`
-/

noncomputable section

open Set Filter Topology Metric

namespace Canon.CassonHeegaard.StabilisedModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith

private theorem circle_ext {z w : Circle} (hr : (z : ℂ).re = (w : ℂ).re)
    (hi : (z : ℂ).im = (w : ℂ).im) : z = w :=
  Circle.ext (Complex.ext hr hi)

private theorem exp_re (θ : ℝ) : (Circle.exp θ : ℂ).re = Real.cos θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem exp_im (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-! ### The torus -/

/-- The denominator of the coordinates of the torus. -/
def torusDenom (z : Circle × Circle) : ℝ :=
  Real.sqrt (16 - 15 * max (z.1 : ℂ).re 0 ^ 2) - (z.2 : ℂ).re

/-- The torus less `1` as the surface of the model. -/
def torusMap (z : Circle × Circle) : E3 :=
  !₂[15 / 2 * (z.1 : ℂ).im / torusDenom z,
    -(Real.sqrt 15 / 2 * (z.2 : ℂ).im / torusDenom z),
    15 / 2 * max (-(z.1 : ℂ).re) 0 / torusDenom z]

@[simp] theorem torusMap_zero (z : Circle × Circle) :
    torusMap z 0 = 15 / 2 * (z.1 : ℂ).im / torusDenom z := rfl

@[simp] theorem torusMap_one (z : Circle × Circle) :
    torusMap z 1 = -(Real.sqrt 15 / 2 * (z.2 : ℂ).im / torusDenom z) := rfl

@[simp] theorem torusMap_two (z : Circle × Circle) :
    torusMap z 2 = 15 / 2 * max (-(z.1 : ℂ).re) 0 / torusDenom z := rfl

theorem torusDenom_of_nonpos {z : Circle × Circle} (h : (z.1 : ℂ).re ≤ 0) :
    torusDenom z = 4 - (z.2 : ℂ).re := by
  rw [torusDenom, max_eq_right h, show (16 : ℝ) - 15 * 0 ^ 2 = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem torusDenom_of_nonneg {z : Circle × Circle} (h : 0 ≤ (z.1 : ℂ).re) :
    torusDenom z = Real.sqrt (1 + 15 * (z.1 : ℂ).im ^ 2) - (z.2 : ℂ).re := by
  rw [torusDenom, max_eq_left h]
  congr 2
  linarith [re_sq_add_im_sq z.1]

theorem torusDenom_pos {z : Circle × Circle} (hz : z ≠ 1) : 0 < torusDenom z := by
  have h₁ := re_sq_add_im_sq z.1
  have h₂ := re_sq_add_im_sq z.2
  rcases le_or_gt (z.1 : ℂ).re 0 with h | h
  · rw [torusDenom_of_nonpos h]
    nlinarith
  rw [torusDenom_of_nonneg h.le, sub_pos]
  rcases le_or_gt (z.2 : ℂ).re 0 with hq0 | hq0
  · exact hq0.trans_lt (Real.sqrt_pos.2 (by positivity))
  refine Real.lt_sqrt_of_sq_lt ?_
  by_contra! hc
  have hi : (z.1 : ℂ).im = 0 := by nlinarith
  have hi' : (z.2 : ℂ).im = 0 := by nlinarith
  have hq : (z.2 : ℂ).re = 1 ∨ (z.2 : ℂ).re = -1 := sq_eq_one_iff.1 (by nlinarith)
  rcases hq with hq | hq
  · refine hz (Prod.ext (circle_ext ?_ ?_) (circle_ext ?_ ?_)) <;>
      simp only [Prod.fst_one, Prod.snd_one, Circle.coe_one, Complex.one_re, Complex.one_im]
    exacts [by nlinarith, hi, hq, hi']
  · linarith

theorem continuousOn_torusMap : ContinuousOn torusMap {1}ᶜ := by
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  have hd : ContinuousAt torusDenom z := by
    unfold torusDenom
    fun_prop
  have hne : torusDenom z ≠ 0 := (torusDenom_pos hz).ne'
  refine (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
  fin_cases i
  · exact ContinuousAt.div (by fun_prop) hd hne
  · exact (ContinuousAt.div (by fun_prop) hd hne).neg
  · exact ContinuousAt.div (by fun_prop) hd hne

private theorem sqrt_torusMap {z : Circle × Circle} (h : (z.1 : ℂ).re ≤ 0) :
    Real.sqrt (torusMap z 0 ^ 2 + torusMap z 2 ^ 2) = 15 / 2 / (4 - (z.2 : ℂ).re) := by
  have hq := re_sq_add_im_sq z.2
  rw [torusMap_zero, torusMap_two, torusDenom_of_nonpos h, max_eq_left (by linarith),
    Real.sqrt_eq_iff_mul_self_eq (by positivity) (div_nonneg (by norm_num) (by nlinarith))]
  linear_combination (-((15 / 2 / (4 - (z.2 : ℂ).re)) ^ 2)) * (re_sq_add_im_sq z.1).symm

theorem coreDistSq_torusMap_of_nonpos {z : Circle × Circle} (h : (z.1 : ℂ).re ≤ 0) :
    coreDistSq (torusMap z) = 1 / 4 := by
  have hq := re_sq_add_im_sq z.2
  have hd : 4 - (z.2 : ℂ).re ≠ 0 := by nlinarith
  rw [coreDistSq, sqrt_torusMap h, torusMap_one, torusDenom_of_nonpos h]
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)]

private theorem sq_add_sq_torusMap {z : Circle × Circle} (hz : z ≠ 1) (h : 0 ≤ (z.1 : ℂ).re) :
    torusMap z 0 ^ 2 + torusMap z 1 ^ 2 + 15 / 4 =
      15 / 2 * Real.sqrt (1 + 15 * (z.1 : ℂ).im ^ 2) / torusDenom z := by
  have hd := (torusDenom_pos hz).ne'
  have he := torusDenom_of_nonneg h
  have hq := re_sq_add_im_sq z.2
  have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + 15 * (z.1 : ℂ).im ^ 2 by positivity)
  rw [torusMap_zero, torusMap_one]
  field_simp
  rw [h15, he]
  nlinarith

theorem coreDistSq_torusMap_of_nonneg {z : Circle × Circle} (hz : z ≠ 1)
    (h : 0 ≤ (z.1 : ℂ).re) :
    coreDistSq (torusMap z) = 1 / 4 + 15 / 2 *
      (Real.sqrt (1 + 15 * (z.1 : ℂ).im ^ 2) - 4 * |(z.1 : ℂ).im|) / torusDenom z := by
  have hd := torusDenom_pos hz
  have h2 : torusMap z 2 = 0 := by rw [torusMap_two, max_eq_right (by linarith)]; simp
  rw [coreDistSq, h2, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs, sub_sq,
    sq_abs, mul_sub, sub_div, torusMap_zero, abs_div, abs_mul, abs_of_pos hd,
    abs_of_pos (show (0 : ℝ) < 15 / 2 by norm_num)]
  have := sq_add_sq_torusMap hz h
  rw [torusMap_zero] at this
  linear_combination this

theorem torusMap_mem_surface {z : Circle × Circle} (hz : z ≠ 1) :
    torusMap z ∈ lower ∩ upper := by
  have hd := torusDenom_pos hz
  refine mem_lower_inter_upper_iff.2 ⟨?_, ?_⟩
  · rw [torusMap_two]; positivity
  rcases le_or_gt (z.1 : ℂ).re 0 with h | h
  · exact ⟨(coreDistSq_torusMap_of_nonpos h).ge, .inr (coreDistSq_torusMap_of_nonpos h)⟩
  · refine ⟨?_, .inl (by rw [torusMap_two, max_eq_right (by linarith)]; simp)⟩
    rw [coreDistSq_torusMap_of_nonneg hz h.le, le_add_iff_nonneg_right]
    refine div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 (Real.le_sqrt_of_sq_le ?_))) hd.le
    nlinarith [sq_abs (z.1 : ℂ).im, re_sq_add_im_sq z.1]

private theorem snd_eq {z w : Circle × Circle} (hz : z ≠ 1) (hd : torusDenom z = torusDenom w)
    (h₁ : z.1 = w.1) (h : torusMap z 1 = torusMap w 1) : z.2 = w.2 := by
  refine circle_ext ?_ ?_
  · simpa [torusDenom, h₁] using hd
  · simp only [torusMap_one, hd, neg_inj] at h
    rw [hd.symm, div_left_inj' (torusDenom_pos hz).ne'] at h
    exact mul_left_cancel₀ (by positivity) h

theorem injOn_torusMap : InjOn torusMap {1}ᶜ := by
  intro z hz w hw e
  have e₀ := congrArg (fun v : E3 => v 0) e
  have e₁ := congrArg (fun v : E3 => v 1) e
  have e₂ := congrArg (fun v : E3 => v 2) e
  simp only at e₀ e₁ e₂
  have hdz := torusDenom_pos hz
  have hdw := torusDenom_pos hw
  have hiff : ∀ {u : Circle × Circle}, u ≠ 1 → (torusMap u 2 = 0 ↔ 0 ≤ (u.1 : ℂ).re) :=
    fun {u} hu => by
      rw [torusMap_two, div_eq_zero_iff, or_iff_left (torusDenom_pos hu).ne', mul_eq_zero,
        or_iff_right (by norm_num : (15 / 2 : ℝ) ≠ 0), max_eq_right_iff, neg_nonpos]
  have main : (z.1 : ℂ).re = (w.1 : ℂ).re ∧ (z.1 : ℂ).im = (w.1 : ℂ).im ∧
      torusDenom z = torusDenom w := by
    rcases lt_or_ge (z.1 : ℂ).re 0 with h | h
    · have h' : (w.1 : ℂ).re < 0 := lt_of_not_ge fun h' => h.not_ge
        ((hiff hz).1 (e₂.trans ((hiff hw).2 h')))
      have hs := congrArg (fun v : E3 => Real.sqrt (v 0 ^ 2 + v 2 ^ 2)) e
      simp only [sqrt_torusMap h.le, sqrt_torusMap h'.le] at hs
      have hd : torusDenom z = torusDenom w := by
        rw [torusDenom_of_nonpos h.le, torusDenom_of_nonpos h'.le]
        rwa [div_eq_mul_inv, div_eq_mul_inv _ (4 - (w.2 : ℂ).re),
          mul_right_inj' (by norm_num : (15 / 2 : ℝ) ≠ 0), inv_inj] at hs
      rw [torusMap_zero, torusMap_zero, hd, div_left_inj' hdw.ne'] at e₀
      rw [torusMap_two, torusMap_two, hd, div_left_inj' hdw.ne', max_eq_left (by linarith),
        max_eq_left (by linarith)] at e₂
      exact ⟨by linarith, by linarith, hd⟩
    · have h' := (hiff hw).1 (e₂.symm.trans ((hiff hz).2 h))
      have hs := sq_add_sq_torusMap hz h
      rw [e₀, e₁, sq_add_sq_torusMap hw h'] at hs
      set Q := Real.sqrt (1 + 15 * (z.1 : ℂ).im ^ 2) with hQ
      set Q' := Real.sqrt (1 + 15 * (w.1 : ℂ).im ^ 2) with hQ'
      have hQ0 : 0 < Q := Real.sqrt_pos.2 (by positivity)
      have hQ0' : 0 < Q' := Real.sqrt_pos.2 (by positivity)
      rw [torusMap_zero, torusMap_zero, div_eq_div_iff hdz.ne' hdw.ne'] at e₀
      rw [div_eq_div_iff hdw.ne' hdz.ne'] at hs
      have hbQ : (z.1 : ℂ).im * Q' = (w.1 : ℂ).im * Q := by
        refine mul_right_cancel₀ (mul_pos hdz hdw).ne' ?_
        linear_combination (2 / 15 * torusDenom z * Q') * e₀ +
          (2 / 15 * torusDenom z * (w.1 : ℂ).im) * hs
      have hsq : (z.1 : ℂ).im ^ 2 = (w.1 : ℂ).im ^ 2 := by
        have hb := congrArg (· ^ 2) hbQ
        simp only [mul_pow] at hb
        rw [hQ, hQ', Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hb
        linarith
      have hQQ : Q = Q' := by rw [hQ, hQ', hsq]
      have hd : torusDenom z = torusDenom w := by
        rw [← hQQ] at hs
        exact mul_left_cancel₀ (mul_pos (by norm_num : (0 : ℝ) < 15 / 2) hQ0).ne' hs
      rw [← hQQ] at hbQ
      refine ⟨?_, mul_right_cancel₀ hQ0.ne' hbQ, hd⟩
      nlinarith [re_sq_add_im_sq z.1, re_sq_add_im_sq w.1]
  have h1 : z.1 = w.1 := circle_ext main.1 main.2.1
  exact Prod.ext h1 (snd_eq hz main.2.2 h1 e₁)

theorem torusMap_torusBase : torusMap torusBase = !₂[0, 0, 3 / 2] := by
  have hre : (torusBase.1 : ℂ).re = -1 := by rw [torusBase, exp_re, Real.cos_pi]
  have hd : torusDenom torusBase = 5 := by
    rw [torusDenom_of_nonpos (by linarith), torusBase, exp_re, Real.cos_pi]
    norm_num
  have him : (torusBase.1 : ℂ).im = 0 ∧ (torusBase.2 : ℂ).im = 0 := by
    rw [torusBase, exp_im, Real.sin_pi]
    exact ⟨rfl, rfl⟩
  ext i
  fin_cases i <;> norm_num [torusMap, hd, hre, him]

/-- The boundary of the handle is in the image of the far torus. -/
theorem handle_subset_image_torusMap :
    unknottedHandle ∩ (lower ∩ upper) ⊆ torusMap '' {z | (z, (0 : ℝ)) ∈ farTorus} := by
  rintro v ⟨⟨h2, hle⟩, hv⟩
  have hF : coreDistSq v = 1 / 4 := le_antisymm hle (mem_lower_inter_upper_iff.1 hv).2.1
  set ρ := Real.sqrt (v 0 ^ 2 + v 2 ^ 2) with hρdef
  have hρ2 : ρ ^ 2 = v 0 ^ 2 + v 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hF' : (ρ - 2) ^ 2 + v 1 ^ 2 = 1 / 4 := hF
  have hρ : 0 < ρ := by nlinarith
  have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have hc₁ : Complex.normSq ⟨-(v 2) / ρ, v 0 / ρ⟩ = 1 := by
    rw [Complex.normSq_mk]
    field_simp
    linarith
  have hc₂ : Complex.normSq ⟨4 - 15 / 2 / ρ, -(Real.sqrt 15 * v 1 / ρ)⟩ = 1 := by
    rw [Complex.normSq_mk]
    field_simp
    nlinarith
  set a : Circle := ⟨⟨-(v 2) / ρ, v 0 / ρ⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, hc₁, Real.sqrt_one])⟩
  set b : Circle := ⟨⟨4 - 15 / 2 / ρ, -(Real.sqrt 15 * v 1 / ρ)⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, hc₂, Real.sqrt_one])⟩
  have ha : (a : ℂ).re ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le
  refine ⟨(a, b), ⟨rfl, fun u hu e => ?_⟩, ?_⟩
  · have := congrArg (fun z : Circle × Circle => (z.1 : ℂ).re) e
    simp only [exp_re] at this
    have hb : |u.1| ≤ 3 / 2 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
    have hcos : 0 < Real.cos u.1 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_le.1 hb).1, Real.pi_gt_three],
        by linarith [(abs_le.1 hb).2, Real.pi_gt_three]⟩
    linarith
  · have hd : torusDenom (a, b) = 15 / 2 / ρ := by
      rw [torusDenom_of_nonpos (z := (a, b)) ha]
      simp [b]
    ext i
    fin_cases i
    · simp [hd, a]
      field_simp
    · simp [hd, b]
      field_simp
      linear_combination (v 1) * h15
    · simp [hd, max_eq_left (show (0 : ℝ) ≤ -(a : ℂ).re by linarith)]
      simp [a]
      field_simp

/-- The torus less `1` covers the whole surface of the model. -/
theorem surface_subset_image_torusMap : lower ∩ upper ⊆ torusMap '' {1}ᶜ := by
  intro v hv
  obtain ⟨h2, hF, hor⟩ := mem_lower_inter_upper_iff.1 hv
  rcases hor with h0 | hle
  swap
  · obtain ⟨z, hz, rfl⟩ := handle_subset_image_torusMap ⟨⟨h2, hle.le⟩, hv⟩
    exact mem_image_of_mem _ (show z ≠ 1 from fun h => one_notMem_farTorus (h ▸ hz))
  -- inverse of the coordinates in the plane
  have h15 := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  set G := v 0 ^ 2 + v 1 ^ 2 + 15 / 4 with hG
  have hG4 : 4 * |v 0| ≤ G := by
    rw [coreDistSq, h0, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq_eq_abs] at hF
    nlinarith [sq_abs (v 0)]
  have hG0 : 0 < G := by positivity
  have hR2 : 0 < G ^ 2 - 15 * v 0 ^ 2 := by nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
  set R := Real.sqrt (G ^ 2 - 15 * v 0 ^ 2) with hRdef
  have hR : R ^ 2 = G ^ 2 - 15 * v 0 ^ 2 := Real.sq_sqrt hR2.le
  have hR0 : 0 < R := Real.sqrt_pos.2 hR2
  have hs : (v 0 / R) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity), hR]
    nlinarith [sq_abs (v 0), abs_nonneg (v 0)]
  set a : Circle := ⟨⟨Real.sqrt (1 - (v 0 / R) ^ 2), v 0 / R⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Complex.normSq_mk, Real.mul_self_sqrt (by linarith), ← sq,
      sub_add_cancel, Real.sqrt_one])⟩
  set b : Circle := ⟨⟨(G - 15 / 2) / R, -(Real.sqrt 15 * v 1 / R)⟩, mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_mk]
    field_simp
    linear_combination (4 * v 1 ^ 2) * h15 - 4 * hR - 60 * hG)⟩
  have ha : 0 ≤ (a : ℂ).re := Real.sqrt_nonneg _
  have hd : torusDenom (a, b) = 15 / 2 / R := by
    rw [torusDenom_of_nonneg ha, show Real.sqrt (1 + 15 * (a : ℂ).im ^ 2) = G / R from
      (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2 (by
        simp [a]; field_simp; linarith)]
    simp [b]
    ring
  refine ⟨(a, b), fun h => ?_, ?_⟩
  · have : torusDenom (a, b) = 0 := by rw [h]; norm_num [torusDenom]
    rw [hd] at this
    linarith [div_pos (by norm_num : (0 : ℝ) < 15 / 2) hR0]
  · ext i
    fin_cases i
    · simp [hd, a]
      field_simp
    · simp [hd, b]
      field_simp
      linear_combination (v 1) * h15
    · simp [hd, max_eq_right (neg_nonpos.2 ha), h0]

theorem torusMap_exp_one :
    torusMap (Circle.exp 1, Circle.exp 1) 2 = 0 ∧
      torusMap (Circle.exp 1, Circle.exp 1) ∉ unknottedHandle := by
  have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hne : ((Circle.exp 1, Circle.exp 1) : Circle × Circle) ≠ 1 := fun e => by
    have h := congrArg (fun z : Circle × Circle => (z.1 : ℂ).re) e
    simp [-Circle.coe_exp, exp_re] at h
    linarith [Real.cos_one_le]
  have hre : 0 ≤ (((Circle.exp 1, Circle.exp 1) : Circle × Circle).1 : ℂ).re := by
    rw [exp_re]; exact hcos.le
  refine ⟨by simp [-Circle.coe_exp, exp_re, hcos.le],
    fun h => (mem_unknottedHandle_iff.1 h).2.not_gt ?_⟩
  rw [coreDistSq_torusMap_of_nonneg hne hre, lt_add_iff_pos_right]
  refine div_pos (mul_pos (by norm_num) (sub_pos.2 (Real.lt_sqrt_of_sq_lt ?_)))
    (torusDenom_pos hne)
  rw [exp_im, mul_pow, sq_abs]
  nlinarith [Real.sin_sq_add_cos_sq 1, mul_pos hcos hcos]

/-! ### The two circles through the base point -/

private theorem lineMap_apply_coord (v w : E3) (s : ℝ) (i : Fin 3) :
    AffineMap.lineMap v w s i = (1 - s) * v i + s * w i := by
  simp [AffineMap.lineMap_apply_module]

/-- The segments from the second circle to the base point fill a disc in the handle. -/
theorem lineMap_meridian_mem (β : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (torusMap (Circle.exp Real.pi, β)) (torusMap torusBase) s ∈
      unknottedHandle ∩ ball (0 : E3) 3 := by
  refine and_iff_left_of_imp (fun h => unknottedHandle_subset_ball h) |>.2 ?_
  set z : Circle × Circle := (Circle.exp Real.pi, β)
  set p : E3 := torusMap z
  have hz : (z.1 : ℂ).re ≤ 0 := by simp [z, -Circle.coe_exp, exp_re]
  have hp0 : p 0 = 0 := by simp [p, z, -Circle.coe_exp, exp_im]
  have hp2 : 0 ≤ p 2 := by
    have hd : 0 < torusDenom z := by
      rw [torusDenom_of_nonpos hz]; nlinarith [re_sq_add_im_sq z.2]
    simp only [p, torusMap_two]; positivity
  have hF := coreDistSq_torusMap_of_nonpos hz
  rw [coreDistSq, hp0, show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq hp2] at hF
  change (p 2 - 2) ^ 2 + p 1 ^ 2 = 1 / 4 at hF
  rw [mem_unknottedHandle_iff, coreDistSq]
  simp only [lineMap_apply_coord, torusMap_torusBase, hp0, Matrix.cons_val, mul_zero, add_zero]
  have hv2 : 0 ≤ (1 - s) * p 2 + s * (3 / 2) := by nlinarith [hs.1, hs.2]
  refine ⟨hv2, ?_⟩
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, zero_add, Real.sqrt_sq hv2]
  nlinarith [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.2 hs.2))
    (add_nonneg (sq_nonneg (p 2 - 3 / 2)) (sq_nonneg (p 1))),
    congrArg ((1 - s) * ·) hF]

/-- The segments from the first circle to the base point fill a disc in the upper half. -/
theorem lineMap_longitude_mem (α : Circle) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (torusMap (α, Circle.exp Real.pi)) (torusMap torusBase) s ∈
      upper ∩ ball (0 : E3) 3 := by
  set z : Circle × Circle := (α, Circle.exp Real.pi)
  have hz : z ≠ 1 := fun e => by
    have h := congrArg (fun u : Circle × Circle => (u.2 : ℂ).re) e
    simp [z, -Circle.coe_exp, exp_re] at h
    linarith
  set p : E3 := torusMap z
  have hd := torusDenom_pos hz
  have hp1 : p 1 = 0 := by simp [p, z, -Circle.coe_exp, exp_im]
  have hp2 : 0 ≤ p 2 := by simp only [p, torusMap_two]; positivity
  have hp : p 0 ^ 2 + p 2 ^ 2 ≤ 9 / 4 := by
    rcases le_or_gt (z.1 : ℂ).re 0 with h | h
    · have e := sqrt_torusMap h
      rw [show (z.2 : ℂ).re = -1 by simp [z, -Circle.coe_exp, exp_re]] at e
      rw [show (9 : ℝ) / 4 = (3 / 2) ^ 2 by norm_num, ← Real.sqrt_le_left (by norm_num), e]
      norm_num
    · have hzero : p 2 = 0 := by simp [p, max_eq_right (neg_nonpos.2 h.le)]
      have hb : |(z.1 : ℂ).im| * 5 ≤ torusDenom z := by
        have : |(z.1 : ℂ).im| * 4 ≤ Real.sqrt (1 + 15 * (z.1 : ℂ).im ^ 2) :=
          Real.le_sqrt_of_sq_le (by rw [mul_pow, sq_abs]; nlinarith [re_sq_add_im_sq z.1])
        rw [torusDenom_of_nonneg h.le, show (z.2 : ℂ).re = -1 by simp [z, -Circle.coe_exp, exp_re]]
        nlinarith [re_sq_add_im_sq z.1, sq_abs (z.1 : ℂ).im, abs_nonneg (z.1 : ℂ).im]
      rw [hzero, show p 0 = 15 / 2 * (z.1 : ℂ).im / torusDenom z from rfl, div_pow]
      rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, div_le_iff₀ (by positivity)]
      nlinarith [sq_abs (z.1 : ℂ).im, abs_nonneg (z.1 : ℂ).im]
  set v : E3 := AffineMap.lineMap p (torusMap torusBase) s
  have e : v 0 = (1 - s) * p 0 ∧ v 1 = 0 ∧ v 2 = (1 - s) * p 2 + s * (3 / 2) := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [v, lineMap_apply_coord, torusMap_torusBase, hp1]
  have hw : v 0 ^ 2 + v 2 ^ 2 ≤ 9 / 4 := by
    rw [e.1, e.2.2]
    nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (1 - s)), mul_nonneg hs.1
      (sub_nonneg.2 hs.2), sq_nonneg (p 2 - 3 / 2), mul_nonneg (mul_nonneg hs.1
      (sub_nonneg.2 hs.2)) (add_nonneg (sq_nonneg (p 2 - 3 / 2)) (sq_nonneg (p 0)))]
  refine ⟨mem_upper_iff.2 ⟨?_, ?_⟩, ?_⟩
  · rw [e.2.2]; nlinarith [hs.1, hs.2]
  · rw [coreDistSq, e.2.1]
    have h : Real.sqrt (v 0 ^ 2 + v 2 ^ 2) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    nlinarith
  · rw [mem_ball_zero_iff]
    nlinarith [norm_sq_eq v, norm_nonneg v, hw, e.2.1]

end Canon.CassonHeegaard.StabilisedModel

end

/-
A half circle under the top face through one dotted unknot.
-/
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnExists

/-!
# One arc through one dotted unknot

The diagram of one arc with its ends on the top, which passes through one dotted unknot, draws an
arch, which is isotopic to the half circle under the top face with a flat disk across it.

## Main definitions and results

* `StatementNotions.encircledArc`: the diagram.
* `StatementNotions.EncircledArc.draws_archTangle`: it draws the arch.
* `StatementNotions.EncircledArc.freeEndIsotopic_archTangle`: the arch is isotopic to the half circle.
-/

open Kirby Metric Real Set TangleB
open scoped ContDiff

noncomputable section

namespace StatementNotions

/-- One arc with its ends on the top, through one dotted unknot. -/
def encircledArc : KirbyDiagram 0 2 :=
  KirbyDiagram.cup.comp ((KirbyDiagram.ring 1).tensor (KirbyDiagram.id 1))

namespace EncircledArc

/-- The first coordinate of the arch that is deformed from a minimum under two vertical strands into
the half circle. -/
def archX (u t : ℝ) : ℝ :=
  (1 - u) * (1 / 2 + Curve.smoothStep (3 * t + -1)) + u * (1 - cos (π * t) / 4)

/-- Its height. -/
def archZ (u t : ℝ) : ℝ :=
  (1 - u) * (1 - Curve.smoothHump (3 * t + -1)) + u * (2 - sin (π * t) / 4)

/-- The arch, with vertical legs for `u = 0` and the half circle for `u = 1`. -/
def archCurve (u t : ℝ) : ℝ × ℝ × ℝ :=
  (archX u t, 0, archZ u t)

theorem contDiff_archCurve : ContDiff ℝ ∞ fun p : ℝ × ℝ => archCurve p.1 p.2 := by
  have h1 := Curve.smoothStep_contDiff
  have h2 := Curve.smoothHump_contDiff
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Curve.smoothStep (3 * p.2 + -1) := h1.comp (by fun_prop)
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Curve.smoothHump (3 * p.2 + -1) := h2.comp (by fun_prop)
  unfold archCurve archX archZ
  fun_prop

theorem hasDerivAt_archX (u t : ℝ) : HasDerivAt (archX u)
    ((1 - u) * (3 * deriv Curve.smoothStep (3 * t + -1)) + u * (π * sin (π * t) / 4)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t + -1) 3 t := by
    simpa using ((hasDerivAt_id t).const_mul 3).add_const (-1)
  have h2 : HasDerivAt (fun t : ℝ => π * t) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h3 := (Curve.smoothStep_differentiableAt (3 * t + -1)).hasDerivAt.comp t h1
  have h4 := h2.cos
  exact (((h3.const_add (1 / 2)).const_mul (1 - u)).add
    (((h4.div_const 4).const_sub 1).const_mul u)).congr_deriv (by ring)

theorem hasDerivAt_archZ (u t : ℝ) : HasDerivAt (archZ u)
    (-((1 - u) * (3 * (1 + ((-2) * Curve.smoothStep (3 * t + -1) +
      (1 - 2 * (3 * t + -1)) * deriv Curve.smoothStep (3 * t + -1)))) +
        u * (π * cos (π * t) / 4))) t := by
  have h1 : HasDerivAt (fun t : ℝ => 3 * t + -1) 3 t := by
    simpa using ((hasDerivAt_id t).const_mul 3).add_const (-1)
  have h2 : HasDerivAt (fun t : ℝ => π * t) π t := by
    simpa using (hasDerivAt_id t).const_mul π
  have h3 := (Curve.smoothHump_hasDerivAt (3 * t + -1)).comp t h1
  have h4 := h2.sin
  exact (((h3.const_sub 1).const_mul (1 - u)).add
    (((h4.div_const 4).const_sub 2).const_mul u)).congr_deriv (by ring)

theorem deriv_archCurve (u t : ℝ) :
    deriv (archCurve u) t = (deriv (archX u) t, 0, deriv (archZ u) t) :=
  Curve.deriv_triple (hasDerivAt_archX u t).differentiableAt (differentiableAt_const _)
    (hasDerivAt_archZ u t).differentiableAt |>.trans (by rw [deriv_const])

variable {u t t' : ℝ}

theorem pi_mul_mem (ht : t ∈ Icc (0 : ℝ) 1) : π * t ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le ht.1, mul_le_of_le_one_right pi_pos.le ht.2⟩

theorem cos_lt_cos (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (h : t < t') :
    cos (π * t') < cos (π * t) :=
  strictAntiOn_cos (pi_mul_mem ht) (pi_mul_mem ht') (mul_lt_mul_of_pos_left h pi_pos)

theorem archX_mono (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : t ≤ t') : archX u t ≤ archX u t' := by
  have h1 := Curve.smoothStep_monotone (by linarith : 3 * t + -1 ≤ 3 * t' + -1)
  have h2 := (strictAntiOn_cos.antitoneOn) (pi_mul_mem ht) (pi_mul_mem ht')
    (mul_le_mul_of_nonneg_left h pi_pos.le)
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hu.2)
  have h4 := mul_le_mul_of_nonneg_left h2 hu.1
  unfold archX
  nlinarith

theorem smoothHump_mem {τ : ℝ} (h : τ ∈ Ioo (-1 : ℝ) 2) : Curve.smoothHump τ ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := h
  rcases le_or_gt τ 0 with h2 | h2
  · rw [Curve.smoothHump_of_le (by linarith)]
    constructor <;> linarith
  · rcases lt_or_ge τ 1 with h3 | h3
    · have := Curve.smoothHump_pos h2 h3
      exact ⟨by linarith, Curve.smoothHump_lt_one h2 h3⟩
    · rw [Curve.smoothHump_of_ge (by linarith)]
      constructor <;> linarith

theorem archX_mem (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) : archX u t ∈ Ioo (0 : ℝ) 2 := by
  have h1 := Curve.smoothStep_nonneg (3 * t + -1)
  have h2 := Curve.smoothStep_le_one (3 * t + -1)
  have h3 := neg_one_le_cos (π * t)
  have h4 := cos_le_one (π * t)
  obtain ⟨hu0, hu1⟩ := hu
  unfold archX
  constructor <;> nlinarith

theorem archZ_mem (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    archZ u t ∈ Ioo (0 : ℝ) 2 := by
  have h1 := smoothHump_mem (τ := 3 * t + -1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h2 : 0 < sin (π * t) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ht.1)
    (mul_lt_of_lt_one_right pi_pos ht.2)
  have h3 := sin_le_one (π * t)
  obtain ⟨hu0, hu1⟩ := hu
  unfold archZ
  rcases hu0.eq_or_lt with rfl | hu0
  · constructor <;> linarith [h1.1, h1.2]
  · constructor <;> nlinarith [h1.1, h1.2]

theorem archZ_end (u : ℝ) (ht : t = 0 ∨ t = 1) : archZ u t = 2 := by
  rcases ht with rfl | rfl
  · rw [archZ, Curve.smoothHump_of_le (by norm_num)]
    simp
    ring
  · rw [archZ, Curve.smoothHump_of_ge (by norm_num)]
    simp
    ring

theorem deriv_archCurve_ne_zero (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    deriv (archCurve u) t ≠ 0 := by
  obtain ⟨hu0, hu1⟩ := hu
  have hs : 0 ≤ sin (π * t) := sin_nonneg_of_mem_Icc (pi_mul_mem ht)
  have hd := Curve.deriv_smoothStep_nonneg (3 * t + -1)
  rw [deriv_archCurve, (hasDerivAt_archX u t).deriv, (hasDerivAt_archZ u t).deriv]
  intro h
  obtain ⟨h1, -, h2⟩ := by simpa only [Prod.mk_eq_zero] using h
  have h3 := mul_nonneg (sub_nonneg.2 hu1) hd
  have h4 := mul_nonneg hu0 hs
  have h5 : (1 - u) * deriv Curve.smoothStep (3 * t + -1) = 0 := by
    nlinarith [pi_pos, mul_nonneg h4 pi_pos.le]
  have h6 : u * sin (π * t) = 0 := by
    have : π * (u * sin (π * t)) = 0 := by linear_combination 4 * h1 - 12 * h5
    exact (mul_eq_zero.1 this).resolve_left pi_ne_zero
  rcases hu0.eq_or_lt with rfl | hu0
  · have h7 : deriv Curve.smoothStep (3 * t + -1) = 0 := by simpa using h5
    refine (Curve.deriv_smoothStep_or_smoothHump_ne_zero (3 * t + -1)).elim (· h7) (· ?_)
    rw [(Curve.smoothHump_hasDerivAt _).deriv]
    linarith
  · have h7 := (mul_eq_zero.1 h6).resolve_left hu0.ne'
    have h8 : t = 0 ∨ t = 1 := by
      by_contra h8
      obtain ⟨h8, h9⟩ := not_or.1 h8
      exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (lt_of_le_of_ne ht.1 (Ne.symm h8)))
        (mul_lt_of_lt_one_right pi_pos (lt_of_le_of_ne ht.2 h9))).ne' h7
    have h9 := mul_pos hu0 pi_pos
    rcases h8 with rfl | rfl
    · rw [Curve.smoothStep_of_le (by norm_num), mul_zero π, cos_zero] at h2
      nlinarith
    · rw [Curve.smoothStep_of_ge (by norm_num), mul_one π, cos_pi] at h2
      nlinarith

theorem archCurve_injOn (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : archCurve u t = archCurve u t') : t = t' := by
  wlog hlt : t < t' generalizing t t'
  · rcases (not_lt.1 hlt).eq_or_lt with h' | h'
    · exact h'.symm
    · exact (this ht' ht h.symm h').symm
  obtain ⟨h1, -, h2⟩ := by simpa only [archCurve, Prod.mk.injEq] using h
  have h3 := Curve.smoothStep_monotone (by linarith : 3 * t + -1 ≤ 3 * t' + -1)
  have h4 := cos_lt_cos ht ht' hlt
  have h5 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hu.2)
  unfold archX at h1
  rcases hu.1.eq_or_lt with rfl | hu0
  · have h6 := Curve.bendArc_injective (1 / 2) one_ne_zero true (3 * t + -1) (3 * t' + -1) (by
      simp only [archZ] at h2
      exact Prod.ext (by simp [Curve.bendArc]; linarith) (Prod.ext rfl (by
        simp [Curve.bendArc]; linarith)))
    linarith
  · nlinarith [mul_pos hu0 (sub_pos.2 h4)]

/-- The arch as a framed tangle. -/
def arch (s : ℝ) : FramedTangleB 1 0 where
  width := 2
  height := 2
  width_pos := two_pos
  height_pos := two_pos
  arc _ := archCurve (smoothTransition s)
  circle j := j.elim0
  arc_contDiff _ := contDiff_archCurve.comp (contDiff_prodMk_right _)
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero _ _ ht := deriv_archCurve_ne_zero ⟨smoothTransition.nonneg s,
    smoothTransition.le_one s⟩ ht
  circle_deriv_ne_zero j := j.elim0
  arc_injective _ _ _ ht _ ht' h := ⟨Subsingleton.elim _ _, archCurve_injOn
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩ ht ht' h⟩
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox _ t ht := by
    have hu : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
    obtain ⟨h1, h2⟩ := archX_mem hu t
    obtain ⟨h3, h4⟩ := archZ_mem hu ht
    exact ⟨h1, h2, neg_one_lt_zero, one_pos, h3, h4⟩
  circle_mem_openBox j := j.elim0
  arc_zero_mem _ := by
    have hu : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
    exact ⟨(archX_mem hu 0).1, (archX_mem hu 0).2, rfl, Or.inr (archZ_end _ (Or.inl rfl))⟩
  arc_one_mem _ := by
    have hu : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
      ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
    exact ⟨(archX_mem hu 1).1, (archX_mem hu 1).2, rfl, Or.inr (archZ_end _ (Or.inr rfl))⟩
  arcFrame _ _ := (0, -1, 0)
  circleFrame j := j.elim0
  arcFrame_not_tangent _ t _ c h := by
    rw [deriv_archCurve] at h
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

theorem isSmoothFamily_arch : FramedTangleB.IsSmoothFamily arch :=
  ⟨⟨fun _ => rfl, fun _ => rfl, fun _ => contDiff_archCurve.comp
    ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd), fun j => j.elim0⟩,
    fun _ => contDiff_const, fun j => j.elim0⟩

theorem orientedCarrier_arch (s : ℝ) : (arch s).toTangleB.orientedCarrier =
    curveRays (archCurve (smoothTransition s)) (Icc 0 1) := by
  rw [orientedCarrier_eq_iUnion_arc]
  show (⋃ _ : Fin 1, curveRays (archCurve (smoothTransition s)) (Icc 0 1)) = _
  exact iUnion_const _

/-! ### The disk across the left leg -/

/-- The centre of the disk. -/
def rimCentre (u : ℝ) : ℝ × ℝ × ℝ :=
  archCurve u (1 / 6)

/-- The linear part of the disk. -/
def rimLinear (r u : ℝ) : ℂ →L[ℝ] ℝ × ℝ × ℝ :=
  (((1 - u) / 4 + u * (r * cos (π / 6))) • Complex.reCLM).prod
    ((((1 - u) / 2 + u * r) • Complex.imCLM).prod
      (((1 - u) / 4) • Complex.imCLM + (u * (r / 2)) • Complex.reCLM))

theorem rimLinear_apply (r u : ℝ) (w : ℂ) : rimLinear r u w =
    (((1 - u) / 4 + u * (r * cos (π / 6))) * w.re, ((1 - u) / 2 + u * r) * w.im,
      (1 - u) / 4 * w.im + u * (r / 2) * w.re) := rfl

variable {r : ℝ}

theorem cos_pi_div_six_pos : 0 < cos (π / 6) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

theorem mix_pos (hu : u ∈ Icc (0 : ℝ) 1) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1 - u) * a + u * b := by
  rcases hu.1.eq_or_lt with h | h
  · simpa [← h]
  · nlinarith [mul_pos h hb, mul_nonneg (sub_nonneg.2 hu.2) ha.le]

theorem archX_sixth (u : ℝ) : archX u (1 / 6) = (1 - u) * (1 / 2) + u * (1 - cos (π / 6) / 4) := by
  rw [archX, Curve.smoothStep_of_le (by norm_num), mul_one_div π]
  ring

theorem archZ_sixth (u : ℝ) : archZ u (1 / 6) = (1 - u) * (3 / 2) + u * (2 - 1 / 8) := by
  rw [archZ, Curve.smoothHump_of_le (by norm_num), mul_one_div π, sin_pi_div_six]
  ring

/-- Before the disk the arch is higher. -/
theorem archZ_sixth_lt (hu : u ∈ Icc (0 : ℝ) 1) (ht : 0 ≤ t) (h : t < 1 / 6) :
    archZ u (1 / 6) < archZ u t := by
  have h1 : sin (π * t) < 1 / 2 := by
    rw [← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by nlinarith [pi_pos, mul_nonneg pi_pos.le ht])
      (by linarith [pi_pos]) (by nlinarith [pi_pos])
  have h2 := mix_pos hu (by linarith : 0 < 1 / 2 - 3 * t)
    (by linarith : 0 < 1 / 8 - sin (π * t) / 4)
  rw [archZ_sixth, archZ, Curve.smoothHump_of_le (by linarith)]
  linarith

/-- Behind the disk the arch is lower, up to the other leg. -/
theorem archZ_lt_sixth (hu : u ∈ Icc (0 : ℝ) 1) (h : 1 / 6 < t) (h' : t < 5 / 6) :
    archZ u t < archZ u (1 / 6) := by
  have h1 : 1 / 2 < sin (π * t) := by
    rw [← sin_pi_div_six]
    rcases le_total t (1 / 2) with ht | ht
    · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
    · rw [← sin_pi_sub (π * t)]
      exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by nlinarith [pi_pos])
        (by nlinarith [pi_pos])
  have h2 : -(1 / 2) < Curve.smoothHump (3 * t + -1) := by
    rcases le_or_gt (3 * t + -1) 0 with h0 | h0
    · rw [Curve.smoothHump_of_le (by linarith)]
      linarith
    · rcases lt_or_ge (3 * t + -1) 1 with h3 | h3
      · linarith [Curve.smoothHump_pos h0 h3]
      · rw [Curve.smoothHump_of_ge (by linarith)]
        linarith
  have h3 := mix_pos hu (by linarith : 0 < Curve.smoothHump (3 * t + -1) + 1 / 2)
    (by linarith : 0 < sin (π * t) / 4 - 1 / 8)
  rw [archZ_sixth, archZ]
  linarith

/-- The arch crosses the disk once, in its centre. -/
theorem eq_of_archCurve_eq (hr : r ∈ Ioo (0 : ℝ) (1 / 8)) (hu : u ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (h : rimCentre u + rimLinear r u w = archCurve u t) : t = 1 / 6 ∧ w = 0 := by
  have hc := cos_pi_div_six_pos
  rw [rimLinear_apply] at h
  obtain ⟨h1, h2, h3⟩ := by simpa only [rimCentre, archCurve, Prod.mk_add_mk, Prod.mk.injEq] using h
  have hi : w.im = 0 := by
    have := mix_pos hu one_half_pos hr.1
    have h2' : ((1 - u) * (1 / 2) + u * r) * w.im = 0 := by linarith
    exact (mul_eq_zero.1 h2').resolve_left this.ne'
  rw [hi, mul_zero, zero_add] at h3
  have hp := mix_pos hu (by norm_num : (0 : ℝ) < 1 / 4) (mul_pos hr.1 hc)
  set p := (1 - u) / 4 + u * (r * cos (π / 6)) with hpe
  replace hp : 0 < p := by linarith
  have hx := (le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hw)
  rcases lt_trichotomy t (1 / 6) with h4 | rfl | h4
  · have h5 := archX_mono hu ht ⟨by norm_num, by norm_num⟩ h4.le
    have h6 := archZ_sixth_lt hu ht.1 h4
    have h7 : w.re ≤ 0 := by
      by_contra h7
      nlinarith [mul_pos hp (not_le.1 h7)]
    nlinarith [mul_nonneg hu.1 (mul_nonneg hr.1.le (neg_nonneg.2 h7))]
  · have h5 : p * w.re = 0 := by linarith
    exact ⟨rfl, Complex.ext ((mul_eq_zero.1 h5).resolve_left hp.ne') hi⟩
  · rcases lt_or_ge t (5 / 6) with h5 | h5
    · have h6 := archX_mono hu ⟨by norm_num, by norm_num⟩ ht h4.le
      have h7 := archZ_lt_sixth hu h4 h5
      have h8 : 0 ≤ w.re := by
        by_contra h8
        nlinarith [mul_pos hp (neg_pos.2 (not_le.1 h8))]
      nlinarith [mul_nonneg hu.1 (mul_nonneg hr.1.le h8)]
    · have h6 : cos (π * t) ≤ -cos (π / 6) := by
        rw [← cos_pi_sub]
        exact strictAntiOn_cos.antitoneOn ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
          (pi_mul_mem ht) (by nlinarith [pi_pos])
      have h7 : archX u t = (1 - u) * (3 / 2) + u * (1 - cos (π * t) / 4) := by
        rw [archX, Curve.smoothStep_of_ge (by linarith)]
        ring
      have h8 := mul_le_mul_of_nonneg_left h6 hu.1
      have h9 := mix_pos hu (by norm_num : (0 : ℝ) < 3 / 4)
        (by positivity : 0 < cos (π / 6) * (3 / 8))
      have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr.2.le hc.le) hu.1
      rw [archX_sixth] at h1
      nlinarith [mul_le_mul_of_nonneg_left hx hp.le]

theorem areSpanningDisks_arch (hr : r ∈ Ioo (0 : ℝ) (1 / 8)) (s : ℝ) :
    AreSpanningDisks (arch s).toTangleB fun (_ : Fin 1) w =>
      rimCentre (smoothTransition s) + rimLinear r (smoothTransition s) w := by
  have hu : smoothTransition s ∈ Icc (0 : ℝ) 1 :=
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have hc := cos_pi_div_six_pos
  have hp := mix_pos hu (by norm_num : (0 : ℝ) < 1 / 4) (mul_pos hr.1 hc)
  have hq := mix_pos hu one_half_pos hr.1
  have hinj : ∀ w, (rimLinear r (smoothTransition s) w).1 = 0 →
      (rimLinear r (smoothTransition s) w).2.1 = 0 → w = 0 := fun w h1 h2 => by
    rw [rimLinear_apply] at h1 h2
    exact Complex.ext ((mul_eq_zero.1 h1).resolve_left (by linarith))
      ((mul_eq_zero.1 h2).resolve_left (by linarith))
  refine areSpanningDisks_flat _ _ (fun w w' h => sub_eq_zero.1 (hinj _ ?_ ?_)) (fun w hw => ?_)
    fun w hw v hv => ?_
  · rw [map_sub, h, sub_self]
    rfl
  · rw [map_sub, h, sub_self]
    rfl
  · have hw' := mem_closedBall_zero_iff.1 hw
    have h1 := abs_le.1 ((Complex.abs_re_le_norm w).trans hw')
    have h2 := abs_le.1 ((Complex.abs_im_le_norm w).trans hw')
    have h3 := cos_le_one (π / 6)
    have h4 : |r * cos (π / 6) * w.re| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos (mul_pos hr.1 hc)]
      have := mul_le_one₀ h3 (abs_nonneg w.re) (abs_le.2 h1)
      nlinarith [hr.1, hr.2]
    have h5 : |r * w.re| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hr.1]
      nlinarith [hr.1, hr.2, abs_le.2 h1, abs_nonneg w.re]
    have h6 : |r * w.im| ≤ 1 / 8 := by
      rw [abs_mul, abs_of_pos hr.1]
      nlinarith [hr.1, hr.2, abs_le.2 h2, abs_nonneg w.im]
    rw [abs_le] at h4 h5 h6
    rw [rimLinear_apply, rimCentre, archCurve, archX_sixth, archZ_sixth]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Prod.mk_add_mk]
    · linarith [mix_pos hu (by linarith : 0 < 1 / 2 + w.re / 4)
        (by linarith : 0 < 1 - cos (π / 6) / 4 + r * cos (π / 6) * w.re)]
    · change _ < (2 : ℝ)
      linarith [mix_pos hu (by linarith : 0 < 2 - (1 / 2 + w.re / 4))
        (by linarith : 0 < 2 - (1 - cos (π / 6) / 4 + r * cos (π / 6) * w.re))]
    · linarith [mix_pos hu (by linarith : 0 < 1 + w.im / 2) (by linarith : 0 < 1 + r * w.im)]
    · linarith [mix_pos hu (by linarith : 0 < 1 - w.im / 2) (by linarith : 0 < 1 - r * w.im)]
    · linarith [mix_pos hu (by linarith : 0 < 3 / 2 + w.im / 4)
        (by linarith : 0 < 2 - 1 / 8 + r * w.re / 2)]
    · change _ < (2 : ℝ)
      linarith [mix_pos hu (by linarith : 0 < 2 - (3 / 2 + w.im / 4))
        (by linarith : 0 < 2 - (2 - 1 / 8 + r * w.re / 2))]
  · rw [orientedCarrier_arch] at hv
    obtain ⟨t, ht, k, hk, e⟩ := hv
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := eq_of_archCurve_eq hr hu ht (mem_closedBall_zero_iff.1 hw) e1
    refine ⟨by simp, ?_⟩
    rintro ⟨w', hw'⟩
    have hd := Curve.deriv_smoothStep_nonneg (3 * (1 / 6) + -1)
    rw [deriv_archCurve, (hasDerivAt_archX _ _).deriv, (hasDerivAt_archZ _ _).deriv,
      rimLinear_apply, Curve.smoothStep_of_le (by norm_num), mul_one_div π, sin_pi_div_six] at hw'
    obtain ⟨h1, h2, h3⟩ := by simpa only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq] using hw'
    have h4 : w'.im = 0 :=
      (mul_eq_zero.1 (h2.trans (mul_zero k))).resolve_left (by linarith)
    rw [h4] at h3
    have h5 : 0 ≤ w'.re := by
      by_contra h5
      have h6 := mul_nonneg hk.le (add_nonneg (mul_nonneg (sub_nonneg.2 hu.2)
        (mul_nonneg zero_le_three hd)) (mul_nonneg hu.1 (by positivity : 0 ≤ π * (1 / 2) / 4)))
      nlinarith [mul_pos hp (neg_pos.2 (not_le.1 h5))]
    have h6 : 0 < 3 * (1 + (-2 * 0 + (1 - 2 * (3 * (1 / 6) + -1)) *
        deriv Curve.smoothStep (3 * (1 / 6) + -1))) := by linarith
    have h7 := mul_pos hk (mix_pos hu h6 (by positivity : 0 < π * cos (π / 6) / 4))
    nlinarith [mul_nonneg hu.1 (mul_nonneg hr.1.le h5)]

/-! ### The diagram of the arch with vertical legs -/

/-- A minimum. -/
def cupTangle : KirbyTangle 1 0 0 :=
  .ofDisks (FramedTangleB.cup true) (fun i => i.elim0) ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- A vertical strand. -/
def strandTangle : KirbyTangle 1 0 0 :=
  .ofDisks (FramedTangleB.strands [false]) (fun i => i.elim0)
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem isTensor_legs : (KirbyTangle.ring [true] true).toFramedTangleB.IsTensor
    strandTangle.toFramedTangleB
      (FramedTangleB.tensor (FramedTangleB.strands [true]) (FramedTangleB.strands [false]) rfl) :=
  FramedTangleB.isTensor_tensor _ _ _

/-- Two vertical strands, the left one with the disk of a dotted unknot across it. -/
def legsTangle : KirbyTangle 2 0 1 :=
  KirbyTangle.juxtapose isTensor_legs

theorem curveRays_of_eq_strand {γ : ℝ → ℝ × ℝ × ℝ} {x c : ℝ} {p : ℝ × ℝ × ℝ} {b : Bool} {s : Set ℝ}
    (hs : IsOpen s) (h : ∀ t ∈ s, γ t = Curve.strand x 1 b (t + c) + p)
    (hc : Icc (-c) (1 - c) ⊆ s) : curveRays γ (Icc (-c) (1 - c)) =
      (fun q => (q.1 + p, q.2)) '' curveRays (Curve.strand x 1 b) (Icc 0 1) := by
  have e := curveRays_comp_affine (fun t => Curve.strand x 1 b t + p) one_pos c (Icc (-c) (1 - c))
  rw [image_affine_Icc' one_pos] at e
  simp only [one_mul, neg_add_cancel, sub_add_cancel] at e
  rw [image_add_curveRays, ← e]
  exact curveRays_congr (fun t ht => h t (hc ht)) fun t ht => Filter.EventuallyEq.deriv_eq
    (Filter.eventually_of_mem (hs.mem_nhds (hc ht)) h)

theorem curveRays_left_leg : curveRays (Curve.bendArc (1 / 2) 1 true) (Icc (-1) 0) =
    (fun q => (q.1 + (0, 0, 1), q.2)) '' curveRays (Curve.strand (1 / 2) 1 true) (Icc 0 1) := by
  have h := curveRays_of_eq_strand (γ := Curve.bendArc (1 / 2) 1 true) (x := 1 / 2) (c := 1)
    (p := (0, 0, 1)) (b := true) (isOpen_Iio (a := 1 / 3)) (fun t ht => ?_) fun t ht => ?_
  · rwa [sub_self] at h
  · rw [Curve.bendArc_of_le _ _ _ (le_of_lt ht)]
    simp [Curve.strand]
    ring
  · exact ht.2.trans_lt (by norm_num)

theorem curveRays_right_leg : curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 1 2) =
    (fun q => (q.1 + (1, 0, 1), q.2)) '' curveRays (Curve.strand (1 / 2) 1 false) (Icc 0 1) := by
  have h := curveRays_of_eq_strand (γ := Curve.bendArc (1 / 2) 1 true) (x := 1 / 2) (c := -1)
    (p := (1, 0, 1)) (b := false) (isOpen_Ioi (a := 2 / 3)) (fun t ht => ?_) fun t ht => ?_
  · rwa [neg_neg, sub_neg_eq_add, one_add_one_eq_two] at h
  · rw [Curve.bendArc_of_ge _ _ _ (le_of_lt ht)]
    simp [Curve.strand]
  · exact (by norm_num : (2 / 3 : ℝ) < - -1).trans_le ht.1

theorem orientedCarrier_strands_singleton (b : Bool) :
    (strands [b]).orientedCarrier = curveRays (Curve.strand (1 / 2) 1 b) (Icc 0 1) := by
  rw [orientedCarrier_eq_iUnion_arc]
  ext q
  simp [strands]

/-- The arch with vertical legs is a minimum under two strands. -/
theorem orientedCarrier_arch_zero : (arch 0).toTangleB.orientedCarrier =
    curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 0 1 ∪ (Icc (-1) 0 ∪ Icc 1 2)) := by
  have h : archCurve (smoothTransition 0) = fun t => Curve.bendArc (1 / 2) 1 true (3 * t + -1) := by
    funext t
    simp [archCurve, archX, archZ, Curve.bendArc]
  have h' : Icc (0 : ℝ) 1 ∪ (Icc (-1) 0 ∪ Icc 1 2) = Icc (-1) 2 := by
    rw [union_left_comm, Icc_union_Icc_eq_Icc zero_le_one one_le_two,
      Icc_union_Icc_eq_Icc (by norm_num) zero_le_two]
  rw [orientedCarrier_arch, h, curveRays_comp_affine _ zero_lt_three,
    image_affine_Icc' zero_lt_three, h']
  norm_num

theorem image_orientedCarrier_legsTangle :
    (fun q => (q.1 + (0, 0, 1), q.2)) '' legsTangle.toTangleB.orientedCarrier =
      curveRays (Curve.bendArc (1 / 2) 1 true) (Icc (-1) 0 ∪ Icc 1 2) := by
  have h : legsTangle.toTangleB.orientedCarrier = (strands [true]).orientedCarrier ∪
      (fun q => (q.1 + (max 1 ((1 : ℕ) : ℝ), 0, 0), q.2)) '' (strands [false]).orientedCarrier :=
    isTensor_legs.1.2.2.2
  rw [h, image_union, image_image, orientedCarrier_strands_singleton,
    orientedCarrier_strands_singleton, curveRays_union, curveRays_left_leg, curveRays_right_leg]
  simp [add_assoc]

theorem isProduct_arch : legsTangle.toTangleB.IsProduct cupTangle.toTangleB (arch 0).toTangleB := by
  have hcup : cupTangle.toTangleB.orientedCarrier =
      curveRays (Curve.bendArc (1 / 2) 1 true) (Icc 0 1) := by
    rw [orientedCarrier_eq_iUnion_arc]
    show (⋃ _ : Fin 1, curveRays (Curve.directed true (Curve.bendArc (1 / 2) 1 true)) (Icc 0 1)) = _
    exact iUnion_const _
  refine ⟨?_, rfl, ?_, fun x v => ?_, ?_⟩
  · change max 1 ((1 : ℕ) : ℝ) + max 1 ((1 : ℕ) : ℝ) = 2
    norm_num
  · exact one_add_one_eq_two.symm
  · have h : ((x, 0, 0), v) ∈ legsTangle.toTangleB.orientedCarrier ↔ ((x, 0, 1), v) ∈
        curveRays (Curve.bendArc (1 / 2) 1 true) (Icc (-1) 0 ∪ Icc 1 2) := by
      rw [← image_orientedCarrier_legsTangle]
      refine ⟨fun h => ⟨_, h, by simp⟩, ?_⟩
      rintro ⟨⟨⟨x', y', z'⟩, v'⟩, hq, e⟩
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ : (x' = x ∧ y' = 0 ∧ z' = 0) ∧ v' = v := by simpa using e
      exact hq
    rw [h, hcup]
    constructor
    · rintro ⟨t, ht, k, hk, e⟩
      have e3 : (1 : ℝ) = 1 - Curve.smoothHump t := congrArg (fun q => q.1.2.2) e
      refine ⟨t, ?_, k, hk, e⟩
      rcases ht with ht | ht
      · rw [Curve.smoothHump_of_le (by linarith [ht.2])] at e3
        constructor <;> linarith [ht.1, ht.2]
      · rw [Curve.smoothHump_of_ge (by linarith [ht.1])] at e3
        constructor <;> linarith [ht.1, ht.2]
    · rintro ⟨t, ht, k, hk, e⟩
      have e3 : (1 : ℝ) = 1 - Curve.smoothHump t := congrArg (fun q => q.1.2.2) e
      refine ⟨t, ?_, k, hk, e⟩
      rcases ht.1.eq_or_lt with rfl | h0
      · exact Or.inl ⟨by norm_num, le_rfl⟩
      · rcases ht.2.eq_or_lt with rfl | h1
        · exact Or.inr ⟨le_rfl, one_le_two⟩
        · linarith [Curve.smoothHump_pos h0 h1]
  · rw [orientedCarrier_arch_zero, curveRays_union, hcup]
    exact congrArg _ image_orientedCarrier_legsTangle.symm

/-- The arch with the disk across its left leg, as a Kirby tangle. -/
def archTangle (hr : r ∈ Ioo (0 : ℝ) (1 / 8)) (s : ℝ) : KirbyTangle 1 0 1 :=
  .ofDisks (arch s)
    (fun _ w => rimCentre (smoothTransition s) + rimLinear r (smoothTransition s) w)
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩ (areSpanningDisks_arch hr s)

/-- The arch with vertical legs is deformed into the half circle, together with the disk. -/
theorem freeEndIsotopic_archTangle (hr : r ∈ Ioo (0 : ℝ) (1 / 8)) :
    (archTangle hr 0).eraseDots.FreeEndIsotopic (archTangle hr 1).eraseDots := by
  refine ⟨_, .refl _, _, KirbyTangle.isSmoothFamily_eraseDots (T := archTangle hr)
    isSmoothFamily_arch fun _ => ?_, .refl _, .refl _⟩
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℂ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => rimCentre (smoothTransition p.1) :=
    contDiff_archCurve.comp (h3.prodMk contDiff_const)
  simp only [archTangle, KirbyTangle.ofDisks, rimLinear_apply]
  fun_prop

/-- **The arch with the disk across its left leg is drawn** by the diagram of one arc through one
dotted unknot. -/
theorem draws_archTangle (hr : r ∈ Ioo (0 : ℝ) (1 / 8)) : Draws encircledArc (archTangle hr 0) := by
  have hs : Draws (KirbyDiagram.id 1) strandTangle := .id [false] rfl
  have hc : Draws KirbyDiagram.cup cupTangle := .cup true rfl
  have h : Draws ((KirbyDiagram.ring 1).tensor (KirbyDiagram.id 1)) legsTangle :=
    (Draws.ring [true] true).tensor hs isTensor_legs.1 (KirbyTangle.range_disk_juxtapose _)
      (KirbyDrawing.hasRegularProjection_of_isTensor (KirbyDrawing.hasRegularProjection_ring _ _)
        (KirbyDrawing.hasRegularProjection_of_draws hs) isTensor_legs.1
        (KirbyTangle.range_disk_juxtapose _))
  suffices hd : range (archTangle hr 0).disk = range cupTangle.disk ∪
      (fun Δ w => Δ w + (0, 0, cupTangle.height)) '' range legsTangle.disk from
    hc.comp h isProduct_arch hd (KirbyDrawing.hasRegularProjection_of_isProduct
      (KirbyDrawing.hasRegularProjection_of_draws hc)
      (KirbyDrawing.hasRegularProjection_of_draws h) isProduct_arch hd)
  have h0 : range cupTangle.disk = ∅ := range_eq_empty _
  have h1 : range legsTangle.disk = {(KirbyTangle.ring [true] true).disk 0} := by
    have h2 : range strandTangle.disk = ∅ := range_eq_empty _
    refine (KirbyTangle.range_disk_juxtapose isTensor_legs).trans ?_
    rw [h2, image_empty, union_empty]
    exact range_unique (ι := Fin 1)
  rw [h0, h1, empty_union, image_singleton]
  refine (range_unique (ι := Fin 1)).trans (congrArg _ (funext fun w => ?_))
  simp only [archTangle, KirbyTangle.ofDisks, smoothTransition.zero, rimLinear_apply, rimCentre,
    archCurve, archX_sixth, archZ_sixth, KirbyTangle.disk_ring, cupTangle, FramedTangleB.cup,
    TangleB.cup]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [-mul_eq_mul_right_iff] <;> ring

end EncircledArc

end StatementNotions

end

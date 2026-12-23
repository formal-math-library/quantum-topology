/-
Regularity of the maps that carry the closure of a vertical strand to a round circle.
-/
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Elements
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Regularity of the maps that round the closure of a vertical strand

Along the loop the coordinate across it vanishes and grows at unit speed along the framing, the
plane loop turns positively about the point of height `5 / 8` of the axis, and the moved direction
and the new framing are independent in every stage.

## Main results

* `RibbonDiagramB.UnknotLoop.IsDirection.turning_pos`: the loop turns positively.
* `RibbonDiagramB.UnknotLoop.independent`: the moved direction and the new framing are
  independent.
-/

open Set RibbonGraphB Filter Topology
open scoped ContDiff

noncomputable section

namespace RibbonDiagramB.UnknotLoop

/-- The derivative of a differentiable function in a direction, from its values on the line. -/
theorem fderiv_eq_of_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ × ℝ → F} {p v : ℝ × ℝ × ℝ} {d : F} (hf : DifferentiableAt ℝ f p)
    (h : HasDerivAt (fun t : ℝ => f (p + t • v)) d 0) : fderiv ℝ f p v = d := by
  rw [← hf.lineDeriv_eq_fderiv]
  exact h.deriv

theorem differentiable_flatX (c : ℝ) : Differentiable ℝ (flatX c) :=
  ((contDiff_const (c := c)).unknotLoop_flatX contDiff_id).differentiable (by simp)

theorem differentiable_flatY (c : ℝ) : Differentiable ℝ (flatY c) :=
  ((contDiff_const (c := c)).unknotLoop_flatY contDiff_id).differentiable (by simp)

theorem differentiable_radial (c b : ℝ) : Differentiable ℝ (radial c b) :=
  ((contDiff_const (c := c)).unknotLoop_radial contDiff_const contDiff_id).differentiable (by simp)

theorem radial_pos {b : ℝ} (c : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) :
    0 < radial c b p := by
  have hg : 0 < guard (1 / 128) (flatX c p ^ 2 + (p.2.2 - 5 / 8) ^ 2) :=
    guard_pos (by norm_num) (by positivity)
  have hs := Real.sqrt_pos.2 hg
  rw [radial]
  rcases hb.2.eq_or_lt with rfl | h
  · simp only [sub_self, zero_add]
    positivity
  · have : 0 ≤ b / (4 * Real.sqrt (guard (1 / 128) (flatX c p ^ 2 + (p.2.2 - 5 / 8) ^ 2))) :=
      div_nonneg hb.1 (by positivity)
    linarith

/-! ### The coordinate across the loop -/

theorem OnLoop.along_eq_zero {p : ℝ × ℝ × ℝ} (h : OnLoop p) : along p = 0 := by
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, hε, rfl⟩
  · have hf := framing_lowPoint hs
    have hb := crossOffset_low (z := (lowPoint s).2.2) (by linarith [(lowPoint_height hs).2])
    simp only [framing, Prod.mk.injEq, and_true] at hf
    rw [along, hf.1, hf.2, hb]
    simp [lowPoint]
  · have hf := framing_highPoint hs
    have hb := crossOffset_high (z := (highPoint s).2.2) (by linarith [(highPoint_height hs).1])
    simp only [framing, Prod.mk.injEq, and_true] at hf
    rw [along, hf.1, hf.2, hb]
    simp [highPoint]
  · rcases hε with rfl | rfl
    · rw [along, upward_midPoint_one]
      simp only [midPoint]
      norm_num
    · rw [along, upward_midPoint_neg_one]
      simp only [midPoint]
      norm_num

theorem fderiv_along_framing {p : ℝ × ℝ × ℝ} (h : OnLoop p) :
    fderiv ℝ along p (framing p) = 1 := by
  refine fderiv_eq_of_line (contDiff_along.differentiable (by simp) p)
    ((hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_)
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, hε, rfl⟩
  · refine Filter.Eventually.of_forall fun t => ?_
    have hz := (lowPoint_height hs).2
    rw [framing_lowPoint hs]
    have hz' : (lowPoint s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))).2.2 = (lowPoint s).2.2 := by simp
    have hf := framing_eq_of_twistStep (p := lowPoint s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (Or.inl (by rw [hz']; exact twistStep_low (by linarith)))
    simp only [framing, Prod.mk.injEq, and_true] at hf
    simp only [along]
    rw [hf.1, hf.2, hz', crossOffset_low (by linarith),
      guard_eq (by norm_num) (by norm_num)]
    simp [lowPoint]
  · refine Filter.Eventually.of_forall fun t => ?_
    have hz := (highPoint_height hs).1
    rw [framing_highPoint hs]
    have hz' : (highPoint s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ))).2.2 = (highPoint s).2.2 := by simp
    have hf := framing_eq_of_twistStep (p := highPoint s + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))
      (Or.inr (by rw [hz']; exact twistStep_high (by linarith)))
    simp only [framing, Prod.mk.injEq, and_true] at hf
    simp only [along]
    rw [hf.1, hf.2, hz', crossOffset_high (by linarith),
      guard_eq (by norm_num) (by norm_num)]
    simp [highPoint]
  · have hn := sixteenth_le_normSq z
    set q := midPoint ε z with hq
    set u := upward q with hu
    have hu' : 2 * u - 1 = ε ∧ 1 / 4 ≤ framingX q ^ 2 + framingY q ^ 2 := by
      rcases hε with rfl | rfl
      · rw [hu, hq, upward_midPoint_one]
        refine ⟨by norm_num, ?_⟩
        simp only [framingX, framingY, upward_midPoint_one, one_mul, sub_add_cancel]
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * twistStep (midPoint 1 z).2.2)]
      · rw [hu, hq, upward_midPoint_neg_one]
        refine ⟨by norm_num, ?_⟩
        simp only [framingX, framingY, upward_midPoint_neg_one, zero_mul, zero_add]
        norm_num
    have hev : ∀ᶠ t : ℝ in 𝓝 0, upward (q + t • framing q) = u := by
      have hcont : Continuous fun t : ℝ =>
          ((q + t • framing q).1 - 1 / 2) * crossOffset z +
            ((q + t • framing q).2.1 - 1 / 2) * crossSide z := by fun_prop
      rcases hε with rfl | rfl
      · have h0 : (1 / 32 : ℝ) < ((q + (0 : ℝ) • framing q).1 - 1 / 2) * crossOffset z +
            ((q + (0 : ℝ) • framing q).2.1 - 1 / 2) * crossSide z := by
          simp only [hq, midPoint, zero_smul, add_zero]
          linarith
        filter_upwards [hcont.continuousAt.eventually_const_lt h0] with t ht
        rw [hu, hq, upward_midPoint_one]
        refine smoothStep_of_ge (by norm_num) ?_
        simpa [hq, midPoint, framing] using ht.le
      · have h0 : ((q + (0 : ℝ) • framing q).1 - 1 / 2) * crossOffset z +
            ((q + (0 : ℝ) • framing q).2.1 - 1 / 2) * crossSide z < -(1 / 32 : ℝ) := by
          simp only [hq, midPoint, zero_smul, add_zero]
          linarith
        filter_upwards [hcont.continuousAt.eventually_lt_const h0] with t ht
        rw [hu, hq, upward_midPoint_neg_one]
        refine smoothStep_of_le (by norm_num) ?_
        simpa [hq, midPoint, framing] using ht.le
    filter_upwards [hev] with t ht
    have hz : (q + t • framing q).2.2 = q.2.2 := by simp [framing]
    have hX : framingX (q + t • framing q) = framingX q := by
      rw [framingX, framingX, ht, hz]
    have hY : framingY (q + t • framing q) = framingY q := by
      rw [framingY, framingY, ht, hz]
    rw [along, hX, hY, ht, hu'.1, hz, guard_eq (by norm_num) hu'.2]
    have hden : (framingX q ^ 2 + framingY q ^ 2) ≠ 0 := by linarith [hu'.2]
    rw [div_eq_iff hden]
    simp only [hq, midPoint, framing, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero,
      add_zero, id_eq]
    ring

/-! ### The plane loop -/

theorem fderiv_flatX_horizontal (c : ℝ) (p v : ℝ × ℝ × ℝ) (hv : v.2.2 = 0) :
    fderiv ℝ (flatX c) p v = mulRe c p.2.2 * v.1 - mulIm c p.2.2 * v.2.1 := by
  refine fderiv_eq_of_line (differentiable_flatX c p) ?_
  have e : (fun t : ℝ => flatX c (p + t • v)) =
      fun t => flatX c p + t * (mulRe c p.2.2 * v.1 - mulIm c p.2.2 * v.2.1) := by
    funext t
    simp [flatX, hv]
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (flatX c p)

theorem fderiv_flatY_horizontal (c : ℝ) (p v : ℝ × ℝ × ℝ) (hv : v.2.2 = 0) :
    fderiv ℝ (flatY c) p v = mulRe c p.2.2 * v.2.1 + mulIm c p.2.2 * v.1 := by
  refine fderiv_eq_of_line (differentiable_flatY c p) ?_
  have e : (fun t : ℝ => flatY c (p + t • v)) =
      fun t => flatY c p + t * (mulRe c p.2.2 * v.2.1 + mulIm c p.2.2 * v.1) := by
    funext t
    simp [flatY, hv]
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (flatY c p)

theorem smoothStep_third_half_deriv : 0 < deriv (smoothStep (1 / 3) (2 / 3)) (1 / 2) :=
  deriv_smoothStep_pos (by norm_num) (by norm_num)

theorem fderiv_flatX_low {p v : ℝ × ℝ × ℝ} (hp : p.2.2 < 3 / 4) :
    fderiv ℝ (flatX 1) p v = -(v.2.1 / 2) := by
  refine fderiv_eq_of_line (differentiable_flatX 1 p) ?_
  have hline : HasDerivAt (fun t : ℝ => -((p.2.1 - 1 / 2) / 2) + t * -(v.2.1 / 2))
      (-(v.2.1 / 2)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (-(v.2.1 / 2))).const_add
      (-((p.2.1 - 1 / 2) / 2))
  refine hline.congr_of_eventuallyEq ?_
  have h0 : Continuous fun t : ℝ => (p + t • v).2.2 := by fun_prop
  filter_upwards [h0.continuousAt.eventually_lt_const (by simpa using hp)] with t ht
  simp only [flatX, mulRe_low 1 ht.le, mulIm_low 1 ht.le]
  simp
  ring

theorem fderiv_flatX_high {p v : ℝ × ℝ × ℝ} (hp : 31 / 36 < p.2.2) :
    fderiv ℝ (flatX 1) p v = v.2.1 / 2 := by
  refine fderiv_eq_of_line (differentiable_flatX 1 p) ?_
  have hline : HasDerivAt (fun t : ℝ => (p.2.1 - 1 / 2) / 2 + t * (v.2.1 / 2)) (v.2.1 / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v.2.1 / 2)).const_add ((p.2.1 - 1 / 2) / 2)
  refine hline.congr_of_eventuallyEq ?_
  have h0 : Continuous fun t : ℝ => (p + t • v).2.2 := by fun_prop
  filter_upwards [h0.continuousAt.eventually_const_lt (by simpa using hp)] with t ht
  simp only [flatX, mulRe_high 1 ht.le, mulIm_high 1 ht.le]
  simp
  ring

theorem width_mul_deriv_nonneg (s : ℝ) :
    0 ≤ (1 - 2 * smoothStep (1 / 3) (2 / 3) s) * deriv arcHeight s ∧
      (s ≠ 1 / 2 → 0 < (1 - 2 * smoothStep (1 / 3) (2 / 3) s) * deriv arcHeight s) := by
  rcases lt_trichotomy s (1 / 2) with h | h | h
  · have := mul_pos (show 0 < 1 - 2 * smoothStep (1 / 3) (2 / 3) s by
      linarith [smoothStep_third_lt_half h]) (deriv_arcHeight_pos h)
    exact ⟨this.le, fun _ => this⟩
  · exact ⟨by rw [h, deriv_arcHeight_half, mul_zero], fun h' => absurd h h'⟩
  · have := mul_pos_of_neg_of_neg (show 1 - 2 * smoothStep (1 / 3) (2 / 3) s < 0 by
      linarith [half_lt_smoothStep_third h]) (deriv_arcHeight_neg h)
    exact ⟨this.le, fun _ => this⟩

/-- The signed area swept about the point of height `5 / 8` of the axis by the plane loop. -/
def turning (p τ : ℝ × ℝ × ℝ) : ℝ :=
  flatX 1 p * τ.2.2 - (p.2.2 - 5 / 8) * fderiv ℝ (flatX 1) p τ

/-- **The plane loop turns positively.** -/
theorem IsDirection.turning_pos {p τ : ℝ × ℝ × ℝ} (h : IsDirection p τ) : 0 < turning p τ := by
  rcases h with ⟨s, hs, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩ |
    ⟨z, -, ε, hε, a, ha, rfl, rfl⟩
  · have hz := (lowPoint_height hs).2
    rw [turning, (flat_lowPoint hs).1, fderiv_flatX_low (by linarith)]
    have hS := deriv_smoothStep_nonneg (show (1 : ℝ) / 3 < 2 / 3 by norm_num) s
    obtain ⟨h1, h2⟩ := width_mul_deriv_nonneg s
    rcases eq_or_ne s (1 / 2) with rfl | hne
    · have := mul_pos ha smoothStep_third_half_deriv
      rw [deriv_arcHeight_half]
      simp only [mul_zero, zero_div, zero_sub]
      nlinarith
    · have := mul_pos ha (h2 hne)
      have := mul_nonneg ha.le hS
      nlinarith
  · have hz := (highPoint_height hs).1
    rw [turning, (flat_highPoint hs).1, fderiv_flatX_high (by linarith)]
    have hS := deriv_smoothStep_nonneg (show (1 : ℝ) / 3 < 2 / 3 by norm_num) s
    obtain ⟨h1, h2⟩ := width_mul_deriv_nonneg s
    rcases eq_or_ne s (1 / 2) with rfl | hne
    · have := mul_pos ha smoothStep_third_half_deriv
      rw [deriv_arcHeight_half]
      simp only [mul_zero, zero_div, neg_zero, zero_sub]
      nlinarith
    · have := mul_pos ha (h2 hne)
      have := mul_nonneg ha.le hS
      nlinarith
  · have e : a • (deriv crossOffset z, deriv crossSide z, ε) =
        (a * ε) • (ε * deriv crossOffset z, ε * deriv crossSide z, (1 : ℝ)) := by
      have h2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
      simp only [Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
      refine ⟨?_, ?_, by ring⟩
      · linear_combination -(a * deriv crossOffset z) * h2
      · linear_combination -(a * deriv crossSide z) * h2
    have hd : fderiv ℝ (flatX 1) (midPoint ε z)
        (ε * deriv crossOffset z, ε * deriv crossSide z, (1 : ℝ)) = 0 := by
      rw [← (hasDerivAt_midPoint ε z).deriv,
        ← fderiv_comp_deriv z (differentiable_flatX 1 _) (hasDerivAt_midPoint ε z).differentiableAt,
        show flatX 1 ∘ midPoint ε = fun _ => ε / 8 from funext fun w => (flat_midPoint ε w).1,
        deriv_const]
    rw [turning, e, map_smul, hd, (flat_midPoint ε z).1]
    rcases hε with rfl | rfl <;> simp <;> linarith

/-- At a horizontal direction the point is on the axis, the direction is horizontal along the
second axis and the new horizontal framing is the multiplier. -/
theorem IsDirection.of_height_eq_zero {p τ : ℝ × ℝ × ℝ} (h : IsDirection p τ) (h0 : τ.2.2 = 0) :
    τ.1 = 0 ∧ τ.2.1 ≠ 0 ∧ mulRe 1 p.2.2 = 0 ∧
      ∀ c, horizontalX c p = mulRe c p.2.2 ∧ horizontalY c p = mulIm c p.2.2 := by
  rcases h with ⟨s, hs, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩ |
    ⟨z, -, ε, hε, a, ha, rfl, rfl⟩
  · have hz := (lowPoint_height hs).2
    have hs' : s = 1 / 2 := by
      by_contra hne
      have := (width_mul_deriv_nonneg s).2 hne
      have h1 : deriv arcHeight s = 0 := by
        simpa [ha.ne'] using h0
      rw [h1, mul_zero] at this
      exact lt_irrefl _ this
    subst hs'
    refine ⟨rfl, ?_, by rw [mulRe_low 1 (by linarith)]; norm_num, fun c => ?_⟩
    · have := mul_pos ha smoothStep_third_half_deriv
      simp only
      linarith
    · have e1 : crossStep (lowPoint (1 / 2)).2.2 = 0 := crossStep_low (by linarith)
      have e2 : twistStep (lowPoint (1 / 2)).2.2 = 0 := twistStep_low (by linarith)
      rw [mulRe_low c (by linarith), mulIm_low c (by linarith)]
      simp only [horizontalX, horizontalY, upX, upY, upTwist, downX, downY, turnAngle, e1, e2]
      simp
  · have hz := (highPoint_height hs).1
    have hs' : s = 1 / 2 := by
      by_contra hne
      have := (width_mul_deriv_nonneg s).2 hne
      have h1 : deriv arcHeight s = 0 := by
        simpa [ha.ne'] using h0
      rw [h1, mul_zero] at this
      exact lt_irrefl _ this
    subst hs'
    refine ⟨rfl, ?_, by rw [mulRe_high 1 (by linarith)]; norm_num, fun c => ?_⟩
    · have := mul_pos ha smoothStep_third_half_deriv
      simp only
      linarith
    · have e1 : crossStep (highPoint (1 / 2)).2.2 = 1 := crossStep_high (by linarith)
      have e2 : twistStep (highPoint (1 / 2)).2.2 = 1 := twistStep_high (by linarith)
      rw [mulRe_high c (by linarith), mulIm_high c (by linarith)]
      simp only [horizontalX, horizontalY, upX, upY, upTwist, downX, downY, turnAngle, e1, e2]
      simp
      ring
  · rcases hε with rfl | rfl <;> simp [ha.ne'] at h0

theorem crossStep_mem (z : ℝ) : crossStep z ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩

theorem sin_pi_mul_nonneg {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ Real.sin (Real.pi * x) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
    (mul_le_of_le_one_right Real.pi_pos.le hx.2)

theorem down_sq_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 < downX c z ^ 2 + downY c z ^ 2 := by
  rcases hc.2.eq_or_lt with rfl | h
  · have := Real.sin_sq_add_cos_sq (Real.pi * crossStep z)
    simp only [downX, downY]
    nlinarith
  · have := mul_nonneg hc.1 (sin_pi_mul_nonneg (crossStep_mem z))
    have h' : 0 < downX c z := by rw [downX]; linarith
    positivity

theorem up_sq_pos {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (z : ℝ) :
    0 < upX c z ^ 2 + upY c z ^ 2 := by
  have h1 := down_sq_pos hc z
  have hcs := Real.sin_sq_add_cos_sq (turnAngle c z)
  have hφ := Real.sin_sq_add_cos_sq (2 * Real.pi * twistStep z)
  have h2 : 0 < Real.cos (2 * Real.pi * twistStep z) ^ 2 +
      ((1 + c) / 2 * Real.sin (2 * Real.pi * twistStep z)) ^ 2 := by
    have hk : 1 / 4 ≤ ((1 + c) / 2) ^ 2 := by nlinarith [hc.1]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg (Real.sin (2 * Real.pi * twistStep z)))]
  have e : upX c z ^ 2 + upY c z ^ 2 = (downX c z ^ 2 + downY c z ^ 2) *
      (Real.cos (2 * Real.pi * twistStep z) ^ 2 +
        ((1 + c) / 2 * Real.sin (2 * Real.pi * twistStep z)) ^ 2) := by
    simp only [upX, upY, upTwist]
    linear_combination ((downX c z ^ 2 + downY c z ^ 2) *
      (Real.cos (2 * Real.pi * twistStep z) ^ 2 +
        ((1 + c) / 2 * Real.sin (2 * Real.pi * twistStep z)) ^ 2)) * hcs
  rw [e]
  positivity

theorem OnLoop.horizontal_ne_zero {p : ℝ × ℝ × ℝ} (h : OnLoop p) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) : 0 < horizontalX c p ^ 2 + horizontalY c p ^ 2 := by
  have hd := down_sq_pos hc p.2.2
  rcases h with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩ | ⟨z, -, ε, hε, rfl⟩
  · have hz := (lowPoint_height hs).2
    have e1 : crossStep (lowPoint s).2.2 = 0 := crossStep_low (by linarith)
    have e2 : twistStep (lowPoint s).2.2 = 0 := twistStep_low (by linarith)
    simpa [horizontalX, horizontalY, upX, upY, upTwist, downX, downY, turnAngle, e1, e2] using hd
  · have hz := (highPoint_height hs).1
    have e1 : crossStep (highPoint s).2.2 = 1 := crossStep_high (by linarith)
    have e2 : twistStep (highPoint s).2.2 = 1 := twistStep_high (by linarith)
    simpa [horizontalX, horizontalY, upX, upY, upTwist, downX, downY, turnAngle, e1, e2] using hd
  · rcases hε with rfl | rfl
    · simp only [horizontalX, horizontalY, upward_midPoint_one, one_mul, add_sub_cancel]
      exact up_sq_pos hc z
    · simpa [horizontalX, horizontalY, upward_midPoint_neg_one] using hd

theorem upX_one (z : ℝ) : upX 1 z = -(Real.sin (Real.pi * twistStep z) / 2) := by
  have e : -(Real.pi * twistStep z) =
      (Real.pi * crossStep z - 2 * Real.pi * twistStep z) - turnAngle 1 z := by
    simp only [turnAngle]
    ring
  rw [← neg_div, ← Real.sin_neg, e, Real.sin_sub, Real.sin_sub, Real.cos_sub]
  simp only [upX, upTwist, downX, downY]
  ring

theorem IsDirection.horizontalX_mul_nonpos {p τ : ℝ × ℝ × ℝ} (h : IsDirection p τ) :
    horizontalX 1 p * τ.2.2 ≤ 0 := by
  rcases h with ⟨s, hs, a, ha, rfl, rfl⟩ | ⟨s, hs, a, ha, rfl, rfl⟩ |
    ⟨z, -, ε, hε, a, ha, rfl, rfl⟩
  · have hz := (lowPoint_height hs).2
    have e1 : crossStep (lowPoint s).2.2 = 0 := crossStep_low (by linarith)
    have e2 : twistStep (lowPoint s).2.2 = 0 := twistStep_low (by linarith)
    simp [horizontalX, upX, upTwist, downX, downY, turnAngle, e1, e2]
  · have hz := (highPoint_height hs).1
    have e1 : crossStep (highPoint s).2.2 = 1 := crossStep_high (by linarith)
    have e2 : twistStep (highPoint s).2.2 = 1 := twistStep_high (by linarith)
    simp [horizontalX, upX, upTwist, downX, downY, turnAngle, e1, e2]
  · rcases hε with rfl | rfl
    · have : 0 ≤ Real.sin (Real.pi * twistStep z) :=
        sin_pi_mul_nonneg ⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩
      rw [horizontalX, upward_midPoint_one, one_mul, add_sub_cancel,
        show (midPoint 1 z).2.2 = z from rfl, upX_one]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one]
      nlinarith
    · have : 0 ≤ Real.sin (Real.pi * crossStep z) := sin_pi_mul_nonneg (crossStep_mem z)
      rw [horizontalX, upward_midPoint_neg_one]
      simp only [zero_mul, add_zero, downX, midPoint, Prod.smul_mk, smul_eq_mul]
      nlinarith

/-! ### The moved direction -/

theorem fderiv_target_apply (c b a : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (target c b a) p v =
      tilt a (fderiv ℝ (fun q => radial c b q * flatX c q) p v, fderiv ℝ (flatY c) p v,
        fderiv ℝ (fun q => radial c b q * (q.2.2 - 5 / 8)) p v) := by
  refine fderiv_eq_of_line ((contDiff_target c b a).differentiable (by simp) p) ?_
  have hl : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have hp : p = p + (0 : ℝ) • v := by simp
  have hF : ∀ F : ℝ × ℝ × ℝ → ℝ, DifferentiableAt ℝ F p →
      HasDerivAt (fun t : ℝ => F (p + t • v)) (fderiv ℝ F p v) 0 := fun F hF =>
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hF.hasFDerivAt hl hp
  have hX := hF _ (((differentiable_radial c b).mul (differentiable_flatX c)) p)
  have hY := hF _ (differentiable_flatY c p)
  have hZ := hF (fun q => radial c b q * (q.2.2 - 5 / 8))
    (((differentiable_radial c b).mul (differentiable_snd.snd.sub_const (5 / 8 : ℝ))) p)
  exact (hX.prodMk (((hY.const_mul _).add (hZ.const_mul _)).prodMk
    ((hY.const_mul _).add (hZ.const_mul _)))).const_add _

theorem fderiv_height_sub (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ × ℝ => q.2.2 - 5 / 8) p v = v.2.2 := by
  refine fderiv_eq_of_line (by fun_prop) ?_
  have e : (fun t : ℝ => (p + t • v).2.2 - 5 / 8) = fun t => (p.2.2 - 5 / 8) + t * v.2.2 := by
    funext t
    simp
    ring
  rw [e]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add (p.2.2 - 5 / 8)

theorem fderiv_radial_mul (c b : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun q => radial c b q * flatX c q) p v =
        radial c b p * fderiv ℝ (flatX c) p v + flatX c p * fderiv ℝ (radial c b) p v ∧
      fderiv ℝ (fun q => radial c b q * (q.2.2 - 5 / 8)) p v =
        radial c b p * v.2.2 + (p.2.2 - 5 / 8) * fderiv ℝ (radial c b) p v := by
  constructor
  · rw [fderiv_fun_mul (differentiable_radial c b p) (differentiable_flatX c p)]
    simp
  · rw [fderiv_fun_mul (differentiable_radial c b p) (by fun_prop)]
    simp [fderiv_height_sub]

theorem fderiv_radial_zero (c : ℝ) (p v : ℝ × ℝ × ℝ) : fderiv ℝ (radial c 0) p v = 0 := by
  rw [show radial c 0 = fun _ => (1 : ℝ) from funext (radial_zero c)]
  simp

/-- **The moved direction and the new framing are independent**, in the three stages. -/
theorem independent {p τ : ℝ × ℝ × ℝ} (h : IsDirection p τ) {c e f b a : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) (he : e ∈ Icc (0 : ℝ) 1) (hf : f ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (hY : fderiv ℝ (flatY 1) p τ = 0)
    (hst : e = 0 ∧ f = 0 ∧ b = 0 ∧ a = 0 ∨ c = 1 ∧ (f = 0 ∨ e = 1) ∧ b = 0 ∧ a = 0 ∨
      c = 1 ∧ e = 1 ∧ f = 1) {x y : ℝ}
    (h0 : x • fderiv ℝ (target c b a) p τ + y • newFraming c e f a p = 0) : x = 0 ∧ y = 0 := by
  have hΘ := h.turning_pos
  rw [fderiv_target_apply, newFraming, ← tilt_add_smul] at h0
  have h1 := eq_zero_of_tilt_eq_zero h0
  rw [(fderiv_radial_mul c b p τ).1, (fderiv_radial_mul c b p τ).2] at h1
  simp only [planeFraming, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at h1
  obtain ⟨hX, hY', hZ⟩ := h1
  rcases hst with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, hef, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp only [radial_zero, fderiv_radial_zero, one_mul, mul_zero, add_zero, sub_zero, zero_mul]
      at hX hY' hZ
    have hT := h.onLoop.horizontal_ne_zero hc
    rcases eq_or_ne τ.2.2 0 with hτ | hτ
    · obtain ⟨h2, h3, -, h5⟩ := h.of_height_eq_zero hτ
      rw [fderiv_flatX_horizontal c p τ hτ, h2, (h5 c).1] at hX
      rw [fderiv_flatY_horizontal c p τ hτ, h2, (h5 c).2] at hY'
      have hpos := mul_sq_pos hc p.2.2
      have hx : x * τ.2.1 * (mulRe c p.2.2 ^ 2 + mulIm c p.2.2 ^ 2) = 0 := by
        linear_combination mulRe c p.2.2 * hY' - mulIm c p.2.2 * hX
      have hx0 : x = 0 := by
        rcases mul_eq_zero.1 hx with h6 | h6
        · exact (mul_eq_zero.1 h6).resolve_right h3
        · exact absurd h6 hpos.ne'
      refine ⟨hx0, ?_⟩
      rw [(h5 c).1, (h5 c).2] at hT
      by_contra hy
      rw [hx0] at hX hY'
      have ha : mulRe c p.2.2 = 0 := mul_left_cancel₀ hy (by linarith)
      have hb' : mulIm c p.2.2 = 0 := mul_left_cancel₀ hy (by linarith)
      rw [ha, hb'] at hT
      norm_num at hT
    · have hx0 : x = 0 := by
        rcases mul_eq_zero.1 (show x * τ.2.2 = 0 by linarith) with h6 | h6
        · exact h6
        · exact absurd h6 hτ
      refine ⟨hx0, ?_⟩
      by_contra hy
      rw [hx0] at hX hY'
      have ha : horizontalX c p = 0 := mul_left_cancel₀ hy (by linarith)
      have hb' : horizontalY c p = 0 := mul_left_cancel₀ hy (by linarith)
      rw [ha, hb'] at hT
      norm_num at hT
  · simp only [radial_zero, fderiv_radial_zero, one_mul, mul_zero, add_zero, hY] at hX hY' hZ
    have hy : y = 0 := by
      by_contra hy
      have hY0 : (1 - f) * ((1 - e) * horizontalY 1 p) + f * -1 = 0 :=
        mul_left_cancel₀ hy (by linarith)
      have hf0 : f = 0 := by
        rcases hef with h6 | h6
        · exact h6
        · rw [h6] at hY0
          linarith
      subst hf0
      have key : (1 - e) * (horizontalX 1 p * τ.2.2) = e * turning p τ := by
        refine mul_left_cancel₀ hy ?_
        rw [turning]
        linear_combination τ.2.2 * hX - fderiv ℝ (flatX 1) p τ * hZ
      have hn : (1 - e) * (horizontalX 1 p * τ.2.2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith [he.2]) h.horizontalX_mul_nonpos
      have he0 : e = 0 := le_antisymm (by nlinarith) he.1
      subst he0
      have hT := h.onLoop.horizontal_ne_zero (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
      have hy0 : horizontalY 1 p = 0 := by linarith
      have hzero : horizontalX 1 p * τ.2.2 = 0 := by linarith
      rcases mul_eq_zero.1 hzero with h6 | h6
      · rw [h6, hy0] at hT
        norm_num at hT
      · obtain ⟨-, -, h4, h5⟩ := h.of_height_eq_zero h6
        rw [(h5 1).1, h4, hy0] at hT
        norm_num at hT
    refine ⟨?_, hy⟩
    rw [hy] at hX hZ
    have hx : x * turning p τ = 0 := by
      rw [turning]
      linear_combination flatX 1 p * hZ - (p.2.2 - 5 / 8) * hX
    exact (mul_eq_zero.1 hx).resolve_right hΘ.ne'
  · rw [hY] at hY'
    have hy : y = 0 := by linarith
    refine ⟨?_, hy⟩
    rw [hy] at hX hZ
    have hk := radial_pos 1 hb p
    have hx : x * (radial 1 b p * turning p τ) = 0 := by
      rw [turning]
      linear_combination flatX 1 p * hZ - (p.2.2 - 5 / 8) * hX
    exact (mul_eq_zero.1 hx).resolve_right (mul_pos hk hΘ).ne'

/-- On the round stage the moved point runs counterclockwise on the circle of radius `1 / 4`. -/
theorem exists_round_speed {p τ : ℝ × ℝ × ℝ} (h : IsDirection p τ) {s : ℝ}
    (hY : fderiv ℝ (flatY 1) p τ = 0) (hs : target 1 1 1 p = roundStrand s) :
    ∃ w > (0 : ℝ), fderiv ℝ (target 1 1 1) p τ = w • deriv roundStrand s := by
  set A := fun q => radial 1 1 q * flatX 1 q with hA
  set B := fun q : ℝ × ℝ × ℝ => radial 1 1 q * (q.2.2 - 5 / 8) with hB
  have hdA : DifferentiableAt ℝ A p := ((differentiable_radial 1 1).mul (differentiable_flatX 1)) p
  have hdB : DifferentiableAt ℝ B p :=
    ((differentiable_radial 1 1).mul (differentiable_snd.snd.sub_const (5 / 8 : ℝ))) p
  have hev : (fun q => A q * A q + B q * B q) =ᶠ[𝓝 p] fun _ => (1 / 16 : ℝ) := by
    have hr : Continuous fun q : ℝ × ℝ × ℝ => flatX 1 q ^ 2 + (q.2.2 - 5 / 8) ^ 2 := by
      have := (differentiable_flatX 1).continuous
      fun_prop
    filter_upwards [hr.continuousAt.eventually_const_lt
      (show (1 / 128 : ℝ) < flatX 1 p ^ 2 + (p.2.2 - 5 / 8) ^ 2 by
        linarith [h.onLoop.le_radius_sq])] with q hq
    have hpos : 0 < flatX 1 q ^ 2 + (q.2.2 - 5 / 8) ^ 2 := by linarith
    simp only [hA, hB, radial, sub_self, zero_add, guard_eq (by norm_num) hq.le]
    have hsq := Real.mul_self_sqrt hpos.le
    have hne := (Real.sqrt_pos.2 hpos).ne'
    set R := Real.sqrt (flatX 1 q ^ 2 + (q.2.2 - 5 / 8) ^ 2)
    calc 1 / (4 * R) * flatX 1 q * (1 / (4 * R) * flatX 1 q) +
          1 / (4 * R) * (q.2.2 - 5 / 8) * (1 / (4 * R) * (q.2.2 - 5 / 8))
        = (flatX 1 q ^ 2 + (q.2.2 - 5 / 8) ^ 2) / (16 * (R * R)) := by ring
      _ = 1 / 16 := by
        rw [hsq, div_mul_eq_div_div_swap, div_self hpos.ne']
  have hperp : A p * fderiv ℝ A p τ + B p * fderiv ℝ B p τ = 0 := by
    have h2 := congrArg (fun L => L τ) (hev.fderiv_eq (𝕜 := ℝ))
    simp only [fderiv_fun_add (hdA.fun_mul hdA) (hdB.fun_mul hdB), fderiv_fun_mul hdA hdA,
      fderiv_fun_mul hdB hdB, fderiv_fun_const] at h2
    simp at h2
    linarith
  have hw : A p * fderiv ℝ B p τ - B p * fderiv ℝ A p τ =
      radial 1 1 p * radial 1 1 p * turning p τ := by
    rw [hA, hB, (fderiv_radial_mul 1 1 p τ).1, (fderiv_radial_mul 1 1 p τ).2, turning]
    ring
  have hcs : A p = Real.cos (2 * Real.pi * s) / 4 ∧ B p = Real.sin (2 * Real.pi * s) / 4 := by
    simp only [target, tilt, roundStrand, Prod.mk_add_mk, Prod.mk.injEq] at hs
    norm_num at hs
    obtain ⟨h3, h4, -⟩ := hs
    exact ⟨by simp only [hA]; linarith, by simp only [hB]; linarith⟩
  have hpi := Real.pi_pos
  refine ⟨8 * (radial 1 1 p * radial 1 1 p * turning p τ) / Real.pi, ?_, ?_⟩
  · have := h.turning_pos
    have := radial_pos 1 (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp) p
    positivity
  · rw [fderiv_target_apply, hY, deriv_roundStrand, ← hw]
    show tilt 1 (fderiv ℝ A p τ, 0, fderiv ℝ B p τ) = _
    generalize fderiv ℝ A p τ = dA at hperp ⊢
    generalize fderiv ℝ B p τ = dB at hperp ⊢
    simp only [tilt, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq, mul_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, one_mul, zero_mul, zero_add, add_zero, mul_zero]
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * s)
    rw [hcs.1, hcs.2] at hperp ⊢
    refine ⟨?_, ?_, trivial⟩
    · field_simp
      linear_combination (32 * Real.cos (2 * Real.pi * s)) * hperp - 8 * dA * h1
    · field_simp
      linear_combination (32 * Real.sin (2 * Real.pi * s)) * hperp - 8 * dB * h1

end RibbonDiagramB.UnknotLoop

end

import Canon.Models.PantsTrace.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Order.Monotone.Union

open Set Function Real PlaneCircles
open scoped ContDiff Topology

noncomputable section

local notation "E2" => EuclideanSpace ℝ (Fin 2)

namespace PantsTrace

/-- A point of the plane from its coordinates. -/
theorem pt_coords (w : E2) : pt (w 0) (w 1) = w := by
  ext i
  fin_cases i
  · exact pt_zero _ _
  · exact pt_one _ _

/-- The negative of `pt x y`. -/
theorem neg_pt (x y : ℝ) : -pt x y = pt (-x) (-y) := by
  simp only [pt, neg_add, neg_smul]

/-- Two points `pt` agree when their coordinates do. -/
theorem pt_congr {x y x' y' : ℝ} (hx : x = x') (hy : y = y') : pt x y = pt x' y' := by
  rw [hx, hy]

/-- `sqAmb` as a point `pt`. -/
theorem sqAmb_eq (c : ℝ) (q : E2) :
    sqAmb c q = pt (c + (q 0 - 3) ^ 2 - q 1 ^ 2) (2 * ((q 0 - 3) * q 1)) := rfl

/-- The first coordinate of `circPt θ`. -/
theorem circPt_zero (θ : ℝ) : circPt θ 0 = 3 + cos θ := pt_zero _ _

/-- The second coordinate of `circPt θ`. -/
theorem circPt_one (θ : ℝ) : circPt θ 1 = sin θ := pt_one _ _

/-- `cos (1/2)` is positive. -/
theorem cos_half_pos : 0 < cos (1 / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩

/-- `cos (1/2) < 1`. -/
theorem cos_half_lt_one : cos (1 / 2) < 1 := by
  have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0 : ℝ)) (by linarith [pi_gt_three])
    (by norm_num : (0 : ℝ) < 1 / 2)
  rwa [cos_zero] at h

/-- The half-width `a - cos 1` of the band is positive. -/
theorem band_pos : 0 < a - cos 1 := by
  have := cos_one_le; norm_num [a]; linarith

/-- `cos 1 < 5/6`, i.e. `a cos 1 < 1`. -/
theorem a_cos_one_lt : a * cos 1 < 1 := by
  have := cos_one_le; norm_num [a]; linarith

/-- On `[-1/2, 1/2]` the top edge is the bottom band edge `(2θ (a - cos 1), -sin 1)`. -/
theorem cylTopAmb_band {θ : ℝ} (h : θ ∈ Icc (-(1 / 2)) (1 / 2)) :
    cylTopAmb (circPt θ) = pt (2 * θ * (a - cos 1)) (-sin 1) := by
  have hpi := pi_gt_three
  have hc : cos (1 / 2) ≤ circPt θ 0 - 3 := by
    rw [circPt_zero, add_sub_cancel_left, ← cos_abs θ]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) (abs_le.2 ⟨h.1, h.2⟩)
  have ha : arcsin (circPt θ 1) = θ := by
    rw [circPt_one]; exact arcsin_sin (by linarith [h.1]) (by linarith [h.2])
  rw [cylTopAmb, if_pos hc, ha, coreAmb]

/-- On `[1/2, π - 1/2]` the top edge is the right hole circle `cP - e^{2iθ}`. -/
theorem cylTopAmb_hole {θ : ℝ} (h : θ ∈ Icc (1 / 2) (π - 1 / 2)) :
    cylTopAmb (circPt θ) = pt (a - cos (2 * θ)) (-sin (2 * θ)) := by
  have hpi := pi_gt_three
  have hch := cos_half_pos
  rcases eq_or_lt_of_le h.1 with h1 | h1
  · subst h1
    have hc : cos (1 / 2) ≤ circPt (1 / 2) 0 - 3 := by rw [circPt_zero, add_sub_cancel_left]
    rw [cylTopAmb, if_pos hc, circPt_one, arcsin_sin (by linarith) (by linarith), coreAmb]
    exact pt_congr (by norm_num) (by norm_num)
  rcases eq_or_lt_of_le h.2 with h2 | h2
  · subst h2
    have hc : ¬ cos (1 / 2) ≤ circPt (π - 1 / 2) 0 - 3 := by
      rw [circPt_zero, add_sub_cancel_left, cos_pi_sub]; linarith
    have hc' : circPt (π - 1 / 2) 0 - 3 ≤ -cos (1 / 2) := by
      rw [circPt_zero, add_sub_cancel_left, cos_pi_sub]
    rw [cylTopAmb, if_neg hc, if_pos hc', circPt_one, sin_pi_sub,
      arcsin_sin (by linarith) (by linarith), coreAmb]
    refine pt_congr ?_ ?_
    · rw [show 2 * (π - 1 / 2) = -1 + 2 * π by ring, cos_add_two_pi, cos_neg]; ring
    · rw [show 2 * (π - 1 / 2) = -1 + 2 * π by ring, sin_add_two_pi, sin_neg, neg_neg]
  have hlt : cos θ < cos (1 / 2) :=
    cos_lt_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h1
  have hgt : cos (π - 1 / 2) < cos θ :=
    cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) h2
  rw [cos_pi_sub] at hgt
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [cylTopAmb, if_neg (by rw [circPt_zero, add_sub_cancel_left]; linarith),
    if_neg (by rw [circPt_zero, add_sub_cancel_left]; linarith),
    if_pos (by rw [circPt_one]; exact hs), inclOutAmb, sqAmb_eq, pt_zero, circPt_zero,
    circPt_one, add_sub_cancel_left, if_pos (by nlinarith [sin_sq_add_cos_sq θ]), pt_one,
    cos_two_mul, sin_two_mul]
  exact pt_congr (by nlinarith [sin_sq_add_cos_sq θ]) (by ring)

/-- `inclOutAmb` on the first circle's side `x < 9/2`. -/
theorem inclOutAmb_of_lt {x y : ℝ} (h : x < 9 / 2) : inclOutAmb (pt x y) = pt (a + 3 - x) (-y) := by
  rw [inclOutAmb, pt_zero, pt_one, if_pos h]

/-- `inclOutAmb` on the second circle's side `x ≥ 9/2`. -/
theorem inclOutAmb_of_ge {x y : ℝ} (h : 9 / 2 ≤ x) : inclOutAmb (pt x y) = pt (x - 6 - a) y := by
  rw [inclOutAmb, pt_zero, pt_one, if_neg (not_lt.2 h)]

/-- `z ↦ c + z²` at `z = e^{iθ}`. -/
theorem sqAmb_circPt (c θ : ℝ) : sqAmb c (circPt θ) = pt (c + cos (2 * θ)) (sin (2 * θ)) := by
  rw [sqAmb_eq, circPt_zero, circPt_one, add_sub_cancel_left, cos_two_mul, sin_two_mul]
  exact pt_congr (by linear_combination (-1 : ℝ) * sin_sq_add_cos_sq θ) (by ring)

/-- The top edge is odd under the half turn `θ ↦ θ + π`. -/
theorem cylTopAmb_add_pi (θ : ℝ) : cylTopAmb (circPt (θ + π)) = -cylTopAmb (circPt θ) := by
  have hch := cos_half_pos
  have e0 : circPt (θ + π) 0 - 3 = -(circPt θ 0 - 3) := by
    rw [circPt_zero, circPt_zero, cos_add_pi]; ring
  have e1 : circPt (θ + π) 1 = -circPt θ 1 := by rw [circPt_one, circPt_one, sin_add_pi]
  by_cases hA : cos (1 / 2) ≤ circPt θ 0 - 3
  · rw [cylTopAmb, cylTopAmb, if_pos hA, if_neg (by rw [e0]; linarith),
      if_pos (by rw [e0]; linarith), e1, arcsin_neg, coreAmb, coreAmb, neg_pt, cos_neg, sin_neg]
    exact pt_congr (by ring) rfl
  by_cases hB : circPt θ 0 - 3 ≤ -cos (1 / 2)
  · rw [cylTopAmb, cylTopAmb, if_neg hA, if_pos hB, if_pos (by rw [e0]; linarith), e1,
      arcsin_neg, coreAmb, coreAmb, neg_pt, cos_neg, sin_neg]
    exact pt_congr (by ring) (by ring)
  rw [cylTopAmb, cylTopAmb, if_neg hA, if_neg hB, if_neg (by rw [e0]; linarith),
    if_neg (by rw [e0]; linarith), e1]
  rw [circPt_zero, add_sub_cancel_left] at hA hB
  have hs : sin θ ≠ 0 := by
    intro h0
    have := sin_sq_add_cos_sq θ
    rw [h0] at this
    nlinarith [cos_half_lt_one]
  have c2 : cos (2 * (θ + π)) = cos (2 * θ) := by
    rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring, cos_add_two_pi]
  have s2 : sin (2 * (θ + π)) = sin (2 * θ) := by
    rw [show 2 * (θ + π) = 2 * θ + 2 * π by ring, sin_add_two_pi]
  have hc := cos_le_one (2 * θ)
  have hc' := neg_one_le_cos (2 * θ)
  rw [circPt_one]
  rcases hs.lt_or_gt with hs | hs
  · rw [if_pos (by linarith), if_neg (by linarith), sqAmb_circPt, sqAmb_circPt, c2, s2,
      inclOutAmb_of_lt (by linarith), inclOutAmb_of_ge (by linarith), neg_pt]
    exact pt_congr (by ring) (by ring)
  · rw [if_neg (by linarith), if_pos (by linarith), sqAmb_circPt, sqAmb_circPt, c2, s2,
      inclOutAmb_of_ge (by linarith), inclOutAmb_of_lt (by linarith), neg_pt]
    exact pt_congr (by ring) (by ring)

/-- The complex number `(w₀ + i w₁) e^{-iα}`: `w` turned back by `α`. -/
def polarU (α : ℝ) (w : E2) : ℂ := ⟨w 0, w 1⟩ * Complex.exp (-(α : ℂ) * Complex.I)

/-- The real part of `polarU`. -/
theorem polarU_re (α : ℝ) (w : E2) : (polarU α w).re = w 0 * cos α + w 1 * sin α := by
  rw [polarU, Complex.mul_re, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
  ring

/-- The imaginary part of `polarU`. -/
theorem polarU_im (α : ℝ) (w : E2) : (polarU α w).im = w 1 * cos α - w 0 * sin α := by
  rw [polarU, Complex.mul_im, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg]
  ring

/-- The polar angle of `w`, lifted to `(α - π, α + π]`. -/
def polarAng (α : ℝ) (w : E2) : ℝ := α + Complex.arg (polarU α w)

/-- `ψK` is the polar angle of the top edge lifted about `θ - π/2`. -/
theorem ψK_eq (θ : ℝ) : ψK θ = polarAng (θ - π / 2) (cylTopAmb (circPt θ)) := rfl

/-- Polar coordinates: `w = ‖w‖ (cos φ, sin φ)` for `φ = polarAng α w`. -/
theorem polarAng_coords (α : ℝ) (w : E2) :
    w 0 = ‖w‖ * cos (polarAng α w) ∧ w 1 = ‖w‖ * sin (polarAng α w) := by
  have hre := Complex.norm_mul_cos_arg (polarU α w)
  have him := Complex.norm_mul_sin_arg (polarU α w)
  rw [polarU_re] at hre
  rw [polarU_im] at him
  have hα := sin_sq_add_cos_sq α
  have h0 : w 0 = ‖polarU α w‖ * cos (polarAng α w) := by
    rw [polarAng, cos_add]
    linear_combination (-cos α) * hre + sin α * him - w 0 * hα
  have h1 : w 1 = ‖polarU α w‖ * sin (polarAng α w) := by
    rw [polarAng, sin_add]
    linear_combination (-sin α) * hre - cos α * him - w 1 * hα
  have hn : ‖w‖ ^ 2 = ‖polarU α w‖ ^ 2 := by
    rw [norm_sq_coords, h0, h1]
    linear_combination ‖polarU α w‖ ^ 2 * sin_sq_add_cos_sq (polarAng α w)
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hn]
  exact ⟨h0, h1⟩

/-- The polar angle is `β` when `w = r (cos β, sin β)`, `r > 0`, `β - α ∈ (-π, π]`. -/
theorem polarAng_eq {α β r : ℝ} {w : E2} (hr : 0 < r) (h0 : w 0 = r * cos β)
    (h1 : w 1 = r * sin β) (hβ : β - α ∈ Ioc (-π) π) : polarAng α w = β := by
  have hu : polarU α w = r * (Complex.cos ↑(β - α) + Complex.sin ↑(β - α) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · rw [polarU_re, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re,
        Complex.re_ofReal_mul, Complex.I_re, h0, h1, cos_sub]
      ring
    · rw [polarU_im, Complex.im_ofReal_mul, Complex.add_im, Complex.ofReal_im,
        Complex.im_ofReal_mul, Complex.I_im, h0, h1, sin_sub]
      ring
  rw [polarAng, hu, Complex.arg_mul_cos_add_sin_mul_I hr hβ]
  ring

/-- The polar angle of `-w` about `α + π` is that of `w` about `α`, plus `π`. -/
theorem polarAng_add_pi (α : ℝ) (w : E2) : polarAng (α + π) (-w) = polarAng α w + π := by
  have hu : polarU (α + π) (-w) = polarU α w := by
    apply Complex.ext
    · rw [polarU_re, polarU_re, PiLp.neg_apply, PiLp.neg_apply, cos_add_pi, sin_add_pi]; ring
    · rw [polarU_im, polarU_im, PiLp.neg_apply, PiLp.neg_apply, cos_add_pi, sin_add_pi]; ring
  rw [polarAng, polarAng, hu]
  ring

/-- `ψK (θ + π) = ψK θ + π`: the top edge is odd under the half turn. -/
theorem ψK_add_pi (θ : ℝ) : ψK (θ + π) = ψK θ + π := by
  rw [ψK_eq, ψK_eq, cylTopAmb_add_pi, show θ + π - π / 2 = θ - π / 2 + π by ring,
    polarAng_add_pi]

/-- `ψK θ - θ` has period `π`. -/
theorem periodic_ψK_sub : Periodic (fun θ => ψK θ - θ) π := by
  intro θ
  simp only [ψK_add_pi]
  ring

/-- The polar angle of the bottom band edge point `(2θ (a - cos 1), -sin 1)`: the branch of `ψK`
on `[-1/2, 1/2]`, smooth on `ℝ`. -/
def ψBand (θ : ℝ) : ℝ := arctan (2 * θ * (a - cos 1) / sin 1) - π / 2

/-- The polar angle of the right hole point `cP - e^{2iθ}`: the branch of `ψK` on
`[1/2, π - 1/2]`, smooth on `ℝ`. -/
def ψHole (θ : ℝ) : ℝ := arctan (-sin (2 * θ) / (a - cos (2 * θ)))

/-- The denominator `a - cos 2θ` of `ψHole` is positive. -/
theorem hole_den_pos (θ : ℝ) : 0 < a - cos (2 * θ) := by
  have := cos_le_one (2 * θ); unfold a; linarith

/-- `cos γ ≤ cos 1` on `[1, 2π - 1]`. -/
theorem cos_le_cos_one {γ : ℝ} (h1 : 1 ≤ γ) (h2 : γ ≤ 2 * π - 1) : cos γ ≤ cos 1 := by
  rcases le_total γ π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi zero_le_one h h1
  · have e : cos γ = cos (2 * π - γ) := by
      rw [← cos_neg, show -γ = 2 * π - γ - 2 * π by ring, cos_sub_two_pi]
    rw [e]
    exact cos_le_cos_of_nonneg_of_le_pi zero_le_one (by linarith) (by linarith)

/-- `(X, Y) = √(X² + Y²) (cos, sin) (arctan (Y / X))` for `X > 0`. -/
theorem polar_arctan {X : ℝ} (hX : 0 < X) (Y : ℝ) :
    √(X ^ 2 + Y ^ 2) * cos (arctan (Y / X)) = X ∧
      √(X ^ 2 + Y ^ 2) * sin (arctan (Y / X)) = Y := by
  have h : √(X ^ 2 + Y ^ 2) = X * √(1 + (Y / X) ^ 2) := by
    rw [show X ^ 2 + Y ^ 2 = X ^ 2 * (1 + (Y / X) ^ 2) by field_simp,
      Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX.le]
  have hs : 0 < √(1 + (Y / X) ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [h, cos_arctan, sin_arctan]
  constructor <;> field_simp

/-- `ψK` is `ψBand` on `[-1/2, 1/2]`. -/
theorem ψK_band {θ : ℝ} (h : θ ∈ Icc (-(1 / 2)) (1 / 2)) : ψK θ = ψBand θ := by
  have hpi := pi_gt_three
  rw [ψK_eq, cylTopAmb_band h]
  obtain ⟨hc, hs⟩ := polar_arctan sin_one_pos (2 * θ * (a - cos 1))
  have hb1 := neg_pi_div_two_lt_arctan (2 * θ * (a - cos 1) / sin 1)
  have hb2 := arctan_lt_pi_div_two (2 * θ * (a - cos 1) / sin 1)
  refine polarAng_eq (r := √(sin 1 ^ 2 + (2 * θ * (a - cos 1)) ^ 2))
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos sin_one_pos 2) (sq_nonneg _)))
    ?_ ?_ ⟨?_, ?_⟩
  · rw [pt_zero, ψBand, cos_sub_pi_div_two, hs]
  · rw [pt_one, ψBand, sin_sub_pi_div_two, mul_neg, hc]
  · rw [ψBand]; linarith [h.2]
  · rw [ψBand]; linarith [h.1]

/-- `ψK` is `ψHole` on `[1/2, π - 1/2]`. -/
theorem ψK_hole {θ : ℝ} (h : θ ∈ Icc (1 / 2) (π - 1 / 2)) : ψK θ = ψHole θ := by
  have hpi := pi_gt_three
  rw [ψK_eq, cylTopAmb_hole h]
  obtain ⟨hc, hs⟩ := polar_arctan (hole_den_pos θ) (-sin (2 * θ))
  have hb1 := neg_pi_div_two_lt_arctan (-sin (2 * θ) / (a - cos (2 * θ)))
  have hb2 := arctan_lt_pi_div_two (-sin (2 * θ) / (a - cos (2 * θ)))
  refine polarAng_eq (r := √((a - cos (2 * θ)) ^ 2 + (-sin (2 * θ)) ^ 2))
    (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos (hole_den_pos θ) 2) (sq_nonneg _)))
    ?_ ?_ ⟨?_, ?_⟩
  · rw [pt_zero, ψHole, hc]
  · rw [pt_one, ψHole, hs]
  · rw [ψHole]; linarith [h.2]
  · rw [ψHole]; linarith [h.1]

/-- The derivative of `ψBand`: positive everywhere. -/
theorem hasDerivAt_ψBand (θ : ℝ) :
    HasDerivAt ψBand
      (2 * (a - cos 1) * sin 1 / (sin 1 ^ 2 + (2 * θ * (a - cos 1)) ^ 2)) θ := by
  have hs := sin_one_pos
  have h1 : HasDerivAt (fun x : ℝ => 2 * x * (a - cos 1) / sin 1)
      (2 * 1 * (a - cos 1) / sin 1) θ :=
    (((hasDerivAt_id' θ).const_mul 2).mul_const (a - cos 1)).div_const (sin 1)
  have h2 := h1.arctan.sub_const (π / 2)
  refine h2.congr_deriv ?_
  field_simp

/-- The derivative of `ψHole`: positive where `a cos 2θ < 1`. -/
theorem hasDerivAt_ψHole (θ : ℝ) :
    HasDerivAt ψHole
      (2 * (1 - a * cos (2 * θ)) / ((a - cos (2 * θ)) ^ 2 + sin (2 * θ) ^ 2)) θ := by
  have hs : HasDerivAt (fun x : ℝ => sin (2 * x)) (cos (2 * θ) * (2 * 1)) θ :=
    ((hasDerivAt_id' θ).const_mul 2).sin
  have hc : HasDerivAt (fun x : ℝ => cos (2 * x)) (-sin (2 * θ) * (2 * 1)) θ :=
    ((hasDerivAt_id' θ).const_mul 2).cos
  have hD := hole_den_pos θ
  have h : HasDerivAt ψHole (1 / (1 + (-sin (2 * θ) / (a - cos (2 * θ))) ^ 2) *
      ((-(cos (2 * θ) * (2 * 1)) * (a - cos (2 * θ)) - -sin (2 * θ) * -(-sin (2 * θ) * (2 * 1)))
        / (a - cos (2 * θ)) ^ 2)) θ :=
    (hs.neg.div (hc.const_sub a) hD.ne').arctan
  refine h.congr_deriv ?_
  have hSC := sin_sq_add_cos_sq (2 * θ)
  set S := sin (2 * θ)
  set C := cos (2 * θ)
  have hpos : 0 < (a - C) ^ 2 + S ^ 2 := by positivity
  calc _ = (2 * S ^ 2 - 2 * C * (a - C)) / ((a - C) ^ 2 + S ^ 2) := by
          field_simp
          ring
    _ = _ := by
          congr 1
          linear_combination 2 * hSC

/-- `ψBand` is smooth. -/
theorem contDiff_ψBand : ContDiff ℝ ∞ ψBand := by
  unfold ψBand
  exact (ContDiff.arctan (by fun_prop)).sub contDiff_const

/-- `ψHole` is smooth. -/
theorem contDiff_ψHole : ContDiff ℝ ∞ ψHole := by
  unfold ψHole
  exact ContDiff.arctan (ContDiff.div (by fun_prop) (by fun_prop) fun x => (hole_den_pos x).ne')

/-- `ψBand` is strictly increasing. -/
theorem strictMono_ψBand : StrictMono ψBand := by
  intro x y hxy
  have hc := band_pos
  have hs := sin_one_pos
  unfold ψBand
  have : 2 * x * (a - cos 1) / sin 1 < 2 * y * (a - cos 1) / sin 1 := by
    apply div_lt_div_of_pos_right _ hs
    nlinarith
  linarith [arctan_strictMono this]

/-- `ψHole` is strictly increasing on `[1/2, π - 1/2]`. -/
theorem strictMonoOn_ψHole : StrictMonoOn ψHole (Icc (1 / 2) (π - 1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (continuous_iff_continuousAt.2 fun θ => (hasDerivAt_ψHole θ).continuousAt).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_ψHole x).deriv]
  have hle := cos_le_cos_one (γ := 2 * x) (by linarith [hx.1]) (by linarith [hx.2])
  have := a_cos_one_lt
  have ha : (0 : ℝ) < a := by unfold a; norm_num
  have hD := hole_den_pos x
  apply div_pos _ (by positivity)
  nlinarith

/-- `ψK (θ + mπ) = ψK θ + mπ`. -/
theorem ψK_add_int_mul (θ : ℝ) (m : ℤ) : ψK (θ + m * π) = ψK θ + m * π := by
  have h : ψK (θ + m * π) - (θ + m * π) = ψK θ - θ := periodic_ψK_sub.int_mul m θ
  linarith

/-- Every `θ` is shifted by a multiple of `π` into `[-1/2, π - 1/2)`. -/
theorem exists_shift (θ : ℝ) : ∃ m : ℤ, θ + m * π ∈ Ico (-(1 / 2)) (π - 1 / 2) := by
  have hpi := pi_pos
  refine ⟨-⌊(θ + 1 / 2) / π⌋, ?_, ?_⟩
  · have h := Int.floor_le ((θ + 1 / 2) / π)
    rw [le_div_iff₀ hpi] at h
    push_cast
    linarith
  · have h := Int.lt_floor_add_one ((θ + 1 / 2) / π)
    rw [div_lt_iff₀ hpi] at h
    push_cast
    linarith

/-- `ψK` is continuous on `[-1/2, π - 1/2]`. -/
theorem continuousOn_ψK_base : ContinuousOn ψK (Icc (-(1 / 2)) (π - 1 / 2)) := by
  have h1 : ContinuousOn ψK (Icc (-(1 / 2)) (1 / 2)) :=
    contDiff_ψBand.continuous.continuousOn.congr fun x hx => ψK_band hx
  have h2 : ContinuousOn ψK (Icc (1 / 2) (π - 1 / 2)) :=
    contDiff_ψHole.continuous.continuousOn.congr fun x hx => ψK_hole hx
  rw [← Icc_union_Icc_eq_Icc (b := 1 / 2) (by norm_num) (by linarith [pi_gt_three])]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- `ψK x = ψK (x - π) + π`. -/
theorem ψK_eq_sub_pi (x : ℝ) : ψK x = ψK (x - π) + π := by
  rw [← ψK_add_pi, sub_add_cancel]

/-- `ψK` is continuous on `[-1/2, 2π - 1/2]`. -/
theorem continuousOn_ψK_window : ContinuousOn ψK (Icc (-(1 / 2)) (2 * π - 1 / 2)) := by
  have h3 : ContinuousOn ψK (Icc (π - 1 / 2) (2 * π - 1 / 2)) := by
    have h : ContinuousOn (fun x => ψK (x - π) + π) (Icc (π - 1 / 2) (2 * π - 1 / 2)) :=
      (continuousOn_ψK_base.comp (continuous_sub_right π).continuousOn
        fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).add continuousOn_const
    exact h.congr fun x _ => ψK_eq_sub_pi x
  rw [← Icc_union_Icc_eq_Icc (b := π - 1 / 2) (by linarith [pi_gt_three])
    (by linarith [pi_gt_three])]
  exact continuousOn_ψK_base.union_of_isClosed h3 isClosed_Icc isClosed_Icc

/-- `ψK` is `x ↦ ψK (x + mπ) - mπ`. -/
theorem ψK_eq_shift (m : ℤ) : ψK = fun x => ψK (x + m * π) - m * π := by
  funext x
  rw [ψK_add_int_mul]
  ring

/-- `ψK` is continuous. -/
theorem continuous_ψK : Continuous ψK := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  obtain ⟨m, hm⟩ := exists_shift θ
  have hk : ((m + 1 : ℤ) : ℝ) * π = m * π + π := by push_cast; ring
  rw [ψK_eq_shift (m + 1)]
  have hw : θ + ((m + 1 : ℤ) : ℝ) * π ∈ Ioo (-(1 / 2)) (2 * π - 1 / 2) := by
    rw [hk]
    constructor <;> linarith [hm.1, hm.2, pi_gt_three]
  have hc := continuousOn_ψK_window.continuousAt (Icc_mem_nhds hw.1 hw.2)
  exact (ContinuousAt.comp (f := fun x : ℝ => x + ((m + 1 : ℤ) : ℝ) * π) hc
    (continuous_add_const _).continuousAt).sub continuousAt_const

/-- `ψK` is strictly increasing on `[-1/2, π - 1/2]`. -/
theorem strictMonoOn_ψK_base : StrictMonoOn ψK (Icc (-(1 / 2)) (π - 1 / 2)) := by
  have h1 : StrictMonoOn ψK (Icc (-(1 / 2)) (1 / 2)) := fun x hx y hy hxy => by
    rw [ψK_band hx, ψK_band hy]; exact strictMono_ψBand hxy
  have h2 : StrictMonoOn ψK (Icc (1 / 2) (π - 1 / 2)) := fun x hx y hy hxy => by
    rw [ψK_hole hx, ψK_hole hy]; exact strictMonoOn_ψHole hx hy hxy
  rw [← Icc_union_Icc_eq_Icc (b := 1 / 2) (by norm_num) (by linarith [pi_gt_three])]
  exact StrictMonoOn.union h1 h2 (isGreatest_Icc (by norm_num))
    (isLeast_Icc (by linarith [pi_gt_three]))

/-- `ψK` is strictly increasing on `[-1/2, 2π - 1/2]`. -/
theorem strictMonoOn_ψK_window : StrictMonoOn ψK (Icc (-(1 / 2)) (2 * π - 1 / 2)) := by
  have hpi := pi_gt_three
  have h3 : StrictMonoOn ψK (Icc (π - 1 / 2) (2 * π - 1 / 2)) := fun x hx y hy hxy => by
    rw [ψK_eq_sub_pi x, ψK_eq_sub_pi y]
    have := strictMonoOn_ψK_base (a := x - π) (b := y - π)
      ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
    linarith
  rw [← Icc_union_Icc_eq_Icc (b := π - 1 / 2) (by linarith) (by linarith)]
  exact StrictMonoOn.union strictMonoOn_ψK_base h3 (isGreatest_Icc (by linarith))
    (isLeast_Icc (by linarith))

/-- `ψK x < ψK y` for `x < y < x + π`. -/
theorem ψK_lt_of_lt_add_pi {x y : ℝ} (hxy : x < y) (h : y - x < π) : ψK x < ψK y := by
  obtain ⟨m, hm⟩ := exists_shift x
  have := strictMonoOn_ψK_window (a := x + m * π) (b := y + m * π)
    ⟨by linarith [hm.1], by linarith [hm.2, pi_gt_three]⟩
    ⟨by linarith [hm.1], by linarith [hm.2]⟩ (by linarith)
  rw [ψK_add_int_mul, ψK_add_int_mul] at this
  linarith

/-- `ψK` is strictly increasing. -/
theorem strictMono_ψK : StrictMono ψK := by
  have hpi := pi_pos
  have key : ∀ n : ℕ, ∀ x y, x < y → y - x < n * (π / 2) → ψK x < ψK y := by
    intro n
    induction n with
    | zero =>
      intro x y hxy h
      rw [Nat.cast_zero, zero_mul] at h
      linarith
    | succ n ih =>
      intro x y hxy h
      by_cases hs : y - x < π
      · exact ψK_lt_of_lt_add_pi hxy hs
      · have hs := not_lt.1 hs
        push_cast at h
        exact (ψK_lt_of_lt_add_pi (y := x + π / 2) (by linarith) (by linarith)).trans
          (ih _ _ (by linarith) (by linarith))
  intro x y hxy
  obtain ⟨n, hn⟩ := exists_nat_gt ((y - x) / (π / 2))
  rw [div_lt_iff₀ (by positivity)] at hn
  exact key n x y hxy hn

/-- The corners `θ = kπ ± 1/2` of the top edge. -/
def cornerSet : Set ℝ := {θ | ∃ k : ℤ, θ = k * π + 1 / 2 ∨ θ = k * π - 1 / 2}

/-- `ψK` is `ψBand` near each point of `(-1/2, 1/2)`. -/
theorem ψK_eventuallyEq_band {θ : ℝ} (h : θ ∈ Ioo (-(1 / 2)) (1 / 2)) : ψK =ᶠ[𝓝 θ] ψBand :=
  Filter.eventuallyEq_of_mem (Ioo_mem_nhds h.1 h.2) fun _ hx => ψK_band (Ioo_subset_Icc_self hx)

/-- `ψK` is `ψHole` near each point of `(1/2, π - 1/2)`. -/
theorem ψK_eventuallyEq_hole {θ : ℝ} (h : θ ∈ Ioo (1 / 2) (π - 1 / 2)) : ψK =ᶠ[𝓝 θ] ψHole :=
  Filter.eventuallyEq_of_mem (Ioo_mem_nhds h.1 h.2) fun _ hx => ψK_hole (Ioo_subset_Icc_self hx)

/-- `ψK` is smooth off the corners `θ = kπ ± 1/2`. -/
theorem contDiffAt_ψK {θ : ℝ} (hθ : θ ∉ cornerSet) : ContDiffAt ℝ ∞ ψK θ := by
  obtain ⟨m, hm⟩ := exists_shift θ
  have h' : ContDiffAt ℝ ∞ ψK (θ + m * π) := by
    have hne1 : θ + m * π ≠ -(1 / 2) := fun h => hθ ⟨-m, Or.inr (by push_cast; linarith)⟩
    have hne2 : θ + m * π ≠ 1 / 2 := fun h => hθ ⟨-m, Or.inl (by push_cast; linarith)⟩
    rcases lt_or_gt_of_ne hne2 with h2 | h2
    · exact contDiff_ψBand.contDiffAt.congr_of_eventuallyEq
        (ψK_eventuallyEq_band ⟨lt_of_le_of_ne hm.1 (Ne.symm hne1), h2⟩)
    · exact contDiff_ψHole.contDiffAt.congr_of_eventuallyEq
        (ψK_eventuallyEq_hole ⟨h2, hm.2⟩)
  rw [ψK_eq_shift m]
  exact (h'.comp θ (contDiffAt_id.add contDiffAt_const)).sub contDiffAt_const

/-- `sin² 1 > 2/3`. -/
theorem sin_one_sq_gt : 2 / 3 < sin 1 ^ 2 := by
  have h1 := cos_one_le
  have h2 := cos_one_pos
  have := sin_sq_add_cos_sq 1
  nlinarith

/-- `ρK` has period `π`. -/
theorem ρK_add_pi (φ : ℝ) : ρK (φ + π) = ρK φ := by
  simp only [ρK, sin_add_pi, cos_add_pi, abs_neg, neg_sq, ne_eq, neg_eq_zero]

/-- On a ray through the bottom band edge `(x, -sin 1)`, `|x| ≤ a - cos 1`, at distance `N`,
the radial function of `K` is `N`. -/
theorem ρK_band {φ N x : ℝ} (hN : 0 < N) (h0 : x = N * cos φ) (h1 : -sin 1 = N * sin φ)
    (hx : |x| ≤ a - cos 1) : ρK φ = N := by
  have hs1 := sin_one_pos
  have hsq := sin_one_sq_gt
  have hc1 := cos_one_pos
  have hpy := sin_sq_add_cos_sq 1
  have hφ := sin_sq_add_cos_sq φ
  have ha : a = 6 / 5 := rfl
  have hS : sin φ = -sin 1 / N := by rw [eq_div_iff hN.ne']; linarith
  have hSabs : |sin φ| = sin 1 / N := by
    rw [hS, abs_div, abs_neg, abs_of_pos hs1, abs_of_pos hN]
  have hNC : N * |cos φ| = |x| := by rw [h0, abs_mul, abs_of_pos hN]
  have hNS : N ^ 2 * sin φ ^ 2 = sin 1 ^ 2 := by
    rw [show N ^ 2 * sin φ ^ 2 = (N * sin φ) ^ 2 by ring, ← h1]; ring
  have hCS : |cos φ| ^ 2 + sin φ ^ 2 = 1 := by rw [sq_abs]; linarith
  have hN2 : N ^ 2 = |x| ^ 2 + sin 1 ^ 2 := by
    rw [← hNC, ← hNS]; linear_combination (-N ^ 2) * hCS
  have hSne : sin φ ≠ 0 := by
    rw [hS]; exact div_ne_zero (neg_ne_zero.2 hs1.ne') hN.ne'
  have hcond : sin 1 * |cos φ| ≤ (a - cos 1) * |sin φ| := by
    rw [hSabs]
    have := abs_nonneg x
    rw [← hNC] at hx
    have hcN : |cos φ| ≤ (a - cos 1) / N := by rw [le_div_iff₀ hN]; linarith
    calc sin 1 * |cos φ| ≤ sin 1 * ((a - cos 1) / N) := mul_le_mul_of_nonneg_left hcN hs1.le
      _ = (a - cos 1) * (sin 1 / N) := by ring
  rw [ρK, if_pos (show sin φ ≠ 0 ∧ sin 1 * |cos φ| ≤ (a - cos 1) * |sin φ| from ⟨hSne, hcond⟩),
    hSabs, show sin 1 / (sin 1 / N) = N by field_simp]
  apply max_eq_right
  split_ifs with h
  · have hax : a * |x| ≤ N ^ 2 := by
      rw [hN2, ha]; nlinarith [sq_nonneg (|x| - 3 / 5)]
    have haC : a * |cos φ| ≤ N := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) hN
      nlinarith
    rw [← le_sub_iff_add_le', Real.sqrt_le_left (by linarith)]
    have hxa : cos 1 ≤ a - |x| := by linarith
    have hsq2 : cos 1 ^ 2 ≤ (a - |x|) ^ 2 := pow_le_pow_left₀ hc1.le hxa 2
    have e2 : a ^ 2 * |cos φ| ^ 2 + a ^ 2 * sin φ ^ 2 = a ^ 2 := by rw [← mul_add, hCS, mul_one]
    have e3 : a * N * |cos φ| = a * |x| := by rw [mul_assoc, hNC]
    nlinarith
  · exact hN.le

/-- On a ray through the right hole point `cP - e^{iγ}`, `cos γ ≤ cos 1`, at distance `N`, the
radial function of `K` is `N`. -/
theorem ρK_hole {φ N γ : ℝ} (hN : 0 < N) (h0 : a - cos γ = N * cos φ)
    (h1 : -sin γ = N * sin φ) (hγ : cos γ ≤ cos 1) : ρK φ = N := by
  have hc1 := cos_one_pos
  have hc1' := cos_one_le
  have hs1 := sin_one_pos
  have hpy := sin_sq_add_cos_sq 1
  have hγpy := sin_sq_add_cos_sq γ
  have hφ := sin_sq_add_cos_sq φ
  have hac := a_cos_one_lt
  have ha : a = 6 / 5 := rfl
  have hD : 0 < a - cos γ := by rw [ha]; linarith
  have hcpos : 0 < cos φ := pos_of_mul_pos_right (h0 ▸ hD) hN.le
  have hN2 : N ^ 2 = (a - cos γ) ^ 2 + sin γ ^ 2 := by
    rw [h0, show sin γ ^ 2 = (-sin γ) ^ 2 by ring, h1]; linear_combination (-N ^ 2) * hφ
  have e : N ^ 2 * (a ^ 2 * sin φ ^ 2) = a ^ 2 * sin γ ^ 2 := by
    rw [show sin γ ^ 2 = (-sin γ) ^ 2 by ring, h1]; ring
  have hacγ : a * cos γ < 1 := by rw [ha] at hac ⊢; linarith
  have hcond : a ^ 2 * sin φ ^ 2 ≤ 1 := by
    have : N ^ 2 * (a ^ 2 * sin φ ^ 2) ≤ N ^ 2 * 1 := by
      rw [e, mul_one, hN2]; nlinarith [sq_nonneg (1 - a * cos γ)]
    exact le_of_mul_le_mul_left this (by positivity)
  have hsqrt : √(1 - a ^ 2 * sin φ ^ 2) = (1 - a * cos γ) / N := by
    rw [Real.sqrt_eq_iff_eq_sq (by linarith) (div_nonneg (by linarith) hN.le), div_pow,
      eq_div_iff (by positivity)]
    linear_combination hN2 - e + (1 - a ^ 2) * hγpy
  have hcφ : cos φ = (a - cos γ) / N := by rw [eq_div_iff hN.ne']; linarith
  have hval : a * |cos φ| + √(1 - a ^ 2 * sin φ ^ 2) = N := by
    rw [abs_of_pos hcpos, hsqrt, hcφ, mul_div_assoc', ← add_div, div_eq_iff hN.ne']
    linear_combination -hN2 - hγpy
  rw [ρK, if_pos hcond, hval]
  apply max_eq_left
  split_ifs with hb
  · have hNsin : N * |sin φ| = |sin γ| := by
      have : |N * sin φ| = |sin γ| := by rw [← h1, abs_neg]
      rwa [abs_mul, abs_of_pos hN] at this
    have hmul : sin 1 * (a - cos γ) ≤ (a - cos 1) * |sin γ| :=
      calc sin 1 * (a - cos γ) = N * (sin 1 * |cos φ|) := by rw [h0, abs_of_pos hcpos]; ring
        _ ≤ N * ((a - cos 1) * |sin φ|) := mul_le_mul_of_nonneg_left hb.2 hN.le
        _ = (a - cos 1) * |sin γ| := by rw [← hNsin]; ring
    have hsγ : sin 1 ≤ |sin γ| := by
      by_contra hlt
      have hlt := not_le.1 hlt
      have hsq : sin γ ^ 2 < sin 1 ^ 2 := by
        rw [← sq_abs (sin γ)]; exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
      have hcg : cos γ < -cos 1 := by nlinarith
      have h3 := mul_lt_mul_of_pos_left (show a - cos 1 < a - cos γ by linarith) hs1
      have h4 := mul_lt_mul_of_pos_left hlt band_pos
      linarith
    rw [div_le_iff₀ (abs_pos.2 hb.1)]
    linarith
  · exact hN.le

/-- A point with a nonzero coordinate has positive norm. -/
theorem norm_pos_of_coord {w : E2} {i : Fin 2} (h : w i ≠ 0) : 0 < ‖w‖ := by
  refine norm_pos_iff.2 fun hw => h ?_
  rw [hw]
  rfl

/-- The radius of the top edge at its polar angle: `ρK (ψK θ) = ‖cylTopAmb (circPt θ)‖`. -/
theorem ρK_ψK (θ : ℝ) : ρK (ψK θ) = ‖cylTopAmb (circPt θ)‖ := by
  have hper : Periodic (fun θ => ρK (ψK θ) - ‖cylTopAmb (circPt θ)‖) π := by
    intro θ
    simp only [ψK_add_pi, ρK_add_pi, cylTopAmb_add_pi, norm_neg]
  obtain ⟨m, hm⟩ := exists_shift θ
  have hsh : ρK (ψK (θ + m * π)) - ‖cylTopAmb (circPt (θ + m * π))‖ =
      ρK (ψK θ) - ‖cylTopAmb (circPt θ)‖ := hper.int_mul m θ
  suffices h : ρK (ψK (θ + m * π)) = ‖cylTopAmb (circPt (θ + m * π))‖ by linarith
  set t := θ + m * π
  obtain ⟨h0, h1⟩ := polarAng_coords (t - π / 2) (cylTopAmb (circPt t))
  rw [← ψK_eq] at h0 h1
  rcases le_total t (1 / 2) with ht | ht
  · have hb : t ∈ Icc (-(1 / 2)) (1 / 2) := ⟨hm.1, ht⟩
    have e0 : cylTopAmb (circPt t) 0 = 2 * t * (a - cos 1) := by rw [cylTopAmb_band hb, pt_zero]
    have e1 : cylTopAmb (circPt t) 1 = -sin 1 := by rw [cylTopAmb_band hb, pt_one]
    rw [e0] at h0
    rw [e1] at h1
    have hN : 0 < ‖cylTopAmb (circPt t)‖ := by
      refine norm_pos_of_coord (i := 1) ?_
      rw [cylTopAmb_band hb, pt_one]
      exact neg_ne_zero.2 sin_one_pos.ne'
    refine ρK_band hN h0 h1 ?_
    rw [abs_mul, abs_mul, abs_of_pos band_pos, abs_of_pos two_pos]
    have : |t| ≤ 1 / 2 := abs_le.2 ⟨hb.1, hb.2⟩
    nlinarith [band_pos]
  · have hb : t ∈ Icc (1 / 2) (π - 1 / 2) := ⟨ht, hm.2.le⟩
    have e0 : cylTopAmb (circPt t) 0 = a - cos (2 * t) := by rw [cylTopAmb_hole hb, pt_zero]
    have e1 : cylTopAmb (circPt t) 1 = -sin (2 * t) := by rw [cylTopAmb_hole hb, pt_one]
    rw [e0] at h0
    rw [e1] at h1
    have hN : 0 < ‖cylTopAmb (circPt t)‖ := by
      refine norm_pos_of_coord (i := 0) ?_
      rw [cylTopAmb_hole hb, pt_zero]
      exact (hole_den_pos t).ne'
    exact ρK_hole hN h0 h1 (cos_le_cos_one (by linarith [hb.1]) (by linarith [hb.2]))

/-- The top edge in polar form: `cylTopAmb (circPt θ) = ρK (ψK θ) (cos ψK θ, sin ψK θ)`. -/
theorem cylTopAmb_polar (θ : ℝ) :
    cylTopAmb (circPt θ) = pt (ρK (ψK θ) * cos (ψK θ)) (ρK (ψK θ) * sin (ψK θ)) := by
  obtain ⟨h0, h1⟩ := polarAng_coords (θ - π / 2) (cylTopAmb (circPt θ))
  rw [← ψK_eq] at h0 h1
  rw [ρK_ψK]
  exact (pt_coords _).symm.trans (pt_congr h0 h1)

/-- Beyond the far root of the hole or the band edge, in the first quadrant, the ray's
point outside the right hole and the open band lies beyond the hole's far root. -/
theorem ray_far {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = 1) (hr : 0 < r)
    (hhole : 1 ≤ (r * u - a) ^ 2 + (r * v) ^ 2)
    (hband : ¬ (r * v < sin 1 ∧ r * u + √(1 - (r * v) ^ 2) ≤ a))
    (hav : a ^ 2 * v ^ 2 ≤ 1) : a * u + √(1 - a ^ 2 * v ^ 2) ≤ r := by
  have hD0 := Real.sqrt_nonneg (1 - a ^ 2 * v ^ 2)
  have hD2 := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 * v ^ 2 by linarith)
  set D := √(1 - a ^ 2 * v ^ 2)
  have hf : (r * u - a) ^ 2 + (r * v) ^ 2 = (r - a * u) ^ 2 + a ^ 2 * v ^ 2 := by
    linear_combination (r ^ 2 - a ^ 2) * huv
  by_contra hlt
  have hlt := not_le.1 hlt
  have hle : r ≤ a * u - D := by
    by_contra h2
    have h3 := mul_pos (sub_pos.2 (not_le.1 h2)) (sub_pos.2 hlt)
    nlinarith
  have hrau : r ≤ a * u := by linarith
  have hu1 : u ^ 2 ≤ 1 := by nlinarith
  have ha : a = 6 / 5 := rfl
  have hX : r * u ≤ a := by
    have h := mul_le_mul_of_nonneg_right hrau hu
    rw [ha] at h ⊢
    nlinarith
  refine hband ⟨?_, ?_⟩
  · have h1 : r * r ≤ a * u * r := mul_le_mul_of_nonneg_right hrau hr.le
    have hrv : (r * v) ^ 2 = r ^ 2 - (r * u) ^ 2 := by linear_combination r ^ 2 * huv
    have h2 : (r * v) ^ 2 ≤ 9 / 25 := by
      rw [ha] at h1
      nlinarith [sq_nonneg (r * u - 3 / 5)]
    have hsq := sin_one_sq_gt
    have hs1 := sin_one_pos
    by_contra h
    have h := not_lt.1 h
    nlinarith [mul_le_mul h h hs1.le (by positivity)]
  · rw [← le_sub_iff_add_le', Real.sqrt_le_left (by linarith)]
    nlinarith

/-- On a ray meeting the band edge, the point outside the right hole and the open band
lies beyond the band edge. -/
theorem ray_edge {u v r : ℝ} (hr : 0 < r)
    (hhole : 1 ≤ (r * u - a) ^ 2 + (r * v) ^ 2)
    (hband : ¬ (r * v < sin 1 ∧ r * u + √(1 - (r * v) ^ 2) ≤ a))
    (hsc : sin 1 * u ≤ (a - cos 1) * v) : sin 1 ≤ r * v := by
  have hs1 := sin_one_pos
  have hcpos := band_pos
  have hk := cos_one_pos
  by_contra hlt
  have hlt := not_le.1 hlt
  have h1 : sin 1 * (r * u) ≤ (a - cos 1) * (r * v) := by
    have := mul_le_mul_of_nonneg_left hsc hr.le
    linarith
  have h2 : (a - cos 1) * (r * v) < (a - cos 1) * sin 1 := mul_lt_mul_of_pos_left hlt hcpos
  have h4 : r * u < a - cos 1 :=
    lt_of_mul_lt_mul_left (by linarith : sin 1 * (r * u) < sin 1 * (a - cos 1)) hs1.le
  refine hband ⟨hlt, ?_⟩
  rw [← le_sub_iff_add_le', Real.sqrt_le_left (by linarith)]
  nlinarith

/-- Beyond the hole's far root, the point is outside the hole. -/
theorem ray_hole {u v r : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    (H1 : a ^ 2 * v ^ 2 ≤ 1 → a * u + √(1 - a ^ 2 * v ^ 2) ≤ r) :
    1 ≤ (r * u - a) ^ 2 + (r * v) ^ 2 := by
  have hf : (r * u - a) ^ 2 + (r * v) ^ 2 = (r - a * u) ^ 2 + a ^ 2 * v ^ 2 := by
    linear_combination (r ^ 2 - a ^ 2) * huv
  rw [hf]
  by_cases hav : a ^ 2 * v ^ 2 ≤ 1
  · have hD0 := Real.sqrt_nonneg (1 - a ^ 2 * v ^ 2)
    have hD2 := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 * v ^ 2 by linarith)
    have h3 := pow_le_pow_left₀ hD0 (show √(1 - a ^ 2 * v ^ 2) ≤ r - a * u by linarith [H1 hav]) 2
    linarith
  · nlinarith [sq_nonneg (r - a * u)]

/-- A ray below the band corner's direction meets the hole (`a |sin φ| ≤ 1`). -/
theorem ray_shallow_av {u v : ℝ} (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = 1)
    (hsc : (a - cos 1) * v < sin 1 * u) : a ^ 2 * v ^ 2 ≤ 1 := by
  have h1 : ((a - cos 1) * v) ^ 2 < (sin 1 * u) ^ 2 :=
    pow_lt_pow_left₀ hsc (mul_nonneg band_pos.le hv) two_ne_zero
  have hpy := sin_sq_add_cos_sq 1
  have e : sin 1 ^ 2 + (a - cos 1) ^ 2 - a ^ 2 * sin 1 ^ 2 = (1 - a * cos 1) ^ 2 := by
    linear_combination (1 - a ^ 2) * hpy
  have hpos : 0 < sin 1 ^ 2 + (a - cos 1) ^ 2 := by have := sin_one_pos; positivity
  have h2 : v ^ 2 * (sin 1 ^ 2 + (a - cos 1) ^ 2) < sin 1 ^ 2 := by nlinarith
  have ha2 : (0 : ℝ) < a ^ 2 := by unfold a; norm_num
  by_contra h
  have h := not_le.1 h
  have h3 := mul_lt_mul_of_pos_left h2 ha2
  have h4 := mul_lt_mul_of_pos_right h hpos
  nlinarith [sq_nonneg (1 - a * cos 1)]

/-- A ray below the direction `1/a` of slope leaves the hole at `x > a`. -/
theorem ray_beyond {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = 1)
    (hav : a ^ 2 * v ^ 2 ≤ 1) (hr1 : a * u + √(1 - a ^ 2 * v ^ 2) ≤ r) (hi : a * v < u) :
    a < r * u := by
  have hD0 := Real.sqrt_nonneg (1 - a ^ 2 * v ^ 2)
  have hD2 := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 * v ^ 2 by linarith)
  set D := √(1 - a ^ 2 * v ^ 2)
  have hapos : (0 : ℝ) < a := by unfold a; norm_num
  have hDu : a * v ^ 2 < D * u := by
    by_contra h
    have h := not_lt.1 h
    have h1 := mul_self_le_mul_self (by positivity : 0 ≤ D * u) h
    have h2 := mul_self_lt_mul_self (by positivity : 0 ≤ a * v) hi
    have e1 : D ^ 2 * u ^ 2 = (1 - a ^ 2 * v ^ 2) * u ^ 2 := by rw [hD2]
    have e2 : a ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) = a ^ 2 * v ^ 2 := by rw [huv, mul_one]
    nlinarith
  have e3 : a * u ^ 2 + a * v ^ 2 = a := by rw [← mul_add, huv, mul_one]
  have := mul_le_mul_of_nonneg_right hr1 hu
  nlinarith

/-- On a ray of slope at least `1/a` the hole's far root has `x ≤ a`. -/
theorem sqrt_mul_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ^ 2 + v ^ 2 = 1) (hav : a ^ 2 * v ^ 2 ≤ 1)
    (hii : u ≤ a * v) : √(1 - a ^ 2 * v ^ 2) * u ≤ a * v ^ 2 := by
  have hD2 := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 * v ^ 2 by linarith)
  set D := √(1 - a ^ 2 * v ^ 2)
  have hav0 : 0 ≤ a * v ^ 2 := by unfold a; positivity
  by_contra h
  have h := not_le.1 h
  have h1 := mul_self_lt_mul_self hav0 h
  have h2 := mul_self_le_mul_self hu hii
  have e1 : D * u * (D * u) = (1 - a ^ 2 * v ^ 2) * u ^ 2 := by rw [← hD2]; ring
  have e2 : a * v ^ 2 * (a * v ^ 2) = a ^ 2 * v ^ 2 * (u ^ 2 + v ^ 2) - a ^ 2 * v ^ 2 * u ^ 2 := by
    ring
  have e3 : a * v * (a * v) = a ^ 2 * v ^ 2 := by ring
  rw [huv] at e2
  nlinarith

/-- A ray between the directions of slope `1/a` and of the band corner leaves the hole
above the band edge. -/
theorem ray_far_high {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = 1)
    (hav : a ^ 2 * v ^ 2 ≤ 1) (hii : u ≤ a * v) (hsc : (a - cos 1) * v < sin 1 * u) :
    sin 1 < (a * u + √(1 - a ^ 2 * v ^ 2)) * v := by
  have hD0 := Real.sqrt_nonneg (1 - a ^ 2 * v ^ 2)
  have hD2 := Real.sq_sqrt (show 0 ≤ 1 - a ^ 2 * v ^ 2 by linarith)
  set D := √(1 - a ^ 2 * v ^ 2)
  have hs1 := sin_one_pos
  have hk := cos_one_pos
  have hpy := sin_sq_add_cos_sq 1
  have hak := a_cos_one_lt
  have hcpos := band_pos
  have ha : a = 6 / 5 := rfl
  have hapos : (0 : ℝ) < a := by rw [ha]; norm_num
  have hρ : 0 < a * u + D := by positivity
  have hY0 : 0 ≤ (a * u + D) * v := mul_nonneg hρ.le hv
  have hX0 : 0 ≤ (a * u + D) * u := mul_nonneg hρ.le hu.le
  set X := (a * u + D) * u with hXdef
  set Y := (a * u + D) * v with hYdef
  have hcirc : (X - a) ^ 2 + Y ^ 2 = 1 := by
    rw [hXdef, hYdef]; linear_combination ((a * u + D) ^ 2 - a ^ 2) * huv + hD2
  have e3 : X ^ 2 + Y ^ 2 = (a * u + D) ^ 2 := by
    rw [hXdef, hYdef]; linear_combination (a * u + D) ^ 2 * huv
  have hfar : a * X ≤ X ^ 2 + Y ^ 2 := by
    have e : (a * u + D) ^ 2 - a * ((a * u + D) * u) = (a * u + D) * D := by ring
    rw [e3, hXdef]
    linarith [mul_nonneg hρ.le hD0]
  have e5 : (X - a) ^ 2 = X ^ 2 - 2 * a * X + a ^ 2 := by ring
  have hXlow : a ^ 2 - 1 ≤ a * X := by linarith
  have hslope : (a - cos 1) * Y < sin 1 * X := by
    have := mul_lt_mul_of_pos_left hsc hρ
    rw [hXdef, hYdef]; linarith
  have h5 : ((a - cos 1) * Y) ^ 2 < (sin 1 * X) ^ 2 :=
    pow_lt_pow_left₀ hslope (mul_nonneg hcpos.le hY0) two_ne_zero
  have hid : (X - (a - cos 1)) * ((sin 1 ^ 2 + (a - cos 1) ^ 2) * X -
      (a - cos 1) * (a ^ 2 - 1)) = (sin 1 * X) ^ 2 - ((a - cos 1) * Y) ^ 2 := by
    linear_combination (a - cos 1) ^ 2 * hcirc - (a - cos 1) * X * hpy
  have hfac2 : 0 < (sin 1 ^ 2 + (a - cos 1) ^ 2) * X - (a - cos 1) * (a ^ 2 - 1) := by
    have e4 : sin 1 ^ 2 + (a - cos 1) ^ 2 - a * (a - cos 1) = 1 - a * cos 1 := by
      linear_combination hpy
    have e6 : a * ((sin 1 ^ 2 + (a - cos 1) ^ 2) * X - (a - cos 1) * (a ^ 2 - 1)) -
        (a ^ 2 - 1) * (1 - a * cos 1) = (sin 1 ^ 2 + (a - cos 1) ^ 2) * (a * X - (a ^ 2 - 1)) := by
      linear_combination (a ^ 2 - 1) * e4
    have h6 : 0 ≤ (sin 1 ^ 2 + (a - cos 1) ^ 2) * (a * X - (a ^ 2 - 1)) :=
      mul_nonneg (by positivity) (by linarith)
    have h7 : 0 < (a ^ 2 - 1) * (1 - a * cos 1) :=
      mul_pos (by rw [ha]; norm_num) (by linarith)
    exact pos_of_mul_pos_right (by linarith : 0 < a * ((sin 1 ^ 2 + (a - cos 1) ^ 2) * X -
      (a - cos 1) * (a ^ 2 - 1))) hapos.le
  have hXc : a - cos 1 < X := by
    have h8 : 0 < (X - (a - cos 1)) * ((sin 1 ^ 2 + (a - cos 1) ^ 2) * X -
        (a - cos 1) * (a ^ 2 - 1)) := by rw [hid]; linarith
    linarith [pos_of_mul_pos_left h8 hfac2.le]
  have hXa : X ≤ a := by
    have hDu := sqrt_mul_le hu.le huv hav hii
    have e7 : a * u ^ 2 + a * v ^ 2 = a := by rw [← mul_add, huv, mul_one]
    have e8 : X = a * u ^ 2 + D * u := by rw [hXdef]; ring
    linarith
  have h9 : (a - X) ^ 2 < cos 1 ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  have e9 : (a - X) ^ 2 = (X - a) ^ 2 := by ring
  have h10 : sin 1 ^ 2 < Y ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 hY0 h10

/-- The star shape on one ray `r (u, v)` of the closed first quadrant: the point is outside the
open right hole and outside the open band (`|y| < sin 1`, `x + √(1 - y²) ≤ a`) iff `r` is at
least the far root of the hole and the distance to the band edge, where the ray meets them. -/
theorem ray_iff {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ^ 2 + v ^ 2 = 1) (hr : 0 < r) :
    (1 ≤ (r * u - a) ^ 2 + (r * v) ^ 2 ∧ ¬ (r * v < sin 1 ∧ r * u + √(1 - (r * v) ^ 2) ≤ a)) ↔
    ((a ^ 2 * v ^ 2 ≤ 1 → a * u + √(1 - a ^ 2 * v ^ 2) ≤ r) ∧
      (v ≠ 0 ∧ sin 1 * u ≤ (a - cos 1) * v → sin 1 ≤ r * v)) := by
  constructor
  · rintro ⟨hhole, hband⟩
    exact ⟨ray_far hu hv huv hr hhole hband, fun hsc => ray_edge hr hhole hband hsc.2⟩
  · rintro ⟨H1, H2⟩
    refine ⟨ray_hole huv H1, ?_⟩
    rintro ⟨hY, hB⟩
    by_cases hsc : v ≠ 0 ∧ sin 1 * u ≤ (a - cos 1) * v
    · linarith [H2 hsc]
    have hsc' : (a - cos 1) * v < sin 1 * u := by
      by_cases hv0 : v = 0
      · have hu' : u = 1 := by
          rw [hv0] at huv
          nlinarith
        rw [hv0, hu', mul_zero, mul_one]
        exact sin_one_pos
      · exact not_le.1 fun h => hsc ⟨hv0, h⟩
    have hupos : 0 < u := by
      by_contra h
      have h : u = 0 := le_antisymm (not_lt.1 h) hu
      rw [h, mul_zero] at hsc'
      linarith [mul_nonneg band_pos.le hv]
    have hav := ray_shallow_av hv huv hsc'
    have hr1 := H1 hav
    have hXa : r * u ≤ a := by linarith [Real.sqrt_nonneg (1 - (r * v) ^ 2)]
    rcases lt_or_ge (a * v) u with hi | hii
    · linarith [ray_beyond hu hv huv hav hr1 hi]
    · have h1 := ray_far_high hupos hv huv hav hii hsc'
      have h2 := mul_le_mul_of_nonneg_right hr1 hv
      linarith

/-- The norm on `ℝ¹` is the absolute value of the coordinate. -/
theorem norm_E1 (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

/-- The coordinate of `single 0 x` in `ℝ¹`. -/
theorem single_E1 (x : ℝ) : (EuclideanSpace.single 0 x : EuclideanSpace ℝ (Fin 1)) 0 = x := by
  rw [PiLp.single_apply, if_pos rfl]

/-- `|sin x| < sin 1` for `|x| < 1`. -/
theorem abs_sin_lt {x : ℝ} (hx : |x| < 1) : |sin x| < sin 1 := by
  have hpi := pi_gt_three
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  refine abs_lt.2 ⟨?_, ?_⟩
  · rw [← sin_neg]; exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h1
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) h2

/-- The open band (the band minus its attaching edges) in coordinates:
`|y| < sin 1` and `|x| + √(1 - y²) ≤ a`. -/
theorem mem_band_iff (w : E2) :
    w ∈ bandSet \ bandEdges ↔ |w 1| < sin 1 ∧ |w 0| + √(1 - w 1 ^ 2) ≤ a := by
  have hpi := pi_gt_three
  have ha : a = 6 / 5 := rfl
  constructor
  · rintro ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hne⟩
    rw [mem_closedBall_zero_iff, norm_E1] at hp1 hp2
    have hx : |p.1 0| < 1 := by
      refine lt_of_le_of_ne hp1 fun h => hne ⟨p, ⟨?_, ?_⟩, rfl⟩
      · rw [mem_sphere_zero_iff_norm, norm_E1, h]
      · rw [mem_closedBall_zero_iff, norm_E1]; exact hp2
    obtain ⟨hx1, hx2⟩ := abs_lt.1 hx
    have hc : 0 < cos (p.1 0) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hD : 0 < a - cos (p.1 0) := by have := cos_le_one (p.1 0); rw [ha]; linarith
    show |coreAmb (p.1 0) (p.2 0) 1| < sin 1 ∧
      |coreAmb (p.1 0) (p.2 0) 0| + √(1 - coreAmb (p.1 0) (p.2 0) 1 ^ 2) ≤ a
    rw [coreAmb, pt_zero, pt_one]
    refine ⟨by rw [abs_neg]; exact abs_sin_lt hx, ?_⟩
    rw [neg_sq, ← cos_sq', Real.sqrt_sq hc.le, abs_mul, abs_of_pos hD]
    nlinarith [abs_nonneg (p.2 0)]
  · rintro ⟨h1, h2⟩
    obtain ⟨hl, hr⟩ := abs_lt.1 h1
    have hs1 := sin_one_pos
    have hsle : sin 1 ≤ 1 := sin_le_one 1
    have hsx : sin (-arcsin (w 1)) = -w 1 := by
      rw [sin_neg, sin_arcsin (by linarith) (by linarith)]
    have hcx : cos (-arcsin (w 1)) = √(1 - w 1 ^ 2) := by rw [cos_neg, cos_arcsin]
    have hxlt : |-arcsin (w 1)| < 1 := by
      rw [abs_neg, abs_lt]
      constructor
      · rw [lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩, sin_neg]; linarith
      · rw [arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩]; exact hr
    have hD : 0 < a - cos (-arcsin (w 1)) := by
      have := cos_le_one (-arcsin (w 1)); rw [ha]; linarith
    have hy : |w 0 / (a - cos (-arcsin (w 1)))| ≤ 1 := by
      rw [abs_div, abs_of_pos hD, div_le_one hD, hcx]; linarith
    refine ⟨⟨(EuclideanSpace.single 0 (-arcsin (w 1)),
      EuclideanSpace.single 0 (w 0 / (a - cos (-arcsin (w 1))))), ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_E1, single_E1]; exact hxlt.le
    · rw [mem_closedBall_zero_iff, norm_E1, single_E1]; exact hy
    · show coreAmb _ _ = w
      rw [single_E1, single_E1, coreAmb, hsx, neg_neg, div_mul_cancel₀ _ hD.ne']
      exact pt_coords w
    · rintro ⟨q, ⟨hq1, _⟩, hq⟩
      rw [mem_sphere_zero_iff_norm, norm_E1] at hq1
      have hw : w 1 = -sin (q.1 0) := by rw [← hq]; exact pt_one _ _
      rcases (abs_eq zero_le_one).1 hq1 with h | h
      · rw [hw, h, abs_neg, abs_of_pos hs1] at h1; exact lt_irrefl _ h1
      · rw [hw, h, sin_neg, neg_neg, abs_of_pos hs1] at h1; exact lt_irrefl _ h1

/-- `K` is star-shaped from `0`: the point at distance `r > 0` in the direction `φ` lies in the
range of the cylinder iff `ρK φ ≤ r ≤ R`. -/
theorem polar_mem_cylRange_iff {φ r : ℝ} (hr : 0 < r) :
    pt (r * cos φ) (r * sin φ) ∈ cylRange ↔ ρK φ ≤ r ∧ r ≤ R := by
  have hu := abs_nonneg (cos φ)
  have hv := abs_nonneg (sin φ)
  have huv : |cos φ| ^ 2 + |sin φ| ^ 2 = 1 := by rw [sq_abs, sq_abs]; exact cos_sq_add_sin_sq φ
  have hapos : (0 : ℝ) < a := by unfold a; norm_num
  have hR : (0 : ℝ) < R := by unfold R; norm_num
  have hX : |r * cos φ| = r * |cos φ| := by rw [abs_mul, abs_of_pos hr]
  have hY : |r * sin φ| = r * |sin φ| := by rw [abs_mul, abs_of_pos hr]
  have hn : (r * cos φ) ^ 2 + (r * sin φ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * cos_sq_add_sin_sq φ
  have hsq : (r * |sin φ|) ^ 2 = (r * sin φ) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
  have hholes : (1 ≤ (r * cos φ - a) ^ 2 + (r * sin φ) ^ 2 ∧
      1 ≤ (r * cos φ + a) ^ 2 + (r * sin φ) ^ 2) ↔
      1 ≤ (r * |cos φ| - a) ^ 2 + (r * |sin φ|) ^ 2 := by
    rw [hsq]
    rcases le_total 0 (cos φ) with hc | hc
    · rw [abs_of_nonneg hc]
      have := mul_nonneg (mul_nonneg hr.le hc) hapos.le
      exact ⟨fun h => h.1, fun h => ⟨h, by nlinarith⟩⟩
    · rw [abs_of_nonpos hc]
      have := mul_nonneg (mul_nonneg hr.le (neg_nonneg.2 hc)) hapos.le
      exact ⟨fun h => by nlinarith [h.2], fun h => ⟨by nlinarith, by nlinarith⟩⟩
  have hρ : ρK φ ≤ r ↔ ((a ^ 2 * |sin φ| ^ 2 ≤ 1 →
      a * |cos φ| + √(1 - a ^ 2 * |sin φ| ^ 2) ≤ r) ∧
      (|sin φ| ≠ 0 ∧ sin 1 * |cos φ| ≤ (a - cos 1) * |sin φ| → sin 1 ≤ r * |sin φ|)) := by
    rw [ρK, max_le_iff, sq_abs]
    apply and_congr
    · split_ifs with h
      · exact ⟨fun h' _ => h', fun h' => h' h⟩
      · exact ⟨fun _ h' => absurd h' h, fun _ => hr.le⟩
    · split_ifs with h
      · rw [div_le_iff₀ (abs_pos.2 h.1), mul_comm]
        exact ⟨fun h' _ => h', fun h' => h' ⟨abs_ne_zero.2 h.1, h.2⟩⟩
      · exact ⟨fun _ h' => absurd ⟨abs_ne_zero.1 h'.1, h'.2⟩ h, fun _ => hr.le⟩
  rw [cylRange, mem_sdiff, mem_pantsSet_iff, mem_band_iff, pt_zero, pt_one, hX, hY, hn, hρ,
    ← ray_iff hu hv huv hr, ← hholes, hsq, sq_le_sq₀ hr.le hR.le]
  tauto

/-- The origin is in the open band, hence not in the range of the cylinder. -/
theorem zero_not_mem_cylRange : (0 : E2) ∉ cylRange := by
  intro h
  refine h.2 ((mem_band_iff 0).2 ⟨?_, ?_⟩)
  · rw [PiLp.zero_apply, abs_zero]; exact sin_one_pos
  · rw [PiLp.zero_apply, PiLp.zero_apply, abs_zero, zero_add, sq, zero_mul, sub_zero,
      Real.sqrt_one]
    unfold a; norm_num

/-- `K` is star-shaped from `0`, for any point: `w` lies in the range of the cylinder iff
`w ≠ 0` and `ρK φ ≤ ‖w‖ ≤ R` at its polar angle `φ` (any lift). -/
theorem mem_cylRange_iff (α : ℝ) (w : E2) :
    w ∈ cylRange ↔ w ≠ 0 ∧ ρK (polarAng α w) ≤ ‖w‖ ∧ ‖w‖ ≤ R := by
  by_cases hw : w = 0
  · rw [hw]
    exact ⟨fun h => absurd h zero_not_mem_cylRange, fun h => absurd rfl h.1⟩
  have hN : 0 < ‖w‖ := norm_pos_iff.2 hw
  obtain ⟨h0, h1⟩ := polarAng_coords α w
  have he : w = pt (‖w‖ * cos (polarAng α w)) (‖w‖ * sin (polarAng α w)) :=
    (pt_coords w).symm.trans (pt_congr h0 h1)
  rw [he, polar_mem_cylRange_iff hN, ← he]
  exact ⟨fun h => ⟨hw, h⟩, fun h => h.2⟩

/-- A property of the points of `ℝ` invariant under `θ ↦ θ + π` holds at `θ` once it
holds at `θ + mπ`. -/
theorem of_shift_pi {P : ℝ → Prop} (h : ∀ x, P (x + π) ↔ P x) (θ : ℝ) (m : ℤ)
    (hm : P (θ + m * π)) : P θ := by
  induction m using Int.induction_on generalizing θ with
  | zero => rwa [Int.cast_zero, zero_mul, add_zero] at hm
  | succ i ih =>
    have e : θ + ((i : ℤ) + 1 : ℤ) * π = θ + (i : ℤ) * π + π := by push_cast; ring
    rw [e, h] at hm
    exact ih θ hm
  | pred i ih =>
    have e : θ + (-(i : ℤ) : ℤ) * π = θ + ((-(i : ℤ) - 1 : ℤ) : ℝ) * π + π := by push_cast; ring
    exact ih θ (by rw [e, h]; exact hm)

/-- `cylTopAmb (circPt x) = -cylTopAmb (circPt (x - π))`. -/
theorem cylTopAmb_circPt_sub_pi (x : ℝ) :
    cylTopAmb (circPt x) = -cylTopAmb (circPt (x - π)) := by
  rw [← cylTopAmb_add_pi, sub_add_cancel]

/-- The top edge is `y ↦ -top (y + π)`. -/
theorem top_eq_neg_add_pi :
    (fun θ => cylTopAmb (circPt θ)) = fun y => -cylTopAmb (circPt (y + π)) := by
  funext y
  rw [cylTopAmb_add_pi, neg_neg]

/-- The top edge is `y ↦ -top (y - π)`. -/
theorem top_eq_neg_sub_pi :
    (fun θ => cylTopAmb (circPt θ)) = fun y => -cylTopAmb (circPt (y - π)) := by
  funext y
  exact cylTopAmb_circPt_sub_pi y

/-- The top edge is continuous on `[-1/2, π - 1/2]`. -/
theorem continuousOn_top_base :
    ContinuousOn (fun θ => cylTopAmb (circPt θ)) (Icc (-(1 / 2)) (π - 1 / 2)) := by
  have h1 : ContinuousOn (fun θ => cylTopAmb (circPt θ)) (Icc (-(1 / 2)) (1 / 2)) := by
    have hc : Continuous fun θ : ℝ => pt (2 * θ * (a - cos 1)) (-sin 1) := by
      unfold pt; fun_prop
    exact hc.continuousOn.congr fun θ hθ => cylTopAmb_band hθ
  have h2 : ContinuousOn (fun θ => cylTopAmb (circPt θ)) (Icc (1 / 2) (π - 1 / 2)) := by
    have hc : Continuous fun θ : ℝ => pt (a - cos (2 * θ)) (-sin (2 * θ)) := by
      unfold pt; fun_prop
    exact hc.continuousOn.congr fun θ hθ => cylTopAmb_hole hθ
  rw [← Icc_union_Icc_eq_Icc (b := 1 / 2) (by norm_num) (by linarith [pi_gt_three])]
  exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc

/-- The top edge is continuous on `[-1/2, 2π - 1/2]`. -/
theorem continuousOn_top_window :
    ContinuousOn (fun θ => cylTopAmb (circPt θ)) (Icc (-(1 / 2)) (2 * π - 1 / 2)) := by
  have h3 : ContinuousOn (fun θ => cylTopAmb (circPt θ)) (Icc (π - 1 / 2) (2 * π - 1 / 2)) := by
    rw [top_eq_neg_sub_pi]
    exact (continuousOn_top_base.comp (continuous_sub_right π).continuousOn
      fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).neg
  rw [← Icc_union_Icc_eq_Icc (b := π - 1 / 2) (by linarith [pi_gt_three])
    (by linarith [pi_gt_three])]
  exact continuousOn_top_base.union_of_isClosed h3 isClosed_Icc isClosed_Icc

/-- Continuity of the top edge at `x + π` and at `x` are equivalent. -/
theorem continuousAt_top_add_pi_iff (x : ℝ) :
    ContinuousAt (fun θ => cylTopAmb (circPt θ)) (x + π) ↔
      ContinuousAt (fun θ => cylTopAmb (circPt θ)) x := by
  constructor
  · intro hx
    rw [top_eq_neg_add_pi]
    exact (ContinuousAt.comp (f := fun y : ℝ => y + π) hx
      (continuous_add_const π).continuousAt).neg
  · intro hx
    have hx' : ContinuousAt (fun θ => cylTopAmb (circPt θ)) (x + π - π) := by
      rwa [add_sub_cancel_right]
    rw [top_eq_neg_sub_pi]
    exact (ContinuousAt.comp (f := fun y : ℝ => y - π) hx'
      (continuous_sub_right π).continuousAt).neg

/-- The top edge `θ ↦ cylTopAmb (circPt θ)` is continuous. -/
theorem continuous_top : Continuous fun θ => cylTopAmb (circPt θ) := by
  refine continuous_iff_continuousAt.2 fun θ => ?_
  obtain ⟨m, hm⟩ := exists_shift θ
  refine of_shift_pi continuousAt_top_add_pi_iff θ (m + 1) ?_
  have hk : ((m + 1 : ℤ) : ℝ) * π = m * π + π := by push_cast; ring
  have hw : θ + ((m + 1 : ℤ) : ℝ) * π ∈ Ioo (-(1 / 2)) (2 * π - 1 / 2) := by
    rw [hk]
    constructor <;> linarith [hm.1, hm.2, pi_gt_three]
  exact continuousOn_top_window.continuousAt (Icc_mem_nhds hw.1 hw.2)

/-- Smoothness of the top edge at `x + π` and at `x` are equivalent. -/
theorem contDiffAt_top_add_pi_iff (x : ℝ) :
    ContDiffAt ℝ ∞ (fun θ => cylTopAmb (circPt θ)) (x + π) ↔
      ContDiffAt ℝ ∞ (fun θ => cylTopAmb (circPt θ)) x := by
  constructor
  · intro hx
    rw [top_eq_neg_add_pi]
    exact (hx.comp x (contDiffAt_id.add contDiffAt_const)).neg
  · intro hx
    have hx' : ContDiffAt ℝ ∞ (fun θ => cylTopAmb (circPt θ)) (x + π - π) := by
      rwa [add_sub_cancel_right]
    rw [top_eq_neg_sub_pi]
    exact (hx'.comp (x + π) (contDiffAt_id.sub contDiffAt_const)).neg

/-- The top edge is smooth off the corners `θ = kπ ± 1/2`. -/
theorem contDiffAt_top {θ : ℝ} (hθ : θ ∉ cornerSet) :
    ContDiffAt ℝ ∞ (fun θ => cylTopAmb (circPt θ)) θ := by
  obtain ⟨m, hm⟩ := exists_shift θ
  refine of_shift_pi contDiffAt_top_add_pi_iff θ m ?_
  have hne1 : θ + m * π ≠ -(1 / 2) := fun h => hθ ⟨-m, Or.inr (by push_cast; linarith)⟩
  have hne2 : θ + m * π ≠ 1 / 2 := fun h => hθ ⟨-m, Or.inl (by push_cast; linarith)⟩
  rcases lt_or_gt_of_ne hne2 with h2 | h2
  · have hI : Ioo (-(1 / 2)) (1 / 2) ∈ 𝓝 (θ + m * π) :=
      Ioo_mem_nhds (lt_of_le_of_ne hm.1 (Ne.symm hne1)) h2
    have hc : ContDiff ℝ ∞ fun θ : ℝ => pt (2 * θ * (a - cos 1)) (-sin 1) := by
      unfold pt; fun_prop
    exact hc.contDiffAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hI
      fun x hx => cylTopAmb_band (Ioo_subset_Icc_self hx))
  · have hI : Ioo (1 / 2) (π - 1 / 2) ∈ 𝓝 (θ + m * π) := Ioo_mem_nhds h2 hm.2
    have hc : ContDiff ℝ ∞ fun θ : ℝ => pt (a - cos (2 * θ)) (-sin (2 * θ)) := by
      unfold pt; fun_prop
    exact hc.contDiffAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hI
      fun x hx => cylTopAmb_hole (Ioo_subset_Icc_self hx))

/-- Near the corners the band branch turns faster than the hole branch: for `|t| ≤ 11/20`,
`ψHole' t < ψBand' t`. -/
theorem deriv_gap {t : ℝ} (ht : |t| ≤ 11 / 20) :
    2 * (1 - a * cos (2 * t)) / ((a - cos (2 * t)) ^ 2 + sin (2 * t) ^ 2) <
      2 * (a - cos 1) * sin 1 / (sin 1 ^ 2 + (2 * t * (a - cos 1)) ^ 2) := by
  have hk1 := cos_one_le
  have hk0 : 1 / 2 ≤ cos 1 := by have := one_sub_sq_div_two_le_cos (x := (1 : ℝ)); linarith
  have hpy := sin_sq_add_cos_sq 1
  have hs1 := sin_one_pos
  have hs8 : 4 / 5 ≤ sin 1 := by nlinarith [sin_one_sq_gt]
  have ht2 : t ^ 2 ≤ 121 / 400 := by
    rw [← sq_abs]; nlinarith [abs_nonneg t]
  have hC : 39 / 100 ≤ cos (2 * t) := by
    have := one_sub_sq_div_two_le_cos (x := 2 * t)
    nlinarith
  have hC1 := cos_le_one (2 * t)
  have hSC := sin_sq_add_cos_sq (2 * t)
  have hden1 : 0 < (a - cos (2 * t)) ^ 2 + sin (2 * t) ^ 2 := by
    have := hole_den_pos t; positivity
  have hden2 : 0 < sin 1 ^ 2 + (2 * t * (a - cos 1)) ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have ha : a = 6 / 5 := rfl
  have hc0 : 161 / 250 ≤ a - cos 1 := by rw [ha]; linarith
  have hc1 : a - cos 1 ≤ 7 / 10 := by rw [ha]; linarith
  have hQ : 161 / 250 * (4 / 5) ≤ (a - cos 1) * sin 1 :=
    mul_le_mul hc0 hs8 (by norm_num) (by linarith)
  have hc2 : (a - cos 1) ^ 2 ≤ 49 / 100 := by nlinarith
  have htc : (2 * t * (a - cos 1)) ^ 2 ≤ 121 / 100 * (49 / 100) := by
    rw [mul_pow, mul_pow]
    have := mul_le_mul ht2 hc2 (sq_nonneg _) (by norm_num)
    nlinarith
  have hs2 : sin 1 ^ 2 ≤ 3 / 4 := by nlinarith
  set Q := (a - cos 1) * sin 1 with hQdef
  set P := sin 1 ^ 2 + (2 * t * (a - cos 1)) ^ 2 with hPdef
  set C := cos (2 * t)
  have hg039 : 1 / 100 ≤ Q * (a ^ 2 + 1 - 2 * a * (39 / 100)) - (1 - a * (39 / 100)) * P := by
    rw [ha]; linarith
  have hg1 : 1 / 100 ≤ Q * (a ^ 2 + 1 - 2 * a * 1) - (1 - a * 1) * P := by
    rw [ha]; nlinarith
  have hid : Q * (a ^ 2 + 1 - 2 * a * C) - (1 - a * C) * P =
      ((1 - C) * (Q * (a ^ 2 + 1 - 2 * a * (39 / 100)) - (1 - a * (39 / 100)) * P) +
        (C - 39 / 100) * (Q * (a ^ 2 + 1 - 2 * a * 1) - (1 - a * 1) * P)) / (61 / 100) := by
    ring
  have h1 := mul_le_mul_of_nonneg_left hg039 (by linarith : (0 : ℝ) ≤ 1 - C)
  have h2 := mul_le_mul_of_nonneg_left hg1 (by linarith : (0 : ℝ) ≤ C - 39 / 100)
  have hpos : 0 < Q * (a ^ 2 + 1 - 2 * a * C) - (1 - a * C) * P := by
    rw [hid]; apply div_pos _ (by norm_num); nlinarith
  have e : (a - C) ^ 2 + sin (2 * t) ^ 2 = a ^ 2 + 1 - 2 * a * C := by
    linear_combination hSC
  have eQ : 2 * (a - cos 1) * sin 1 = 2 * Q := by rw [hQdef]; ring
  rw [e, eQ]
  linarith

/-- Near the first corner `θ = 1/2`, `ψK` is the `min` of the band and hole branches. -/
theorem ψK_eq_min {θ : ℝ} (h : θ ∈ Icc (9 / 20) (11 / 20)) : ψK θ = min (ψBand θ) (ψHole θ) := by
  have hpi := pi_gt_three
  have hmono : StrictMonoOn (fun x => ψBand x - ψHole x) (Icc (9 / 20) (11 / 20)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ((contDiff_ψBand.continuous.sub
      contDiff_ψHole.continuous).continuousOn) fun x hx => ?_
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x => ψBand x - ψHole x) _ x :=
      (hasDerivAt_ψBand x).sub (hasDerivAt_ψHole x)
    rw [hd.deriv, sub_pos]
    exact deriv_gap (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have h0 : ψBand (1 / 2) = ψHole (1 / 2) := by
    rw [← ψK_band ⟨by norm_num, le_refl _⟩, ← ψK_hole ⟨le_refl _, by linarith⟩]
  have hmem : (1 / 2 : ℝ) ∈ Icc (9 / 20 : ℝ) (11 / 20) := ⟨by norm_num, by norm_num⟩
  rcases le_total θ (1 / 2) with ht | ht
  · rw [ψK_band ⟨by linarith [h.1], ht⟩]
    have := hmono.monotoneOn h hmem ht
    simp only [h0, sub_self] at this
    exact (min_eq_left (by linarith)).symm
  · rw [ψK_hole ⟨ht, by linarith [h.2]⟩]
    have := hmono.monotoneOn hmem h ht
    simp only [h0, sub_self] at this
    exact (min_eq_right (by linarith)).symm

/-- Near the second corner `θ = π - 1/2`, `ψK` is the `max` of the hole branch and the shifted
band branch `ψBand (θ - π) + π`. -/
theorem ψK_eq_max {θ : ℝ} (h : θ ∈ Icc (π - 11 / 20) (π - 9 / 20)) :
    ψK θ = max (ψHole θ) (ψBand (θ - π) + π) := by
  have hpi := pi_gt_three
  have hmono : StrictMonoOn (fun x => ψBand (x - π) + π - ψHole x)
      (Icc (π - 11 / 20) (π - 9 / 20)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun x hx => ?_
    · exact (((contDiff_ψBand.continuous.comp (continuous_sub_right π)).add
        continuous_const).sub contDiff_ψHole.continuous).continuousOn
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun x => ψBand (x - π) + π - ψHole x) _ x :=
      (((hasDerivAt_ψBand (x - π)).comp_sub_const x π).add_const π).sub (hasDerivAt_ψHole x)
    rw [hd.deriv, sub_pos]
    have hg := deriv_gap (t := x - π) (abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have ec : cos (2 * (x - π)) = cos (2 * x) := by
      rw [show 2 * (x - π) = 2 * x - 2 * π by ring, cos_sub_two_pi]
    have es : sin (2 * (x - π)) = sin (2 * x) := by
      rw [show 2 * (x - π) = 2 * x - 2 * π by ring, sin_sub_two_pi]
    rwa [ec, es] at hg
  have h0 : ψBand (π - 1 / 2 - π) + π - ψHole (π - 1 / 2) = 0 := by
    rw [show π - 1 / 2 - π = -(1 / 2) by ring, ← ψK_band ⟨le_refl _, by norm_num⟩,
      ← ψK_hole ⟨by linarith, le_refl _⟩, ← ψK_add_pi, show -(1 / 2) + π = π - 1 / 2 by ring,
      sub_self]
  have hmem : π - 1 / 2 ∈ Icc (π - 11 / 20) (π - 9 / 20) := ⟨by linarith, by linarith⟩
  rcases le_total θ (π - 1 / 2) with ht | ht
  · rw [ψK_hole ⟨by linarith [h.1], ht⟩]
    have := hmono.monotoneOn h hmem ht
    rw [h0] at this
    exact (max_eq_left (by linarith)).symm
  · rw [ψK_eq_sub_pi, ψK_band ⟨by linarith, by linarith [h.2]⟩]
    have := hmono.monotoneOn hmem h ht
    rw [h0] at this
    exact (max_eq_right (by linarith)).symm

end PantsTrace

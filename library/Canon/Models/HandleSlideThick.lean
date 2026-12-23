import Canon.Models.ThickHalfPlane
import Canon.Skein.Module.Basic

noncomputable section

open Set unitInterval ThickHalfPlane
open scoped Manifold ContDiff

namespace HandleSlideThick

attribute [local instance] secondCountableTopology_halfPlane fact_finrank_thick

/-- The point of `H² × [-1,1]` with plane coordinates `(x, y)` (`x₁ = x/2`, `x₀ = 1 + y/2`, cut
at `0`) at height `h`. -/
def pt (x y : ℝ) (h : Icc (-1 : ℝ) 1) : Thick :=
  (⟨(max 0 (1 + y / 2)) • e0 + (x / 2) • e1, by
      change 0 ≤ ((max 0 (1 + y / 2)) • e0 + (x / 2) • e1) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_zero, e1_zero, mul_one,
        mul_zero, add_zero]
      exact le_max_left _ _⟩, h)

/-- `pt` is continuous in its three arguments. -/
theorem continuous_pt : Continuous fun q : ℝ × ℝ × Icc (-1 : ℝ) 1 => pt q.1 q.2.1 q.2.2 :=
  Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _) (by fun_prop)

/-- The coordinates of `pt x y h`. -/
theorem pt_coords (x y : ℝ) (h : Icc (-1 : ℝ) 1) :
    (pt x y h).1.val 0 = max 0 (1 + y / 2) ∧ (pt x y h).1.val 1 = x / 2 ∧ (pt x y h).2 = h := by
  refine ⟨?_, ?_, rfl⟩ <;>
    simp [pt, e0, e1]

/-- `pt` is injective where `y ≥ -2`. -/
theorem pt_inj {x y x' y' : ℝ} {h h' : Icc (-1 : ℝ) 1} (hy : -2 ≤ y) (hy' : -2 ≤ y')
    (e : pt x y h = pt x' y' h') : x = x' ∧ y = y' ∧ h = h' := by
  have h0 := congrArg (fun q : Thick => q.1.val 0) e
  have h1 := congrArg (fun q : Thick => q.1.val 1) e
  have h2 := congrArg Prod.snd e
  simp only [(pt_coords _ _ _).1, (pt_coords _ _ _).2.1] at h0 h1
  rw [max_eq_right (by linarith), max_eq_right (by linarith)] at h0
  exact ⟨by linarith, by linarith, h2⟩

/-- The height `0`. -/
def h0 : Icc (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩

/-- The height `(t - ½)/4` of the thickening parameter `t`. -/
def hgt (t : I) : Icc (-1 : ℝ) 1 :=
  ⟨((t : ℝ) - 1 / 2) / 4, by linarith [t.2.1], by linarith [t.2.2]⟩

/-- The ribbon's own height is `0`. -/
theorem hgt_half : hgt ⟨1 / 2, by norm_num, by norm_num⟩ = h0 := by
  apply Subtype.ext
  simp [hgt, h0]

/-- `hgt` is injective. -/
theorem hgt_inj {t t' : I} (e : hgt t = hgt t') : t = t' := by
  have := congrArg Subtype.val e
  simp only [hgt] at this
  exact Subtype.ext (by linarith)

/-- The radius `(w + ½)/2 ∈ [¼, ¾]` of the width parameter `w`. -/
def rad (w : I) : ℝ := ((w : ℝ) + 1 / 2) / 2

/-- The radius is positive. -/
theorem rad_pos (w : I) : 0 < rad w := by
  unfold rad; linarith [w.2.1]

/-- The radius is at most `¾`. -/
theorem rad_le (w : I) : rad w ≤ 3 / 4 := by
  unfold rad; linarith [w.2.2]

/-- On the ribbon the radius is `(3 + 2s)/8 ∈ [3/8, 5/8]`. -/
theorem rad_band (s : I) : rad (FramedLink.band s) = (3 + 2 * (s : ℝ)) / 8 := by
  simp only [rad, FramedLink.band]
  ring

/-- The radius is injective. -/
theorem rad_inj {w w' : I} (e : rad w = rad w') : w = w' := by
  unfold rad at e
  exact Subtype.ext (by linarith)

/-- The sup-norm `max |Re z| |Im z|` of a point of the circle. -/
def sqn (z : Circle) : ℝ := max |(z : ℂ).re| |(z : ℂ).im|

/-- `Re² + Im² = 1` on the circle. -/
theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Circle.normSq_coe]

/-- The sup-norm is positive on the circle. -/
theorem sqn_pos (z : Circle) : 0 < sqn z := by
  have := re_sq_add_im_sq z
  unfold sqn
  by_contra hc
  rw [not_lt] at hc
  have h1 : |(z : ℂ).re| = 0 := le_antisymm ((le_max_left _ _).trans hc) (abs_nonneg _)
  have h2 : |(z : ℂ).im| = 0 := le_antisymm ((le_max_right _ _).trans hc) (abs_nonneg _)
  rw [abs_eq_zero] at h1 h2
  rw [h1, h2] at this
  norm_num at this

/-- The first coordinate of the radial projection of the circle onto the square `∂[-1,1]²`. -/
def sqx (z : Circle) : ℝ := (z : ℂ).re / sqn z

/-- The second coordinate of the radial projection of the circle onto the square `∂[-1,1]²`. -/
def sqy (z : Circle) : ℝ := (z : ℂ).im / sqn z

/-- `sqx` is continuous. -/
theorem continuous_sqx : Continuous sqx :=
  Continuous.div (by fun_prop) (by unfold sqn; fun_prop) fun z => (sqn_pos z).ne'

/-- `sqy` is continuous. -/
theorem continuous_sqy : Continuous sqy :=
  Continuous.div (by fun_prop) (by unfold sqn; fun_prop) fun z => (sqn_pos z).ne'

/-- The radial projection lands on the square: `max |sqx z| |sqy z| = 1`. -/
theorem max_sq (z : Circle) : max |sqx z| |sqy z| = 1 := by
  have hp := sqn_pos z
  unfold sqx sqy
  rw [abs_div, abs_div, abs_of_pos hp, max_div_div_right hp.le]
  exact div_self hp.ne'

/-- The radial projection is injective. -/
theorem sq_inj {z z' : Circle} (hx : sqx z = sqx z') (hy : sqy z = sqy z') : z = z' := by
  have hp := sqn_pos z
  have hp' := sqn_pos z'
  have e1 := re_sq_add_im_sq z
  have e2 := re_sq_add_im_sq z'
  simp only [sqx, sqy] at hx hy
  rw [div_eq_div_iff hp.ne' hp'.ne'] at hx hy
  set t := sqn z / sqn z' with ht
  have hre : (z : ℂ).re = t * (z' : ℂ).re := by
    rw [ht]; field_simp; linarith
  have him : (z : ℂ).im = t * (z' : ℂ).im := by
    rw [ht]; field_simp; linarith
  have tpos : 0 < t := div_pos hp hp'
  have t1 : t = 1 := by
    rw [hre, him] at e1
    have : t * t = 1 := by nlinarith
    nlinarith
  apply Circle.ext
  apply Complex.ext
  · rw [hre, t1, one_mul]
  · rw [him, t1, one_mul]

/-- A radius and a point of the square are read back from the scaled point. -/
theorem radial_inj {ρ ρ' : ℝ} {z z' : Circle} (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hx : ρ * sqx z = ρ' * sqx z') (hy : ρ * sqy z = ρ' * sqy z') : ρ = ρ' ∧ z = z' := by
  have hm : max |ρ * sqx z| |ρ * sqy z| = ρ := by
    rw [abs_mul, abs_mul, abs_of_pos hρ, ← mul_max_of_nonneg _ _ hρ.le, max_sq, mul_one]
  have hm' : max |ρ' * sqx z'| |ρ' * sqy z'| = ρ' := by
    rw [abs_mul, abs_mul, abs_of_pos hρ', ← mul_max_of_nonneg _ _ hρ'.le, max_sq, mul_one]
  have e : ρ = ρ' := by rw [← hm, ← hm', hx, hy]
  subst e
  exact ⟨rfl, sq_inj (mul_left_cancel₀ hρ.ne' hx) (mul_left_cancel₀ hρ.ne' hy)⟩

/-- Every point `(a, b)` of the square `max |a| |b| = 1` is the radial projection of the point
`exp (i arg (a + b i))` of the circle. -/
theorem sq_surj {a b : ℝ} (h : max |a| |b| = 1) :
    sqx (Circle.exp (Complex.arg ⟨a, b⟩)) = a ∧ sqy (Circle.exp (Complex.arg ⟨a, b⟩)) = b := by
  set w : ℂ := ⟨a, b⟩ with hw
  have hw0 : w ≠ 0 := by
    intro h0
    have ha : a = 0 := congrArg Complex.re h0
    have hb : b = 0 := congrArg Complex.im h0
    rw [ha, hb] at h
    norm_num at h
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hc : ((Circle.exp (Complex.arg w)) : ℂ) = w / (‖w‖ : ℂ) := by
    have := Complex.norm_mul_exp_arg_mul_I w
    rw [Circle.coe_exp, eq_div_iff (Complex.ofReal_ne_zero.2 hn.ne'), mul_comm]
    exact this
  have hre : ((Circle.exp (Complex.arg w)) : ℂ).re = a / ‖w‖ := by
    rw [hc, Complex.div_ofReal_re]
  have him : ((Circle.exp (Complex.arg w)) : ℂ).im = b / ‖w‖ := by
    rw [hc, Complex.div_ofReal_im]
  have hs : sqn (Circle.exp (Complex.arg w)) = 1 / ‖w‖ := by
    unfold sqn
    rw [hre, him, abs_div, abs_div, abs_of_pos hn, max_div_div_right hn.le, h]
  unfold sqx sqy
  rw [hs, hre, him]
  constructor <;> field_simp

/-- The real part of `exp (i t)` is `cos t`. -/
theorem re_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of `exp (i t)` is `sin t`. -/
theorem im_exp (t : ℝ) : ((Circle.exp t : Circle) : ℂ).im = Real.sin t := by
  simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- `cos (2t) = cos² t - sin² t`. -/
theorem cos_two_mul_eq (t : ℝ) : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := by
  rw [Real.cos_two_mul]
  linarith [Real.cos_sq_add_sin_sq t]

/-- The right half of the circle is the arc `[-π/2, π/2]`. -/
theorem exp_image_right :
    Circle.exp '' Icc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi) =
      {z : Circle | 0 ≤ (z : ℂ).re} := by
  ext z
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    show 0 ≤ ((Circle.exp t : Circle) : ℂ).re
    rw [re_exp]
    exact Real.cos_nonneg_of_mem_Icc ⟨h1, by linarith⟩
  · intro hz
    have h := Complex.abs_arg_le_pi_div_two_iff.2 hz
    rw [abs_le] at h
    exact ⟨Complex.arg z, ⟨h.1, by linarith [h.2]⟩, Circle.exp_arg z⟩

/-- The top quarter of the circle is the arc `[π/4, 3π/4]`. -/
theorem exp_image_top :
    Circle.exp '' Icc (Real.pi / 4) (Real.pi / 4 + Real.pi / 2) =
      {z : Circle | |(z : ℂ).re| ≤ (z : ℂ).im} := by
  have hpi := Real.pi_pos
  ext z
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    show |((Circle.exp t : Circle) : ℂ).re| ≤ ((Circle.exp t : Circle) : ℂ).im
    rw [re_exp, im_exp]
    have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc : Real.cos (2 * t) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [cos_two_mul_eq] at hc
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (Real.cos t + Real.sin t)],
      by nlinarith [sq_nonneg (Real.cos t - Real.sin t)]⟩
  · intro hz
    have hz' : |(z : ℂ).re| ≤ (z : ℂ).im := hz
    set t := Complex.arg z with ht
    have ez : Circle.exp t = z := Circle.exp_arg z
    have hc : Real.cos t = (z : ℂ).re := by rw [← ez, re_exp]
    have hs : Real.sin t = (z : ℂ).im := by rw [← ez, im_exp]
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    rw [← ht] at h1 h2
    have hsn : 0 ≤ Real.sin t := by rw [hs]; exact (abs_nonneg _).trans hz'
    have t0 : 0 ≤ t := by
      by_contra hneg
      have := Real.sin_neg_of_neg_of_neg_pi_lt (not_le.1 hneg) h1
      linarith
    have hsq : Real.cos t ^ 2 ≤ Real.sin t ^ 2 := by
      rw [hc, hs]
      nlinarith [abs_nonneg (z : ℂ).re, sq_abs (z : ℂ).re]
    have h2t : Real.cos (2 * t) ≤ 0 := by rw [cos_two_mul_eq]; linarith
    refine ⟨t, ⟨?_, ?_⟩, ez⟩
    · by_contra hlt
      have := Real.cos_pos_of_mem_Ioo (x := 2 * t) ⟨by linarith, by linarith [not_le.1 hlt]⟩
      linarith
    · by_contra hlt
      have := Real.cos_pos_of_mem_Ioo (x := 2 * t - 2 * Real.pi)
        ⟨by linarith [not_le.1 hlt], by linarith⟩
      rw [Real.cos_sub_two_pi] at this
      linarith

/-- The bottom quarter of the circle is the arc `[-3π/4, -π/4]`. -/
theorem exp_image_bot :
    Circle.exp '' Icc (-(3 * Real.pi / 4)) (-(3 * Real.pi / 4) + Real.pi / 2) =
      {z : Circle | |(z : ℂ).re| ≤ -(z : ℂ).im} := by
  have hpi := Real.pi_pos
  ext z
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    show |((Circle.exp t : Circle) : ℂ).re| ≤ -((Circle.exp t : Circle) : ℂ).im
    rw [re_exp, im_exp]
    have hs : 0 ≤ -Real.sin t := by
      rw [← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hc : Real.cos (-(2 * t)) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_neg, cos_two_mul_eq] at hc
    exact abs_le.2 ⟨by nlinarith [sq_nonneg (Real.cos t + Real.sin t)],
      by nlinarith [sq_nonneg (Real.cos t - Real.sin t)]⟩
  · intro hz
    have hz' : |(z : ℂ).re| ≤ -(z : ℂ).im := hz
    set t := Complex.arg z with ht
    have ez : Circle.exp t = z := Circle.exp_arg z
    have hc : Real.cos t = (z : ℂ).re := by rw [← ez, re_exp]
    have hs : Real.sin t = (z : ℂ).im := by rw [← ez, im_exp]
    have h1 := Complex.neg_pi_lt_arg z
    have h2 := Complex.arg_le_pi z
    rw [← ht] at h1 h2
    have e1 := re_sq_add_im_sq z
    have hsn : 0 ≤ -Real.sin t := by rw [hs]; exact (abs_nonneg _).trans hz'
    have t0 : t ≤ 0 := by
      by_contra hpos
      rcases lt_or_eq_of_le h2 with hlt | heq
      · have := Real.sin_pos_of_pos_of_lt_pi (not_le.1 hpos) hlt
        linarith
      · have him : (z : ℂ).im = 0 := by rw [← hs, heq, Real.sin_pi]
        have hre : (z : ℂ).re = 0 := by
          rw [him, neg_zero] at hz'
          exact abs_nonpos_iff.1 hz'
        rw [him, hre] at e1
        norm_num at e1
    have hsq : Real.cos t ^ 2 ≤ Real.sin t ^ 2 := by
      rw [hc, hs]
      nlinarith [abs_nonneg (z : ℂ).re, sq_abs (z : ℂ).re]
    have h2t : Real.cos (2 * t) ≤ 0 := by rw [cos_two_mul_eq]; linarith
    refine ⟨t, ⟨?_, ?_⟩, ez⟩
    · by_contra hlt
      have := Real.cos_pos_of_mem_Ioo (x := 2 * t + 2 * Real.pi)
        ⟨by linarith, by linarith [not_le.1 hlt]⟩
      rw [Real.cos_add_two_pi] at this
      linarith
    · by_contra hlt
      have := Real.cos_pos_of_mem_Ioo (x := 2 * t) ⟨by linarith [not_le.1 hlt], by linarith⟩
      linarith

/-- A point `(u, v)` of the square `∂[-1,1]²`. -/
def OnSq (u v : ℝ) : Prop := |u| ≤ 1 ∧ |v| ≤ 1 ∧ (|u| = 1 ∨ |v| = 1)

/-- The radial projection of the circle lands on the square. -/
theorem onSq_sq (z : Circle) : OnSq (sqx z) (sqy z) := by
  have h := max_sq z
  refine ⟨h ▸ le_max_left _ _, h ▸ le_max_right _ _, ?_⟩
  rcases max_choice |sqx z| |sqy z| with e | e <;> rw [e] at h
  · exact Or.inl h
  · exact Or.inr h

/-- The weight `max (1 - |v|) |v| ≥ ½`. -/
def nv (v : ℝ) : ℝ := max (1 - |v|) |v|

/-- The weight is positive. -/
theorem nv_pos (v : ℝ) : 0 < nv v := by
  unfold nv
  rcases le_total (1 - |v|) |v| with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- The first plane coordinate of the long frame: `u (1 + ρ (1 - |v|)/n(v))`. -/
def sx (u v ρ : ℝ) : ℝ := u * (1 + ρ * (1 - |v|) / nv v)

/-- The second plane coordinate of the long frame: `ρ v / n(v)`. -/
def sy (v ρ : ℝ) : ℝ := ρ * v / nv v

/-- On the top and bottom sides `|v| = 1` the long frame is the segment `(u, ρ v)`. -/
theorem sx_sy_of_abs_v {u v ρ : ℝ} (hv : |v| = 1) : sx u v ρ = u ∧ sy v ρ = ρ * v := by
  have hn : nv v = 1 := by unfold nv; rw [hv]; norm_num
  unfold sx sy
  rw [hn, hv]
  constructor <;> ring

/-- On the sides `|u| = 1`, `|sx| = 1 + ρ (1 - |v|)/n(v)`. -/
theorem abs_sx_of_abs_u {u v ρ : ℝ} (hu : |u| = 1) (hv : |v| ≤ 1) (hρ : 0 < ρ) :
    |sx u v ρ| = 1 + ρ * (1 - |v|) / nv v := by
  unfold sx
  have : 0 ≤ ρ * (1 - |v|) / nv v := div_nonneg (mul_nonneg hρ.le (by linarith)) (nv_pos v).le
  rw [abs_mul, hu, one_mul, abs_of_pos (by linarith)]

/-- `|sy| = ρ |v| / n(v)`. -/
theorem abs_sy {v ρ : ℝ} (hρ : 0 < ρ) : |sy v ρ| = ρ * |v| / nv v := by
  unfold sy
  rw [abs_div, abs_mul, abs_of_pos hρ, abs_of_pos (nv_pos v)]

/-- The long frame at radius `ρ` is the level `max (|x| - 1) |y| = ρ`. -/
theorem slid_rad {u v ρ : ℝ} (h : OnSq u v) (hρ : 0 < ρ) :
    max (|sx u v ρ| - 1) |sy v ρ| = ρ := by
  obtain ⟨hu1, hv1, huv⟩ := h
  by_cases hv : |v| = 1
  · obtain ⟨e1, e2⟩ := sx_sy_of_abs_v (u := u) (ρ := ρ) hv
    rw [e1, e2, abs_mul, abs_of_pos hρ, hv, mul_one]
    exact max_eq_right (by linarith)
  · have hu : |u| = 1 := huv.resolve_right hv
    rw [abs_sx_of_abs_u hu hv1 hρ, abs_sy hρ, add_sub_cancel_left, max_div_div_right
      (nv_pos v).le, ← mul_max_of_nonneg _ _ hρ.le]
    exact mul_div_cancel_right₀ ρ (nv_pos v).ne'

/-- The long frame meets the strip `|x| ≤ 1` exactly on the top and bottom sides. -/
theorem abs_sx_le_iff {u v ρ : ℝ} (h : OnSq u v) (hρ : 0 < ρ) :
    |sx u v ρ| ≤ 1 ↔ |v| = 1 := by
  obtain ⟨hu1, hv1, huv⟩ := h
  constructor
  · intro hx
    by_contra hv
    have hu : |u| = 1 := huv.resolve_right hv
    rw [abs_sx_of_abs_u hu hv1 hρ] at hx
    have : 0 < ρ * (1 - |v|) / nv v :=
      div_pos (mul_pos hρ (by have := lt_of_le_of_ne hv1 hv; linarith)) (nv_pos v)
    linarith
  · intro hv
    rw [(sx_sy_of_abs_v (u := u) (ρ := ρ) hv).1]
    exact hu1

/-- The long frame is injective in the point of the square and the radius. -/
theorem slid_inj {u v ρ u' v' ρ' : ℝ} (h : OnSq u v) (h' : OnSq u' v') (hρ : 0 < ρ)
    (hρ' : 0 < ρ') (ex : sx u v ρ = sx u' v' ρ') (ey : sy v ρ = sy v' ρ') :
    u = u' ∧ v = v' ∧ ρ = ρ' := by
  have er : ρ = ρ' := by rw [← slid_rad h hρ, ← slid_rad h' hρ', ex, ey]
  subst er
  have hiff : |v| = 1 ↔ |v'| = 1 := by
    rw [← abs_sx_le_iff h hρ, ← abs_sx_le_iff h' hρ, ex]
  by_cases hv : |v| = 1
  · have hv' := hiff.1 hv
    obtain ⟨a1, a2⟩ := sx_sy_of_abs_v (u := u) (ρ := ρ) hv
    obtain ⟨b1, b2⟩ := sx_sy_of_abs_v (u := u') (ρ := ρ) hv'
    rw [a1, b1] at ex
    rw [a2, b2] at ey
    exact ⟨ex, mul_left_cancel₀ hρ.ne' ey, rfl⟩
  · have hv' : ¬ |v'| = 1 := fun e => hv (hiff.2 e)
    have hu : |u| = 1 := h.2.2.resolve_right hv
    have hu' : |u'| = 1 := h'.2.2.resolve_right hv'
    have hn := nv_pos v
    have hn' := nv_pos v'
    have hA : 0 ≤ ρ * (1 - |v|) / nv v := div_nonneg (mul_nonneg hρ.le (by linarith [h.2.1])) hn.le
    have hA' : 0 ≤ ρ * (1 - |v'|) / nv v' :=
      div_nonneg (mul_nonneg hρ.le (by linarith [h'.2.1])) hn'.le
    have euu : u = u' := by
      unfold sx at ex
      rcases (abs_eq zero_le_one).1 hu with e | e <;>
        rcases (abs_eq zero_le_one).1 hu' with e' | e' <;> rw [e, e'] at ex ⊢ <;>
        first | rfl | (exfalso; linarith)
    subst euu
    have hu0 : u ≠ 0 := by intro e; rw [e] at hu; norm_num at hu
    unfold sx at ex
    have eA : (1 - |v|) / nv v = (1 - |v'|) / nv v' := by
      have := mul_left_cancel₀ hu0 ex
      have : ρ * ((1 - |v|) / nv v) = ρ * ((1 - |v'|) / nv v') := by
        rw [← mul_div_assoc, ← mul_div_assoc]; linarith
      exact mul_left_cancel₀ hρ.ne' this
    have eB : v / nv v = v' / nv v' := by
      unfold sy at ey
      rw [mul_div_assoc, mul_div_assoc] at ey
      exact mul_left_cancel₀ hρ.ne' ey
    have eC : |v| / nv v = |v'| / nv v' := by
      rw [← abs_of_pos hn, ← abs_of_pos hn', ← abs_div, ← abs_div, eB]
    have en : 1 / nv v = 1 / nv v' := by
      have e1 : 1 / nv v = (1 - |v|) / nv v + |v| / nv v := by field_simp; ring
      have e2 : 1 / nv v' = (1 - |v'|) / nv v' + |v'| / nv v' := by field_simp; ring
      rw [e1, e2, eA, eC]
    have en' : nv v = nv v' := by
      have := congrArg (fun x => 1 / x) en
      simpa using this
    rw [en'] at eB
    exact ⟨rfl, (div_left_inj' hn'.ne').1 eB, rfl⟩

/-- Every point of the level `max (|x| - 1) |y| = ρ` lies on the long frame. -/
theorem slid_surj {x y ρ : ℝ} (hρ : 0 < ρ) (h : max (|x| - 1) |y| = ρ) :
    ∃ u v, OnSq u v ∧ sx u v ρ = x ∧ sy v ρ = y := by
  by_cases hx : |x| ≤ 1
  · have hy : |y| = ρ := by
      rcases max_choice (|x| - 1) |y| with e | e <;> rw [e] at h
      · linarith
      · exact h
    have hv : |y / ρ| = 1 := by rw [abs_div, hy, abs_of_pos hρ, div_self hρ.ne']
    refine ⟨x, y / ρ, ⟨hx, hv.le, Or.inr hv⟩, ?_⟩
    obtain ⟨a1, a2⟩ := sx_sy_of_abs_v (u := x) (ρ := ρ) hv
    rw [a1, a2]
    exact ⟨rfl, by field_simp⟩
  · have hx1 : 1 < |x| := not_le.1 hx
    have hxpos : 0 < |x| := by linarith
    set a := (|x| - 1) / ρ with ha
    set b := y / ρ with hb
    have ha0 : 0 ≤ a := div_nonneg (by linarith) hρ.le
    have hab : max a |b| = 1 := by
      rw [ha, hb, abs_div, abs_of_pos hρ, max_div_div_right hρ.le, h, div_self hρ.ne']
    have hs : 1 ≤ a + |b| := by
      rcases max_choice a |b| with e | e <;> rw [e] at hab <;> linarith [abs_nonneg b]
    have hs0 : 0 < a + |b| := by linarith
    set v := b / (a + |b|) with hv
    have habs : |v| = |b| / (a + |b|) := by rw [hv, abs_div, abs_of_pos hs0]
    have hv1 : |v| ≤ 1 := by rw [habs, div_le_one hs0]; linarith
    have h1v : 1 - |v| = a / (a + |b|) := by rw [habs]; field_simp; ring
    have hnv : nv v = 1 / (a + |b|) := by
      unfold nv
      rw [h1v, habs, max_div_div_right hs0.le, hab]
    have hu : abs (x / abs x) = 1 := by rw [abs_div, abs_abs, div_self hxpos.ne']
    refine ⟨x / abs x, v, ⟨hu.le, hv1, Or.inl hu⟩, ?_, ?_⟩
    · have hs1 : a + |b| ≠ 0 := hs0.ne'
      have e1 : ρ * (a / (a + |b|)) / (1 / (a + |b|)) = ρ * a := by field_simp
      have e : ρ * (a / (a + |b|)) / (1 / (a + |b|)) = |x| - 1 := by
        rw [e1, ha]; field_simp
      unfold sx
      rw [h1v, hnv, e, add_sub_cancel]
      exact div_mul_cancel₀ x hxpos.ne'
    · have hs1 : a + |b| ≠ 0 := hs0.ne'
      have e : ρ * v / (1 / (a + |b|)) = ρ * b := by
        rw [hv]; field_simp
      unfold sy
      rw [hnv, e, hb]
      field_simp

/-- A point of the square read off a positive multiple of it. -/
theorem sq_of_re_im {z : Circle} {α a b : ℝ} (hα : 0 < α) (h : max |a| |b| = 1)
    (hre : (z : ℂ).re = α * a) (him : (z : ℂ).im = α * b) : sqx z = a ∧ sqy z = b := by
  have hs : sqn z = α := by
    unfold sqn
    rw [hre, him, abs_mul, abs_mul, abs_of_pos hα, ← mul_max_of_nonneg _ _ hα.le, h, mul_one]
  unfold sqx sqy
  rw [hs, hre, him]
  exact ⟨by field_simp, by field_simp⟩

/-- The sign of `sqx z` is that of `Re z`. -/
theorem sqx_nonneg_iff (z : Circle) : 0 ≤ sqx z ↔ 0 ≤ (z : ℂ).re := by
  unfold sqx
  rw [le_div_iff₀ (sqn_pos z), zero_mul]

/-- The scaled square `max |a| |b| ∈ [3/8, 5/8]` is swept by the radii `[3/8, 5/8]`; under the
condition `R`, its right half `a ≥ 0` by the right half of the circle. -/
theorem radial_iff (a b : ℝ) (R : Prop) :
    (∃ z : Circle, ∃ ρ : ℝ, 3 / 8 ≤ ρ ∧ ρ ≤ 5 / 8 ∧ (R → 0 ≤ (z : ℂ).re) ∧
      a = ρ * sqx z ∧ b = ρ * sqy z) ↔
    ((R → 0 ≤ a) ∧ 3 / 8 ≤ max |a| |b| ∧ max |a| |b| ≤ 5 / 8) := by
  constructor
  · rintro ⟨z, ρ, h1, h2, hz, rfl, rfl⟩
    have hρ : 0 < ρ := by linarith
    have hm : max |ρ * sqx z| |ρ * sqy z| = ρ := by
      rw [abs_mul, abs_mul, abs_of_pos hρ, ← mul_max_of_nonneg _ _ hρ.le, max_sq, mul_one]
    refine ⟨fun r => mul_nonneg hρ.le ((sqx_nonneg_iff z).2 (hz r)), ?_, ?_⟩ <;> rw [hm] <;>
      assumption
  · rintro ⟨ha, h1, h2⟩
    set ρ := max |a| |b| with hρdef
    have hρ : 0 < ρ := by linarith
    have hsq : max |a / ρ| |b / ρ| = 1 := by
      rw [abs_div, abs_div, abs_of_pos hρ, max_div_div_right hρ.le, div_self hρ.ne']
    obtain ⟨e1, e2⟩ := sq_surj hsq
    refine ⟨Circle.exp (Complex.arg ⟨a / ρ, b / ρ⟩), ρ, h1, h2, fun r => ?_, ?_, ?_⟩
    · rw [← sqx_nonneg_iff, e1]
      exact div_nonneg (ha r) hρ.le
    · rw [e1]; field_simp
    · rw [e2]; field_simp

/-- The flat copy, at height `0`, of a set of plane points. -/
def flat (S : Set (ℝ × ℝ)) : Set Thick := (fun q : ℝ × ℝ => pt q.1 q.2 h0) '' S

/-- A flat point lies in a flat set exactly when its plane point does (for `y ≥ -2`). -/
theorem pt_mem_flat {S : Set (ℝ × ℝ)} (hS : ∀ q ∈ S, -2 ≤ q.2) {x y : ℝ} (hy : -2 ≤ y)
    {h : Icc (-1 : ℝ) 1} : pt x y h ∈ flat S ↔ h = h0 ∧ (x, y) ∈ S := by
  constructor
  · rintro ⟨q, hq, e⟩
    obtain ⟨e1, e2, e3⟩ := pt_inj (hS q hq) hy e
    subst e1 e2
    exact ⟨e3.symm, hq⟩
  · rintro ⟨rfl, hq⟩
    exact ⟨(x, y), hq, rfl⟩

/-- Two flat sets are equal when their plane sets are. -/
theorem flat_congr {S T : Set (ℝ × ℝ)} (h : ∀ q, q ∈ S ↔ q ∈ T) : flat S = flat T := by
  rw [Set.ext h]

/-- The cube chart `p ↦ ((p_y/2 + 1, p_x/2), p_z/2)` of `H² × [-1,1]`: the affine chart
`aff 0 1` on the half-size ball. -/
def beta : C(SkeinCube, Thick) := (aff 0 1).comp SkeinCube.halfBall

/-- The cube chart reads the cube point `p` as the plane point `(p_x, p_y)` at height `p_z/2`. -/
theorem beta_apply (p : SkeinCube) :
    beta p = pt p.1.1 p.1.2.1 ⟨p.1.2.2 / 2, by linarith [(cube_bounds p).2.2.1],
      by linarith [(cube_bounds p).2.2.2.2.2]⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_bounds p
  obtain ⟨e₀, e₁, e₂⟩ := aff_coord 0 1 (SkeinCube.halfBall p)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · ext i
    fin_cases i
    · refine e₀.trans ?_
      simp [pt, SkeinCube.halfBall, max_eq_right (show 0 ≤ 1 + p.1.2.1 / 2 by linarith)]
      ring
    · refine e₁.trans ?_
      simp [pt, SkeinCube.halfBall]
      ring
  · refine e₂.trans ?_
    simp [pt, SkeinCube.halfBall]
    ring

/-- On the middle plane `p_z = 0` the cube chart reads `p` as the flat point `(p_x, p_y)`. -/
theorem beta_apply_flat (p : SkeinCube) (hz : p.1.2.2 = 0) : beta p = pt p.1.1 p.1.2.1 h0 := by
  rw [beta_apply]
  congr 1
  apply Subtype.ext
  show p.1.2.2 / 2 = (0 : ℝ)
  rw [hz]
  norm_num

/-- The cube chart is an oriented cube chart of `ThickHalfPlane.orientation`. -/
theorem beta_mem_orientedCharts :
    beta ∈ SkeinCube.orientedCharts (ThickHalfPlane.orientation) :=
  aff_comp_halfBall_mem 0 one_pos

/-- A flat point lies in the range of the cube chart exactly when its plane point lies in the
square `[-1,1]²`. -/
theorem pt_mem_range_beta {x y : ℝ} (hy : -2 ≤ y) :
    pt x y h0 ∈ range beta ↔ |x| ≤ 1 ∧ |y| ≤ 1 := by
  constructor
  · rintro ⟨p, e⟩
    rw [beta_apply] at e
    obtain ⟨e1, e2, -⟩ := pt_inj (by linarith [(cube_bounds p).2.1]) hy e
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_bounds p
    subst e1 e2
    exact ⟨abs_le.2 ⟨h1, h4⟩, abs_le.2 ⟨h2, h5⟩⟩
  · rintro ⟨hx, hy'⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy'
    refine ⟨⟨(x, y, 0), ⟨hx1, hy1, by norm_num⟩, ⟨hx2, hy2, by norm_num⟩⟩, ?_⟩
    rw [beta_apply]
    congr 1
    exact Subtype.ext (by simp [h0])

/-- The preimage under the cube chart of a flat set. -/
theorem preimage_beta_flat {S : Set (ℝ × ℝ)} (hS : ∀ q ∈ S, -2 ≤ q.2) :
    beta ⁻¹' flat S = {p | p.1.2.2 = 0 ∧ (p.1.1, p.1.2.1) ∈ S} := by
  ext p
  simp only [mem_preimage]
  rw [beta_apply, pt_mem_flat hS (by linarith [(cube_bounds p).2.1])]
  constructor
  · rintro ⟨e, hq⟩
    have := congrArg Subtype.val e
    simp only [h0] at this
    exact ⟨by linarith, hq⟩
  · rintro ⟨e, hq⟩
    exact ⟨Subtype.ext (by simp [h0, e]), hq⟩

/-- The image under the cube chart of a flat picture of the cube. -/
theorem image_beta_flat (Q : ℝ → ℝ → Prop) :
    beta '' {p : SkeinCube | p.1.2.2 = 0 ∧ Q p.1.1 p.1.2.1} =
      flat {q | |q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ Q q.1 q.2} := by
  ext x
  constructor
  · rintro ⟨p, ⟨hz, hq⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_bounds p
    refine ⟨(p.1.1, p.1.2.1), ⟨abs_le.2 ⟨h1, h4⟩, abs_le.2 ⟨h2, h5⟩, hq⟩, ?_⟩
    exact (beta_apply_flat p hz).symm
  · rintro ⟨q, ⟨hx, hy, hq⟩, rfl⟩
    obtain ⟨hx1, hx2⟩ := abs_le.1 hx
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    refine ⟨⟨(q.1, q.2, 0), ⟨hx1, hy1, by norm_num⟩, ⟨hx2, hy2, by norm_num⟩⟩, ⟨rfl, hq⟩, ?_⟩
    rw [beta_apply]
    congr 1
    exact Subtype.ext (by simp [h0])

/-- The radius is continuous. -/
theorem continuous_rad : Continuous rad := by
  unfold rad; fun_prop

/-- The height is continuous. -/
theorem continuous_hgt : Continuous hgt :=
  Continuous.subtype_mk (by fun_prop) _

/-- `|sqx z| ≤ 1`. -/
theorem abs_sqx_le (z : Circle) : |sqx z| ≤ 1 := (onSq_sq z).1

/-- `|sqy z| ≤ 1`. -/
theorem abs_sqy_le (z : Circle) : |sqy z| ≤ 1 := (onSq_sq z).2.1

/-- A scaled point of the square has `|ρ b| ≤ ρ`. -/
theorem abs_mul_le {ρ b : ℝ} (hρ : 0 < ρ) (hb : |b| ≤ 1) : |ρ * b| ≤ ρ := by
  rw [abs_mul, abs_of_pos hρ]
  exact mul_le_of_le_one_right hρ.le hb

/-- The bound `y ≥ -2` of the radial frames. -/
theorem neg_two_le_rad_sqy (w : I) (z : Circle) : -2 ≤ rad w * sqy z := by
  have := abs_le.1 ((abs_mul_le (rad_pos w) (abs_sqy_le z)).trans (rad_le w))
  linarith [this.1]

/-- The square frame of half-width `¼` around `(c, 0)`, flat at height `0`, read through the
circle as `(c + sg ρ sqx z, ρ sqy z)` (`sg = ±1` fixes the side of the circle that looks
towards `x = c + sg`). -/
def radLink (c sg : ℝ) (hsg : |sg| = 1) : FramedLink Thick where
  ι := Unit
  toFun _ := ⟨fun p => pt (c + sg * (rad p.2.1 * sqx p.1)) (rad p.2.1 * sqy p.1) (hgt p.2.2), by
    have c1 : Continuous fun p : Circle × I × I => rad p.2.1 :=
      continuous_rad.comp (continuous_fst.comp continuous_snd)
    have c2 : Continuous fun p : Circle × I × I => sqx p.1 := continuous_sqx.comp continuous_fst
    have c3 : Continuous fun p : Circle × I × I => sqy p.1 := continuous_sqy.comp continuous_fst
    have c4 : Continuous fun p : Circle × I × I => hgt p.2.2 :=
      continuous_hgt.comp (continuous_snd.comp continuous_snd)
    exact continuous_pt.comp ((continuous_const.add (continuous_const.mul (c1.mul c2))).prodMk
      ((c1.mul c3).prodMk c4))⟩
  injective := by
    rintro ⟨⟨⟩, z, w, t⟩ ⟨⟨⟩, z', w', t'⟩ e
    simp only [ContinuousMap.coe_mk] at e
    obtain ⟨e1, e2, e3⟩ :=
      pt_inj (neg_two_le_rad_sqy w z) (neg_two_le_rad_sqy w' z') e
    have hsg0 : sg ≠ 0 := by intro h; rw [h, abs_zero] at hsg; norm_num at hsg
    have e1' : rad w * sqx z = rad w' * sqx z' :=
      mul_left_cancel₀ hsg0 (add_left_cancel e1)
    obtain ⟨er, ez⟩ := radial_inj (rad_pos w) (rad_pos w') e1' e2
    rw [rad_inj er, ez, hgt_inj e3]

/-- The ribbon map of a radial frame. -/
theorem ribbonMap_radLink (c sg : ℝ) (hsg : |sg| = 1) (x : (radLink c sg hsg).ι × Circle × I) :
    (radLink c sg hsg).ribbonMap x =
      pt (c + sg * (rad (FramedLink.band x.2.2) * sqx x.2.1))
        (rad (FramedLink.band x.2.2) * sqy x.2.1) h0 := by
  simp only [FramedLink.ribbonMap, radLink, ContinuousMap.coe_mk]
  congr 1
  exact hgt_half

/-- The image under the ribbon map of a radial frame of the parameters over a set `Z` of the
circle that is the right half (under `R`) or all of it (without `R`). -/
theorem image_radLink (c sg : ℝ) (hsg : |sg| = 1) (Z : Set Circle) (R : Prop)
    (hZ : ∀ z, z ∈ Z ↔ (R → 0 ≤ (z : ℂ).re)) :
    (radLink c sg hsg).ribbonMap '' {x | x.1 = () ∧ x.2.1 ∈ Z} =
      flat {q | (R → 0 ≤ sg * (q.1 - c)) ∧ 3 / 8 ≤ max |sg * (q.1 - c)| |q.2| ∧
        max |sg * (q.1 - c)| |q.2| ≤ 5 / 8} := by
  have hsgsg : sg * sg = 1 := by rw [← abs_mul_abs_self, hsg, one_mul]
  ext y
  constructor
  · rintro ⟨⟨⟨⟩, z, s⟩, ⟨-, hz⟩, rfl⟩
    rw [ribbonMap_radLink]
    refine ⟨(c + sg * (rad (FramedLink.band s) * sqx z), rad (FramedLink.band s) * sqy z), ?_, rfl⟩
    have h := (radial_iff (sg * (c + sg * (rad (FramedLink.band s) * sqx z) - c))
      (rad (FramedLink.band s) * sqy z) R).1
      ⟨z, rad (FramedLink.band s), by rw [rad_band]; linarith [s.2.1],
        by rw [rad_band]; linarith [s.2.2], (hZ z).1 hz,
        by rw [add_sub_cancel_left, ← mul_assoc, hsgsg, one_mul], rfl⟩
    exact h
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨z, ρ, h1, h2, hz, ea, eb⟩ := (radial_iff _ _ R).2 hq
    refine ⟨((), z, ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩), ⟨rfl, (hZ z).2 hz⟩, ?_⟩
    have hr : rad (FramedLink.band ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩) = ρ := by
      rw [rad_band]; ring
    rw [ribbonMap_radLink]
    simp only [hr]
    congr 1
    · rw [← ea, ← mul_assoc, hsgsg, one_mul]; ring
    · exact eb.symm

/-- The ribbon of a radial frame is the flat square annulus `3/8 ≤ max |x - c| |y| ≤ 5/8`. -/
theorem ribbon_radLink (c sg : ℝ) (hsg : |sg| = 1) :
    (radLink c sg hsg).ribbon =
      flat {q | 3 / 8 ≤ max |q.1 - c| |q.2| ∧ max |q.1 - c| |q.2| ≤ 5 / 8} := by
  have h := image_radLink c sg hsg univ False (fun z => by simp)
  have e : (radLink c sg hsg).ribbon =
      (radLink c sg hsg).ribbonMap '' {x | x.1 = () ∧ x.2.1 ∈ univ} := by
    ext y
    constructor
    · rintro ⟨⟨⟩, θ, s, rfl⟩
      exact ⟨((), θ, s), ⟨rfl, mem_univ _⟩, rfl⟩
    · rintro ⟨⟨⟨⟩, θ, s⟩, -, rfl⟩
      exact ⟨(), θ, s, rfl⟩
  rw [e, h]
  apply flat_congr
  intro q
  simp only [mem_ofPred_eq, abs_mul, hsg, one_mul, IsEmpty.forall_iff, true_and]

/-- The ribbon map of a radial frame on the fibre over `exp (i t)`. -/
theorem image_fibre_radLink (c sg : ℝ) (hsg : |sg| = 1) (t : ℝ) :
    (radLink c sg hsg).ribbonMap '' (radLink c sg hsg).arcFibre () t =
      flat {q | ∃ ρ : ℝ, 3 / 8 ≤ ρ ∧ ρ ≤ 5 / 8 ∧
        q = (c + sg * (ρ * sqx (Circle.exp t)), ρ * sqy (Circle.exp t))} := by
  ext y
  constructor
  · rintro ⟨⟨⟨⟩, z, s⟩, ⟨-, hz⟩, rfl⟩
    simp only at hz
    subst hz
    rw [ribbonMap_radLink]
    exact ⟨_, ⟨_, by rw [rad_band]; linarith [s.2.1], by rw [rad_band]; linarith [s.2.2], rfl⟩,
      rfl⟩
  · rintro ⟨q, ⟨ρ, h1, h2, rfl⟩, rfl⟩
    refine ⟨((), Circle.exp t, ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩), ⟨rfl, rfl⟩, ?_⟩
    have hr : rad (FramedLink.band ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩) = ρ := by
      rw [rad_band]; ring
    rw [ribbonMap_radLink]
    simp only [hr]

/-- A point of the square has sup-norm `1`. -/
theorem onSq_max {u v : ℝ} (h : OnSq u v) : max |u| |v| = 1 := by
  obtain ⟨hu, hv, huv⟩ := h
  rcases huv with e | e
  · rw [e]; exact max_eq_left hv
  · rw [e]; exact max_eq_right hu

/-- `|sy| ≤ ρ` on the long frame. -/
theorem abs_sy_le {u v ρ : ℝ} (h : OnSq u v) (hρ : 0 < ρ) : |sy v ρ| ≤ ρ := by
  exact (le_max_right (|sx u v ρ| - 1) |sy v ρ|).trans (slid_rad h hρ).le

/-- The long frame of half-width `¼` around the segment `[-1,1] × {0}`, flat at height `0`: the
frame `3/8 ≤ max (|x| - 1) |y| ≤ 5/8`, read through the circle as `(sx, sy)`; it is the band sum
of the two square frames `radLink (-1) 1` and `radLink 1 (-1)` across `|x| ≤ 1`. -/
def linkS : FramedLink Thick where
  ι := Unit
  toFun _ := ⟨fun p => pt (sx (sqx p.1) (sqy p.1) (rad p.2.1)) (sy (sqy p.1) (rad p.2.1))
      (hgt p.2.2), by
    have c1 : Continuous fun p : Circle × I × I => rad p.2.1 :=
      continuous_rad.comp (continuous_fst.comp continuous_snd)
    have c2 : Continuous fun p : Circle × I × I => sqx p.1 := continuous_sqx.comp continuous_fst
    have c3 : Continuous fun p : Circle × I × I => sqy p.1 := continuous_sqy.comp continuous_fst
    have c4 : Continuous fun p : Circle × I × I => hgt p.2.2 :=
      continuous_hgt.comp (continuous_snd.comp continuous_snd)
    have cn : Continuous fun p : Circle × I × I => nv (sqy p.1) := by
      unfold nv; exact (continuous_const.sub c3.abs).max c3.abs
    have cx : Continuous fun p : Circle × I × I => sx (sqx p.1) (sqy p.1) (rad p.2.1) := by
      unfold sx
      exact c2.mul (continuous_const.add ((c1.mul (continuous_const.sub c3.abs)).div cn
        fun p => (nv_pos _).ne'))
    have cy : Continuous fun p : Circle × I × I => sy (sqy p.1) (rad p.2.1) := by
      unfold sy
      exact (c1.mul c3).div cn fun p => (nv_pos _).ne'
    exact continuous_pt.comp (cx.prodMk (cy.prodMk c4))⟩
  injective := by
    rintro ⟨⟨⟩, z, w, t⟩ ⟨⟨⟩, z', w', t'⟩ e
    simp only [ContinuousMap.coe_mk] at e
    have b1 := abs_le.1 ((abs_sy_le (onSq_sq z) (rad_pos w)).trans (rad_le w))
    have b2 := abs_le.1 ((abs_sy_le (onSq_sq z') (rad_pos w')).trans (rad_le w'))
    obtain ⟨e1, e2, e3⟩ := pt_inj (by linarith [b1.1]) (by linarith [b2.1]) e
    obtain ⟨eu, ev, er⟩ :=
      slid_inj (onSq_sq z) (onSq_sq z') (rad_pos w) (rad_pos w') e1 e2
    rw [sq_inj eu ev, rad_inj er, hgt_inj e3]

/-- The ribbon map of the long frame. -/
theorem ribbonMap_linkS (x : linkS.ι × Circle × I) :
    linkS.ribbonMap x = pt (sx (sqx x.2.1) (sqy x.2.1) (rad (FramedLink.band x.2.2)))
      (sy (sqy x.2.1) (rad (FramedLink.band x.2.2))) h0 := by
  simp only [FramedLink.ribbonMap, linkS, ContinuousMap.coe_mk]
  congr 1
  exact hgt_half

/-- The bound `y ≥ -2` on the ribbon of the long frame. -/
theorem neg_two_le_sy (z : Circle) (s : I) :
    -2 ≤ sy (sqy z) (rad (FramedLink.band s)) := by
  have b := abs_le.1 ((abs_sy_le (onSq_sq z) (rad_pos (FramedLink.band s))).trans
    (rad_le (FramedLink.band s)))
  linarith [b.1]

/-- The ribbon of the long frame is the flat frame `3/8 ≤ max (|x| - 1) |y| ≤ 5/8`. -/
theorem ribbon_linkS :
    linkS.ribbon = flat {q | 3 / 8 ≤ max (|q.1| - 1) |q.2| ∧ max (|q.1| - 1) |q.2| ≤ 5 / 8} := by
  ext y
  constructor
  · rintro ⟨⟨⟩, z, s, rfl⟩
    have e := ribbonMap_linkS ((), z, s)
    simp only [FramedLink.ribbonMap] at e
    rw [e]
    refine ⟨(sx (sqx z) (sqy z) (rad (FramedLink.band s)), sy (sqy z) (rad (FramedLink.band s))),
      ?_, rfl⟩
    have hr := slid_rad (onSq_sq z) (rad_pos (FramedLink.band s))
    rw [rad_band] at hr ⊢
    simp only [mem_ofPred_eq]
    rw [hr]
    exact ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    set ρ := max (|q.1| - 1) |q.2| with hρ
    obtain ⟨u, v, huv, ex, ey⟩ := slid_surj (by linarith : (0 : ℝ) < ρ) hρ.symm
    obtain ⟨e1, e2⟩ := sq_surj (onSq_max huv)
    refine ⟨(), Circle.exp (Complex.arg ⟨u, v⟩), ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩, ?_⟩
    have e := ribbonMap_linkS ((), Circle.exp (Complex.arg ⟨u, v⟩),
      ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩)
    simp only [FramedLink.ribbonMap] at e
    rw [e]
    have hr : rad (FramedLink.band ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩) = ρ := by
      rw [rad_band]; ring
    simp only [hr, e1, e2, ex, ey]

/-- `sqy z = 1` exactly on the top quarter `|Re z| ≤ Im z`. -/
theorem sqy_eq_one_iff (z : Circle) : sqy z = 1 ↔ |(z : ℂ).re| ≤ (z : ℂ).im := by
  have hp := sqn_pos z
  unfold sqy
  rw [div_eq_one_iff_eq hp.ne']
  unfold sqn
  constructor
  · intro h
    rw [h]; exact le_max_left _ _
  · intro h
    have him : 0 ≤ (z : ℂ).im := (abs_nonneg _).trans h
    rw [abs_of_nonneg him, max_eq_right h]

/-- `sqy z = -1` exactly on the bottom quarter `|Re z| ≤ -Im z`. -/
theorem sqy_eq_neg_one_iff (z : Circle) : sqy z = -1 ↔ |(z : ℂ).re| ≤ -(z : ℂ).im := by
  have hp := sqn_pos z
  unfold sqy
  rw [div_eq_iff hp.ne', neg_one_mul]
  unfold sqn
  constructor
  · intro h
    rw [h, neg_neg]; exact le_max_left _ _
  · intro h
    have him : (z : ℂ).im ≤ 0 := by linarith [(abs_nonneg ((z : ℂ).re)).trans h]
    rw [abs_of_nonpos him, max_eq_right h, neg_neg]

/-- The long frame over the parameters where `sqy = e` (`e = ±1`): the band
`|x| ≤ 1`, `y = ρ e`, `ρ ∈ [3/8, 5/8]`. -/
theorem image_linkS_side (e : ℝ) (he : |e| = 1) (Z : Set Circle) (hZ : ∀ z, z ∈ Z ↔ sqy z = e) :
    linkS.ribbonMap '' {x | x.1 = () ∧ x.2.1 ∈ Z} =
      flat {q | |q.1| ≤ 1 ∧ ∃ ρ : ℝ, 3 / 8 ≤ ρ ∧ ρ ≤ 5 / 8 ∧ q.2 = ρ * e} := by
  ext y
  constructor
  · rintro ⟨⟨⟨⟩, z, s⟩, ⟨-, hz⟩, rfl⟩
    rw [ribbonMap_linkS]
    have hz' := (hZ z).1 hz
    have hv : |sqy z| = 1 := by rw [hz', he]
    obtain ⟨a1, a2⟩ := sx_sy_of_abs_v (u := sqx z) (ρ := rad (FramedLink.band s)) hv
    refine ⟨(sx (sqx z) (sqy z) (rad (FramedLink.band s)),
      sy (sqy z) (rad (FramedLink.band s))), ?_, rfl⟩
    refine ⟨by rw [a1]; exact abs_sqx_le z, rad (FramedLink.band s),
      by rw [rad_band]; linarith [s.2.1], by rw [rad_band]; linarith [s.2.2], ?_⟩
    show sy (sqy z) (rad (FramedLink.band s)) = _
    rw [a2, hz']
  · rintro ⟨q, ⟨hx, ρ, h1, h2, hy⟩, rfl⟩
    have hm : max |q.1| |e| = 1 := by rw [he]; exact max_eq_right hx
    obtain ⟨e1, e2⟩ := sq_surj hm
    refine ⟨((), Circle.exp (Complex.arg ⟨q.1, e⟩), ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩),
      ⟨rfl, (hZ _).2 e2⟩, ?_⟩
    rw [ribbonMap_linkS]
    have hr : rad (FramedLink.band ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩) = ρ := by
      rw [rad_band]; ring
    obtain ⟨a1, a2⟩ := sx_sy_of_abs_v (u := q.1) (ρ := ρ) he
    simp only [hr, e1, e2, a1, a2]
    rw [← hy]

/-- The long frame on the fibre over `exp (i t)`. -/
theorem image_fibre_linkS (t : ℝ) :
    linkS.ribbonMap '' linkS.arcFibre () t =
      flat {q | ∃ ρ : ℝ, 3 / 8 ≤ ρ ∧ ρ ≤ 5 / 8 ∧
        q = (sx (sqx (Circle.exp t)) (sqy (Circle.exp t)) ρ, sy (sqy (Circle.exp t)) ρ)} := by
  ext y
  constructor
  · rintro ⟨⟨⟨⟩, z, s⟩, ⟨-, hz⟩, rfl⟩
    simp only at hz
    subst hz
    rw [ribbonMap_linkS]
    exact ⟨_, ⟨_, by rw [rad_band]; linarith [s.2.1], by rw [rad_band]; linarith [s.2.2], rfl⟩,
      rfl⟩
  · rintro ⟨q, ⟨ρ, h1, h2, rfl⟩, rfl⟩
    refine ⟨((), Circle.exp t, ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩), ⟨rfl, rfl⟩, ?_⟩
    have hr : rad (FramedLink.band ⟨(8 * ρ - 3) / 2, by linarith, by linarith⟩) = ρ := by
      rw [rad_band]; ring
    rw [ribbonMap_linkS]
    simp only [hr]

/-- The long frame meets the cube chart exactly over the top and bottom quarters. -/
theorem ribbonMap_linkS_mem_range_iff (x : linkS.ι × Circle × I) :
    linkS.ribbonMap x ∈ range beta ↔ |sqy x.2.1| = 1 := by
  rw [ribbonMap_linkS, pt_mem_range_beta (neg_two_le_sy _ _),
    abs_sx_le_iff (onSq_sq _) (rad_pos _)]
  have b := (abs_sy_le (onSq_sq x.2.1) (rad_pos (FramedLink.band x.2.2))).trans (rad_le _)
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by linarith⟩

/-- The square frame around `(-1, 0)`, its right side in the cube chart. -/
abbrev linkL : FramedLink Thick := radLink (-1) 1 (by norm_num)

/-- The square frame around `(1, 0)`, its left side in the cube chart; the parallel copy of
`curve`. -/
abbrev linkK : FramedLink Thick := radLink 1 (-1) (by norm_num)

/-- The height `1 - u` of the collar's level `u`. -/
def lev (u : I) : Icc (-1 : ℝ) 1 := ⟨1 - u, by linarith [u.2.2], by linarith [u.2.1]⟩

/-- The collar `Φ(z, s, u)`: the square frame of `linkK` at width `s`, lifted to height `1 - u`.
Its top `u = 1` is the ribbon of `linkK`, its bottom `u = 0` an annulus of the top face. -/
def collar : C(Circle × I × I, Thick) :=
  ⟨fun p => pt (1 + -1 * (rad (FramedLink.band p.2.1) * sqx p.1))
      (rad (FramedLink.band p.2.1) * sqy p.1) (lev p.2.2), by
    have cb : Continuous FramedLink.band := by
      unfold FramedLink.band; exact Continuous.subtype_mk (by fun_prop) _
    have c1 : Continuous fun p : Circle × I × I => rad (FramedLink.band p.2.1) :=
      continuous_rad.comp (cb.comp (continuous_fst.comp continuous_snd))
    have c2 : Continuous fun p : Circle × I × I => sqx p.1 := continuous_sqx.comp continuous_fst
    have c3 : Continuous fun p : Circle × I × I => sqy p.1 := continuous_sqy.comp continuous_fst
    have c4 : Continuous fun p : Circle × I × I => lev p.2.2 :=
      (Continuous.subtype_mk (by fun_prop) _ : Continuous lev).comp
        (continuous_snd.comp continuous_snd)
    exact continuous_pt.comp ((continuous_const.add (continuous_const.mul (c1.mul c2))).prodMk
      ((c1.mul c3).prodMk c4))⟩

/-- The boundary curve: the core `s = ½` of the collar's bottom annulus, the square
`max |x - 1| |y| = ½` in the top face `z = 1`. -/
def curve : C(Circle, Thick) :=
  collar.comp ⟨fun z => (z, ⟨1 / 2, by norm_num, by norm_num⟩, 0), by fun_prop⟩

/-- The collar's value. -/
theorem collar_apply (z : Circle) (s u : I) :
    collar (z, s, u) = pt (1 + -1 * (rad (FramedLink.band s) * sqx z))
      (rad (FramedLink.band s) * sqy z) (lev u) := rfl

/-- The collar is injective. -/
theorem collar_injective : Function.Injective collar := by
  rintro ⟨z, s, u⟩ ⟨z', s', u'⟩ e
  rw [collar_apply, collar_apply] at e
  obtain ⟨e1, e2, e3⟩ := pt_inj (neg_two_le_rad_sqy _ z) (neg_two_le_rad_sqy _ z') e
  have e1' : rad (FramedLink.band s) * sqx z = rad (FramedLink.band s') * sqx z' := by linarith
  obtain ⟨er, ez⟩ := radial_inj (rad_pos _) (rad_pos _) e1' e2
  have es : s = s' := by
    have := rad_inj er
    have := congrArg Subtype.val this
    simp only [FramedLink.band] at this
    exact Subtype.ext (by linarith)
  have eu : u = u' := by
    have := congrArg Subtype.val e3
    simp only [lev] at this
    exact Subtype.ext (by linarith)
  rw [ez, es, eu]

/-- A point of the half-plane off its edge line is not on its boundary. -/
theorem not_mem_boundary_halfPlane (v : EuclideanHalfSpace 2) (hv : 0 < v.val 0) :
    v ∉ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  intro hb
  have key : v.val ∈ interior (range (𝓡∂ 2)) := by
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact hv
  have hi : (𝓡∂ 2).IsInteriorPoint v := by
    rw [ModelWithCorners.isInteriorPoint_iff, extChartAt_target]
    simpa [chartAt_self_eq] using key
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint v).1 hi hb

/-- The collar's bottom lies in the top face, on the boundary. -/
theorem collar_bottom_mem_boundary (z : Circle) (s : I) :
    collar (z, s, 0) ∈ ((𝓡∂ 2).prod (𝓡∂ 1)).boundary Thick := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc]
  refine Or.inl ⟨trivial, Or.inr ?_⟩
  rw [collar_apply]
  apply Subtype.ext
  show (1 : ℝ) - ((0 : I) : ℝ) = 1
  simp

/-- The collar's levels `u > 0` lie off the boundary. -/
theorem collar_not_mem_boundary (z : Circle) (s u : I) (hu : 0 < u) :
    collar (z, s, u) ∉ ((𝓡∂ 2).prod (𝓡∂ 1)).boundary Thick := by
  rw [ModelWithCorners.boundary_prod, boundary_Icc, collar_apply]
  have hu' : (0 : ℝ) < u := hu
  rintro (⟨-, h⟩ | ⟨h, -⟩)
  · rcases h with h | h
    · have := congrArg Subtype.val h
      simp only [lev] at this
      change 1 - (u : ℝ) = -1 at this
      linarith [u.2.2]
    · have := congrArg Subtype.val h
      simp only [lev] at this
      change 1 - (u : ℝ) = 1 at this
      linarith
  · refine not_mem_boundary_halfPlane _ ?_ h
    rw [(pt_coords _ _ _).1]
    have := abs_le.1 ((abs_mul_le (rad_pos (FramedLink.band s)) (abs_sqy_le z)).trans
      (rad_le (FramedLink.band s)))
    exact lt_max_of_lt_right (by linarith [this.1])

/-- The top of the collar is the ribbon of `linkK`. -/
theorem ribbon_linkK_eq_range :
    linkK.ribbon = range fun p : Circle × I => collar (p.1, p.2, 1) := by
  have hl : lev 1 = h0 := Subtype.ext (by simp [lev, h0])
  ext y
  constructor
  · rintro ⟨⟨⟩, θ, s, rfl⟩
    refine ⟨(θ, s), ?_⟩
    have e := ribbonMap_radLink 1 (-1) (by norm_num) ((), θ, s)
    simp only [FramedLink.ribbonMap] at e
    show collar (θ, s, 1) = _
    rw [e, collar_apply, hl]
  · rintro ⟨⟨θ, s⟩, rfl⟩
    refine ⟨(), θ, s, ?_⟩
    have e := ribbonMap_radLink 1 (-1) (by norm_num) ((), θ, s)
    simp only [FramedLink.ribbonMap] at e
    show _ = collar (θ, s, 1)
    rw [e, collar_apply, hl]

/-- A point of the collar at height `0` lies on the ribbon of `linkK`. -/
theorem collar_mem_ribbon_linkK (p : Circle × I × I) (h : (collar p).2 = h0) :
    collar p ∈ linkK.ribbon := by
  obtain ⟨z, s, u⟩ := p
  have hu : u = 1 := by
    have := congrArg Subtype.val h
    rw [collar_apply] at this
    simp only [lev, h0] at this
    change 1 - (u : ℝ) = 0 at this
    exact Subtype.ext (by rw [Set.Icc.coe_one]; linarith)
  rw [ribbon_linkK_eq_range, hu]
  exact ⟨(z, s), rfl⟩

/-- The bound `y ≥ -2` on a square annulus. -/
theorem neg_two_le_of_max_le {a b : ℝ} (h : max a |b| ≤ 5 / 8) : -2 ≤ b := by
  have := (abs_le.1 ((le_max_right a |b|).trans h)).1
  linarith

/-- The left cap in the plane: on the right of `x = -1` the square annulus around `(-1, 0)`. -/
theorem planar_left (x y : ℝ) :
    (0 ≤ x + 1 ∧ 3 / 8 ≤ max |x + 1| |y| ∧ max |x + 1| |y| ≤ 5 / 8) ↔
      (|x| ≤ 1 ∧ |y| ≤ 1 ∧
        ((3 / 8 ≤ |x| ∧ |y| ≤ 5 / 8 ∧ ¬(5 / 8 < |x| ∧ |y| < 3 / 8)) ∧ x ≤ 0)) := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    rw [abs_of_nonneg h0] at h1 h2
    have ha := (le_max_left _ _).trans h2
    have hb := (le_max_right _ _).trans h2
    have hx : x ≤ 0 := by linarith
    rw [abs_of_nonpos hx]
    refine ⟨by linarith, by linarith [abs_le.1 hb], ⟨by linarith, hb, ?_⟩, hx⟩
    rintro ⟨c1, c2⟩
    have := max_lt (by linarith : x + 1 < 3 / 8) c2
    linarith
  · rintro ⟨hx1, -, ⟨c1, c2, c3⟩, hx⟩
    rw [abs_of_nonpos hx] at c1 c3
    have h0 : 0 ≤ x + 1 := by linarith [(abs_le.1 hx1).1]
    rw [abs_of_nonneg h0]
    refine ⟨h0, ?_, max_le (by linarith) c2⟩
    by_cases hy : 3 / 8 ≤ |y|
    · exact hy.trans (le_max_right _ _)
    · have : -x ≤ 5 / 8 := by
        by_contra hc
        exact c3 ⟨not_le.1 hc, not_le.1 hy⟩
      exact le_max_of_le_left (by linarith)

/-- The right cap in the plane: on the left of `x = 1` the square annulus around `(1, 0)`. -/
theorem planar_right (x y : ℝ) :
    (0 ≤ 1 - x ∧ 3 / 8 ≤ max |x - 1| |y| ∧ max |x - 1| |y| ≤ 5 / 8) ↔
      (|x| ≤ 1 ∧ |y| ≤ 1 ∧
        ((3 / 8 ≤ |x| ∧ |y| ≤ 5 / 8 ∧ ¬(5 / 8 < |x| ∧ |y| < 3 / 8)) ∧ 0 ≤ x)) := by
  have e : |x - 1| = |(-x) + 1| := by rw [← abs_neg]; ring_nf
  have e2 : |x| = |-x| := (abs_neg x).symm
  rw [e, e2, show 1 - x = -x + 1 by ring, planar_left (-x) y]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h1, h2, h3, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h1, h2, h3, by linarith⟩

/-- The bands of the B-smoothing in the plane: inside the square, the long frame. -/
theorem planar_bands (x y : ℝ) (hx : |x| ≤ 1) :
    (3 / 8 ≤ max (|x| - 1) |y| ∧ max (|x| - 1) |y| ≤ 5 / 8) ↔
      (|y - 1 / 2| ≤ 1 / 8 ∨ |y + 1 / 2| ≤ 1 / 8) := by
  have hm : max (|x| - 1) |y| = |y| := max_eq_right (by linarith [abs_nonneg y])
  rw [hm]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h1 h2
      exact Or.inl (abs_le.2 ⟨by linarith, by linarith⟩)
    · rw [abs_of_nonpos hy] at h1 h2
      exact Or.inr (abs_le.2 ⟨by linarith, by linarith⟩)
  · rintro (h | h) <;> obtain ⟨h1, h2⟩ := abs_le.1 h
    · rw [abs_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩

/-- The left cap as a flat picture. -/
theorem leftCap_eq : Kauffman.leftCap = {p : SkeinCube | p.1.2.2 = 0 ∧
    ((3 / 8 ≤ |p.1.1| ∧ |p.1.2.1| ≤ 5 / 8 ∧ ¬(5 / 8 < |p.1.1| ∧ |p.1.2.1| < 3 / 8)) ∧
      p.1.1 ≤ 0)} := by
  ext p
  simp only [Kauffman.leftCap, Kauffman.aSmoothingRibbon, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- The right cap as a flat picture. -/
theorem rightCap_eq : Kauffman.rightCap = {p : SkeinCube | p.1.2.2 = 0 ∧
    ((3 / 8 ≤ |p.1.1| ∧ |p.1.2.1| ≤ 5 / 8 ∧ ¬(5 / 8 < |p.1.1| ∧ |p.1.2.1| < 3 / 8)) ∧
      0 ≤ p.1.1)} := by
  ext p
  simp only [Kauffman.rightCap, Kauffman.aSmoothingRibbon, mem_inter_iff, mem_ofPred_eq]
  tauto

/-- The ribbon of `linkL` is the flat square annulus around `(-1, 0)`. -/
theorem ribbon_linkL :
    linkL.ribbon = flat {q | 3 / 8 ≤ max |q.1 + 1| |q.2| ∧ max |q.1 + 1| |q.2| ≤ 5 / 8} := by
  rw [ribbon_radLink]
  simp only [sub_neg_eq_add]

/-- The ribbon of `linkK` is the flat square annulus around `(1, 0)`. -/
theorem ribbon_linkK :
    linkK.ribbon = flat {q | 3 / 8 ≤ max |q.1 - 1| |q.2| ∧ max |q.1 - 1| |q.2| ≤ 5 / 8} :=
  ribbon_radLink 1 (-1) (by norm_num)

/-- The cube chart meets `linkL` in the left cap. -/
theorem preimage_beta_linkL : beta ⁻¹' linkL.ribbon = Kauffman.leftCap := by
  rw [ribbon_linkL, preimage_beta_flat (fun q hq => neg_two_le_of_max_le hq.2), leftCap_eq]
  ext p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_bounds p
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hq⟩
    exact ⟨hz, ((planar_left _ _).1 ⟨by linarith, hq⟩).2.2⟩
  · rintro ⟨hz, hq⟩
    exact ⟨hz, ((planar_left _ _).2 ⟨abs_le.2 ⟨h1, h4⟩, abs_le.2 ⟨h2, h5⟩, hq⟩).2⟩

/-- The cube chart meets `linkK` in the right cap. -/
theorem preimage_beta_linkK : beta ⁻¹' linkK.ribbon = Kauffman.rightCap := by
  rw [ribbon_linkK, preimage_beta_flat (fun q hq => neg_two_le_of_max_le hq.2), rightCap_eq]
  ext p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_bounds p
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hq⟩
    exact ⟨hz, ((planar_right _ _).1 ⟨by linarith, hq⟩).2.2⟩
  · rintro ⟨hz, hq⟩
    exact ⟨hz, ((planar_right _ _).2 ⟨abs_le.2 ⟨h1, h4⟩, abs_le.2 ⟨h2, h5⟩, hq⟩).2⟩

/-- The cube chart meets `linkS` in the two bands of the B-smoothing. -/
theorem preimage_beta_linkS : beta ⁻¹' linkS.ribbon = Kauffman.bSmoothingRibbon := by
  rw [ribbon_linkS, preimage_beta_flat (fun q hq => neg_two_le_of_max_le hq.2)]
  ext p
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := cube_bounds p
  simp only [mem_ofPred_eq, Kauffman.bSmoothingRibbon]
  rw [planar_bands _ _ (abs_le.2 ⟨h1, h4⟩)]

/-- Off the cube chart the long frame is the union of the two square frames. -/
theorem linkS_diff_range_beta :
    linkS.ribbon \ range beta = (linkL.ribbon ∪ linkK.ribbon) \ range beta := by
  rw [ribbon_linkS, ribbon_linkL, ribbon_linkK]
  ext x
  constructor
  · rintro ⟨⟨q, ⟨h1, h2⟩, rfl⟩, hr⟩
    have hy := neg_two_le_of_max_le h2
    rw [pt_mem_range_beta hy] at hr
    have hb := (abs_le.1 ((le_max_right _ _).trans h2))
    have hx : 1 < |q.1| := by
      by_contra hc
      exact hr ⟨not_lt.1 hc, abs_le.2 ⟨by linarith, by linarith⟩⟩
    refine ⟨?_, by rw [pt_mem_range_beta hy]; exact hr⟩
    rcases le_total 0 q.1 with h0 | h0
    · rw [abs_of_nonneg h0] at hx h1 h2
      refine Or.inr ⟨q, ⟨?_, ?_⟩, rfl⟩ <;> rw [abs_of_nonneg (by linarith : 0 ≤ q.1 - 1)] <;>
        rwa [show q.1 - 1 = q.1 - 1 from rfl]
    · rw [abs_of_nonpos h0] at hx h1 h2
      refine Or.inl ⟨q, ⟨?_, ?_⟩, rfl⟩ <;> rw [abs_of_nonpos (by linarith : q.1 + 1 ≤ 0)] <;>
        rwa [show -(q.1 + 1) = -q.1 - 1 by ring]
  · rintro ⟨hLK, hr⟩
    refine ⟨?_, hr⟩
    rcases hLK with ⟨q, ⟨h1, h2⟩, rfl⟩ | ⟨q, ⟨h1, h2⟩, rfl⟩
    · have hy := neg_two_le_of_max_le h2
      rw [pt_mem_range_beta hy] at hr
      have hb := abs_le.1 ((le_max_right _ _).trans h2)
      have ha := abs_le.1 ((le_max_left _ _).trans h2)
      have hx : q.1 < -1 := by
        by_contra hc
        exact hr ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩ <;>
        rw [abs_of_neg (by linarith : q.1 < 0)] <;>
        rw [abs_of_neg (by linarith : q.1 + 1 < 0)] at h1 h2 <;>
        rwa [show -q.1 - 1 = -(q.1 + 1) by ring]
    · have hy := neg_two_le_of_max_le h2
      rw [pt_mem_range_beta hy] at hr
      have hb := abs_le.1 ((le_max_right _ _).trans h2)
      have ha := abs_le.1 ((le_max_left _ _).trans h2)
      have hx : 1 < q.1 := by
        by_contra hc
        exact hr ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
      refine ⟨q, ⟨?_, ?_⟩, rfl⟩ <;>
        rw [abs_of_pos (by linarith : 0 < q.1)] <;>
        rw [abs_of_pos (by linarith : 0 < q.1 - 1)] at h1 h2 <;>
        assumption

/-- The collar misses the ribbon of `linkL`. -/
theorem disjoint_collar_linkL : Disjoint (range collar) linkL.ribbon := by
  rw [Set.disjoint_left, ribbon_linkL]
  rintro x ⟨⟨z, s, u⟩, rfl⟩ hx
  rw [collar_apply, pt_mem_flat (fun q hq => neg_two_le_of_max_le hq.2)
    (neg_two_le_rad_sqy _ z)] at hx
  obtain ⟨-, -, h2⟩ := hx
  have ha := abs_le.1 ((le_max_left _ _).trans h2)
  have hb := abs_le.1 ((abs_mul_le (rad_pos (FramedLink.band s)) (abs_sqx_le z)).trans
    (rad_le (FramedLink.band s)))
  linarith [ha.2, hb.2]

/-- The new strands of the long frame miss the collar. -/
theorem disjoint_collar_linkS_diff :
    Disjoint (range collar) (linkS.ribbon \ linkK.ribbon) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, rfl⟩ ⟨hS, hK⟩
  apply hK
  apply collar_mem_ribbon_linkK
  rw [ribbon_linkS] at hS
  obtain ⟨q, -, e⟩ := hS
  exact (congrArg Prod.snd e).symm

/-- On `|v| = 1` the first coordinate of the long frame is `u`. -/
theorem sx_of_abs_v {v : ℝ} (hv : |v| = 1) (u ρ : ℝ) : sx u v ρ = u :=
  (sx_sy_of_abs_v hv).1

/-- On `|v| = 1` the second coordinate of the long frame is `ρ v`. -/
theorem sy_of_abs_v {v : ℝ} (hv : |v| = 1) (ρ : ℝ) : sy v ρ = ρ * v :=
  (sx_sy_of_abs_v (u := 0) hv).2

/-- An end segment of the cube as a flat picture. -/
theorem image_beta_endSeg (s y₀ : ℝ) :
    beta '' Kauffman.endSeg s y₀ =
      flat {q | |q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ (q.1 = s ∧ |q.2 - y₀| ≤ 1 / 8)} := by
  have : Kauffman.endSeg s y₀ =
      {p : SkeinCube | p.1.2.2 = 0 ∧ (p.1.1 = s ∧ |p.1.2.1 - y₀| ≤ 1 / 8)} := by
    ext p; simp only [Kauffman.endSeg, mem_ofPred_eq]; tauto
  rw [this, image_beta_flat (fun x y => x = s ∧ |y - y₀| ≤ 1 / 8)]

/-- The end segment `x = s`, `y ≈ e/2` in the plane, swept by the radii. -/
theorem planar_end (s e : ℝ) (hs : |s| ≤ 1) (he : e = 1 ∨ e = -1) (q : ℝ × ℝ) :
    (∃ ρ : ℝ, 3 / 8 ≤ ρ ∧ ρ ≤ 5 / 8 ∧ q = (s, ρ * e)) ↔
      (|q.1| ≤ 1 ∧ |q.2| ≤ 1 ∧ (q.1 = s ∧ |q.2 - e / 2| ≤ 1 / 8)) := by
  obtain ⟨x, y⟩ := q
  constructor
  · rintro ⟨ρ, h1, h2, e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq _ _ _ _ ▸ e'
    rcases he with rfl | rfl
    · exact ⟨hs, abs_le.2 ⟨by linarith, by linarith⟩, rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨hs, abs_le.2 ⟨by linarith, by linarith⟩, rfl, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨-, -, rfl, h⟩
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases he with rfl | rfl
    · exact ⟨y, by linarith, by linarith, by simp⟩
    · exact ⟨-y, by linarith, by linarith, by simp⟩

/-- The radial projection at `exp (-iπ/2)` is `(0, -1)`. -/
theorem sq_exp_neg_half_pi :
    sqx (Circle.exp (-(Real.pi / 2))) = 0 ∧ sqy (Circle.exp (-(Real.pi / 2))) = -1 :=
  sq_of_re_im one_pos (by norm_num)
    (by rw [re_exp, Real.cos_neg, Real.cos_pi_div_two]; ring)
    (by rw [im_exp, Real.sin_neg, Real.sin_pi_div_two]; ring)

/-- The radial projection at `exp (iπ/2)` is `(0, 1)`. -/
theorem sq_exp_half_pi :
    sqx (Circle.exp (-(Real.pi / 2) + Real.pi)) = 0 ∧
      sqy (Circle.exp (-(Real.pi / 2) + Real.pi)) = 1 := by
  rw [show -(Real.pi / 2) + Real.pi = Real.pi / 2 by ring]
  exact sq_of_re_im one_pos (by norm_num)
    (by rw [re_exp, Real.cos_pi_div_two]; ring)
    (by rw [im_exp, Real.sin_pi_div_two]; ring)

/-- `√2/2 > 0`. -/
theorem sqrt_two_half_pos : 0 < Real.sqrt 2 / 2 := by positivity

/-- The radial projection at `exp (iπ/4)` is `(1, 1)`. -/
theorem sq_exp_quarter :
    sqx (Circle.exp (Real.pi / 4)) = 1 ∧ sqy (Circle.exp (Real.pi / 4)) = 1 :=
  sq_of_re_im sqrt_two_half_pos (by norm_num)
    (by rw [re_exp, Real.cos_pi_div_four]; ring)
    (by rw [im_exp, Real.sin_pi_div_four]; ring)

/-- The radial projection at `exp (3iπ/4)` is `(-1, 1)`. -/
theorem sq_exp_three_quarter :
    sqx (Circle.exp (Real.pi / 4 + Real.pi / 2)) = -1 ∧
      sqy (Circle.exp (Real.pi / 4 + Real.pi / 2)) = 1 :=
  sq_of_re_im sqrt_two_half_pos (by norm_num)
    (by rw [re_exp, Real.cos_add_pi_div_two, Real.sin_pi_div_four]; ring)
    (by rw [im_exp, Real.sin_add_pi_div_two, Real.cos_pi_div_four]; ring)

/-- The radial projection at `exp (-3iπ/4)` is `(-1, -1)`. -/
theorem sq_exp_neg_three_quarter :
    sqx (Circle.exp (-(3 * Real.pi / 4))) = -1 ∧ sqy (Circle.exp (-(3 * Real.pi / 4))) = -1 := by
  rw [show -(3 * Real.pi / 4) = -(Real.pi / 4 + Real.pi / 2) by ring]
  exact sq_of_re_im sqrt_two_half_pos (by norm_num)
    (by rw [re_exp, Real.cos_neg, Real.cos_add_pi_div_two, Real.sin_pi_div_four]; ring)
    (by rw [im_exp, Real.sin_neg, Real.sin_add_pi_div_two, Real.cos_pi_div_four]; ring)

/-- The radial projection at `exp (-iπ/4)` is `(1, -1)`. -/
theorem sq_exp_neg_quarter :
    sqx (Circle.exp (-(3 * Real.pi / 4) + Real.pi / 2)) = 1 ∧
      sqy (Circle.exp (-(3 * Real.pi / 4) + Real.pi / 2)) = -1 := by
  rw [show -(3 * Real.pi / 4) + Real.pi / 2 = -(Real.pi / 4) by ring]
  exact sq_of_re_im sqrt_two_half_pos (by norm_num)
    (by rw [re_exp, Real.cos_neg, Real.cos_pi_div_four]; ring)
    (by rw [im_exp, Real.sin_neg, Real.sin_pi_div_four]; ring)

/-- The right half of the circle, as the condition of `image_radLink`. -/
theorem mem_exp_image_right_iff (z : Circle) :
    z ∈ Circle.exp '' Icc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi) ↔
      (True → 0 ≤ (z : ℂ).re) := by
  rw [exp_image_right]
  simp

/-- `linkL` meets the cube chart in one band, over the right half of the circle, onto the left
cap, with end fibres onto the end segments `SW` and `NW`. -/
theorem band_linkL : ∃ b ∈ linkL.bands, linkL.ribbonMap ⁻¹' range beta = b.1 ∧
    Kauffman.BandOnto linkL.ribbonMap beta b Kauffman.leftCap Kauffman.endSW Kauffman.endNW := by
  have hpi := Real.pi_pos
  refine ⟨(linkL.arcBand () (-(Real.pi / 2)) Real.pi, linkL.arcFibre () (-(Real.pi / 2)),
    linkL.arcFibre () (-(Real.pi / 2) + Real.pi)), ⟨(), _, _, hpi, by linarith, rfl⟩, ?_,
    ?_, Or.inl ⟨?_, ?_⟩⟩
  · ext ⟨⟨⟩, z, s⟩
    simp only [mem_preimage]
    rw [ribbonMap_radLink, pt_mem_range_beta (neg_two_le_rad_sqy _ z)]
    show |-1 + 1 * (rad (FramedLink.band s) * sqx z)| ≤ 1 ∧
        |rad (FramedLink.band s) * sqy z| ≤ 1 ↔
      (() = () ∧ z ∈ Circle.exp '' Icc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi))
    rw [exp_image_right]
    have hρ := rad_pos (FramedLink.band s)
    have ha := abs_le.1 ((abs_mul_le hρ (abs_sqx_le z)).trans (rad_le (FramedLink.band s)))
    have hb := (abs_mul_le hρ (abs_sqy_le z)).trans (rad_le (FramedLink.band s))
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨rfl, (sqx_nonneg_iff z).1 ?_⟩
      have := (abs_le.1 h1).1
      by_contra hc
      have := mul_neg_of_pos_of_neg hρ (not_le.1 hc)
      linarith
    · rintro ⟨-, h⟩
      have := mul_nonneg hρ.le ((sqx_nonneg_iff z).2 h)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · show linkL.ribbonMap '' {x | x.1 = () ∧
      x.2.1 ∈ Circle.exp '' Icc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi)} = _
    rw [image_radLink (-1) 1 _ _ True mem_exp_image_right_iff, leftCap_eq, image_beta_flat
      (fun x y => (3 / 8 ≤ |x| ∧ |y| ≤ 5 / 8 ∧ ¬(5 / 8 < |x| ∧ |y| < 3 / 8)) ∧ x ≤ 0)]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, one_mul, sub_neg_eq_add, true_implies]
    exact planar_left q.1 q.2
  · rw [image_fibre_radLink, sq_exp_neg_half_pi.1, sq_exp_neg_half_pi.2, Kauffman.endSW,
      image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, mul_zero, add_zero]
    exact planar_end (-1) (-1) (by norm_num) (Or.inr rfl) q
  · rw [image_fibre_radLink, sq_exp_half_pi.1, sq_exp_half_pi.2, Kauffman.endNW,
      image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, mul_zero, add_zero]
    exact planar_end (-1) 1 (by norm_num) (Or.inl rfl) q

/-- `linkK` meets the cube chart in one band, over the right half of the circle, onto the right
cap, with end fibres onto the end segments `SE` and `NE`. -/
theorem band_linkK : ∃ b ∈ linkK.bands, linkK.ribbonMap ⁻¹' range beta = b.1 ∧
    Kauffman.BandOnto linkK.ribbonMap beta b Kauffman.rightCap Kauffman.endSE Kauffman.endNE := by
  have hpi := Real.pi_pos
  refine ⟨(linkK.arcBand () (-(Real.pi / 2)) Real.pi, linkK.arcFibre () (-(Real.pi / 2)),
    linkK.arcFibre () (-(Real.pi / 2) + Real.pi)), ⟨(), _, _, hpi, by linarith, rfl⟩, ?_,
    ?_, Or.inl ⟨?_, ?_⟩⟩
  · ext ⟨⟨⟩, z, s⟩
    simp only [mem_preimage]
    rw [ribbonMap_radLink, pt_mem_range_beta (neg_two_le_rad_sqy _ z)]
    show |1 + -1 * (rad (FramedLink.band s) * sqx z)| ≤ 1 ∧
        |rad (FramedLink.band s) * sqy z| ≤ 1 ↔
      (() = () ∧ z ∈ Circle.exp '' Icc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi))
    rw [exp_image_right]
    have hρ := rad_pos (FramedLink.band s)
    have ha := abs_le.1 ((abs_mul_le hρ (abs_sqx_le z)).trans (rad_le (FramedLink.band s)))
    have hb := (abs_mul_le hρ (abs_sqy_le z)).trans (rad_le (FramedLink.band s))
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨rfl, (sqx_nonneg_iff z).1 ?_⟩
      have := (abs_le.1 h1).2
      by_contra hc
      have := mul_neg_of_pos_of_neg hρ (not_le.1 hc)
      linarith
    · rintro ⟨-, h⟩
      have := mul_nonneg hρ.le ((sqx_nonneg_iff z).2 h)
      exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  · show linkK.ribbonMap '' {x | x.1 = () ∧
      x.2.1 ∈ Circle.exp '' Icc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi)} = _
    rw [image_radLink 1 (-1) _ _ True mem_exp_image_right_iff, rightCap_eq, image_beta_flat
      (fun x y => (3 / 8 ≤ |x| ∧ |y| ≤ 5 / 8 ∧ ¬(5 / 8 < |x| ∧ |y| < 3 / 8)) ∧ 0 ≤ x)]
    apply flat_congr
    intro q
    have e1 : -1 * (q.1 - 1) = 1 - q.1 := by ring
    simp only [mem_ofPred_eq, e1, true_implies]
    rw [abs_sub_comm 1 q.1]
    exact planar_right q.1 q.2
  · rw [image_fibre_radLink, sq_exp_neg_half_pi.1, sq_exp_neg_half_pi.2, Kauffman.endSE,
      image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, mul_zero, add_zero]
    exact planar_end 1 (-1) (by norm_num) (Or.inr rfl) q
  · rw [image_fibre_radLink, sq_exp_half_pi.1, sq_exp_half_pi.2, Kauffman.endNE,
      image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, mul_zero, add_zero]
    exact planar_end 1 1 (by norm_num) (Or.inl rfl) q

/-- The band `|y - e/2| ≤ 1/8` in the plane, swept by the radii. -/
theorem planar_band (e : ℝ) (he : e = 1 ∨ e = -1) (y : ℝ) :
    (∃ ρ : ℝ, 3 / 8 ≤ ρ ∧ ρ ≤ 5 / 8 ∧ y = ρ * e) ↔ (|y| ≤ 1 ∧ |y - e / 2| ≤ 1 / 8) := by
  constructor
  · rintro ⟨ρ, h1, h2, rfl⟩
    rcases he with rfl | rfl
    · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · rintro ⟨-, h⟩
    obtain ⟨h1, h2⟩ := abs_le.1 h
    rcases he with rfl | rfl
    · exact ⟨y, by linarith, by linarith, by ring⟩
    · exact ⟨-y, by linarith, by linarith, by ring⟩

/-- The top quarter as conditions of `image_linkS_side`. -/
theorem mem_exp_image_top_iff (z : Circle) :
    z ∈ Circle.exp '' Icc (Real.pi / 4) (Real.pi / 4 + Real.pi / 2) ↔ sqy z = 1 := by
  rw [exp_image_top, sqy_eq_one_iff]; rfl

/-- The bottom quarter as the condition `sqy = -1`. -/
theorem mem_exp_image_bot_iff (z : Circle) :
    z ∈ Circle.exp '' Icc (-(3 * Real.pi / 4)) (-(3 * Real.pi / 4) + Real.pi / 2) ↔
      sqy z = -1 := by
  rw [exp_image_bot, sqy_eq_neg_one_iff]; rfl

/-- The fibre clause of the long frame in the cube chart: two disjoint bands, over the bottom and
the top quarter of the circle, onto the bottom band (ends `SW`, `SE`) and the top band (ends
`NW`, `NE`) of the B-smoothing. -/
theorem fibreClause_linkS :
    Kauffman.FibreClause linkS.ribbonMap linkS.bands beta Kauffman.bottomBand Kauffman.endSW
      Kauffman.endSE Kauffman.topBand Kauffman.endNW Kauffman.endNE := by
  have hpi := Real.pi_pos
  refine ⟨(linkS.arcBand () (-(3 * Real.pi / 4)) (Real.pi / 2),
    linkS.arcFibre () (-(3 * Real.pi / 4)), linkS.arcFibre () (-(3 * Real.pi / 4) + Real.pi / 2)),
    ⟨(), _, _, by positivity, by linarith, rfl⟩,
    (linkS.arcBand () (Real.pi / 4) (Real.pi / 2), linkS.arcFibre () (Real.pi / 4),
      linkS.arcFibre () (Real.pi / 4 + Real.pi / 2)),
    ⟨(), _, _, by positivity, by linarith, rfl⟩, ?_, ?_, ⟨?_, Or.inl ⟨?_, ?_⟩⟩,
    ⟨?_, Or.inr ⟨?_, ?_⟩⟩⟩
  · rw [Set.disjoint_left]
    rintro ⟨⟨⟩, z, s⟩ ⟨-, h1⟩ ⟨-, h2⟩
    rw [mem_exp_image_bot_iff] at h1
    rw [mem_exp_image_top_iff] at h2
    rw [h1] at h2
    norm_num at h2
  · ext ⟨⟨⟩, z, s⟩
    simp only [mem_preimage, mem_union]
    rw [ribbonMap_linkS_mem_range_iff]
    show _ ↔ ((() = () ∧ z ∈ Circle.exp '' Icc (-(3 * Real.pi / 4))
      (-(3 * Real.pi / 4) + Real.pi / 2)) ∨
      (() = () ∧ z ∈ Circle.exp '' Icc (Real.pi / 4) (Real.pi / 4 + Real.pi / 2)))
    rw [mem_exp_image_bot_iff, mem_exp_image_top_iff, abs_eq zero_le_one]
    simp only [true_and]
    exact Or.comm
  · show linkS.ribbonMap '' {x | x.1 = () ∧ x.2.1 ∈ Circle.exp '' Icc (-(3 * Real.pi / 4))
      (-(3 * Real.pi / 4) + Real.pi / 2)} = _
    rw [image_linkS_side (-1) (by norm_num) _ mem_exp_image_bot_iff,
      show Kauffman.bottomBand = {p : SkeinCube | p.1.2.2 = 0 ∧ |p.1.2.1 + 1 / 2| ≤ 1 / 8}
        from rfl, image_beta_flat (fun _ y => |y + 1 / 2| ≤ 1 / 8)]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq]
    rw [planar_band (-1) (Or.inr rfl), show q.2 - -1 / 2 = q.2 + 1 / 2 by ring]
  · rw [image_fibre_linkS, sq_exp_neg_three_quarter.1, sq_exp_neg_three_quarter.2,
      Kauffman.endSW, image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, sx_of_abs_v (by norm_num : |(-1 : ℝ)| = 1),
      sy_of_abs_v (by norm_num : |(-1 : ℝ)| = 1)]
    exact planar_end (-1) (-1) (by norm_num) (Or.inr rfl) q
  · rw [image_fibre_linkS, sq_exp_neg_quarter.1, sq_exp_neg_quarter.2,
      Kauffman.endSE, image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, sx_of_abs_v (by norm_num : |(-1 : ℝ)| = 1),
      sy_of_abs_v (by norm_num : |(-1 : ℝ)| = 1)]
    exact planar_end 1 (-1) (by norm_num) (Or.inr rfl) q
  · show linkS.ribbonMap '' {x | x.1 = () ∧ x.2.1 ∈ Circle.exp '' Icc (Real.pi / 4)
      (Real.pi / 4 + Real.pi / 2)} = _
    rw [image_linkS_side 1 (by norm_num) _ mem_exp_image_top_iff,
      show Kauffman.topBand = {p : SkeinCube | p.1.2.2 = 0 ∧ |p.1.2.1 - 1 / 2| ≤ 1 / 8}
        from rfl, image_beta_flat (fun _ y => |y - 1 / 2| ≤ 1 / 8)]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq]
    rw [planar_band 1 (Or.inl rfl)]
  · rw [image_fibre_linkS, sq_exp_quarter.1, sq_exp_quarter.2,
      Kauffman.endNE, image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, sx_of_abs_v (abs_one : |(1 : ℝ)| = 1),
      sy_of_abs_v (abs_one : |(1 : ℝ)| = 1)]
    exact planar_end 1 1 (by norm_num) (Or.inl rfl) q
  · rw [image_fibre_linkS, sq_exp_three_quarter.1, sq_exp_three_quarter.2,
      Kauffman.endNW, image_beta_endSeg]
    apply flat_congr
    intro q
    simp only [mem_ofPred_eq, sx_of_abs_v (abs_one : |(1 : ℝ)| = 1),
      sy_of_abs_v (abs_one : |(1 : ℝ)| = 1)]
    exact planar_end (-1) 1 (by norm_num) (Or.inl rfl) q

end HandleSlideThick

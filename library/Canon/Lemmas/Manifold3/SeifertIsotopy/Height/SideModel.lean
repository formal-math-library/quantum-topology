/-
The two sides of the saddle surface.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Euler

/-!
# The two sides of the saddle surface

A point `(c, s)` of the circle times the plane is above the saddle surface with profile `g` if
`‖1 - s²‖ < exp (g (s²) re c)` and below it if the opposite holds. Scaling `1 - s²` by a factor at
most one keeps a point above, by a factor at least one below, and the square root follows as long
as the point is off the two discs where `s` is imaginary above, or real in `(-1, 1)` below. For
the profile of the middle level these discs have product neighbourhoods.

## Main definitions

* `Manifold3.SeifertIsotopy.upperRegion`, `Manifold3.SeifertIsotopy.lowerRegion`: the sides.
* `Manifold3.SeifertIsotopy.scaleRoot`: the scaled root.

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.mem_upperRegion_of_scale`,
  `Manifold3.SeifertIsotopy.IsSaddleProfile.mem_lowerRegion_of_scale`
* `Manifold3.SeifertIsotopy.profile_seam`, `Manifold3.SeifertIsotopy.profile_band`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The points above the surface with profile `g`. -/
def upperRegion (g : ℂ → ℝ) : Set (Circle × ℂ) :=
  {p | ‖1 - p.2 ^ 2‖ < Real.exp (g (p.2 ^ 2) * (p.1 : ℂ).re)}

/-- The points below the surface with profile `g`. -/
def lowerRegion (g : ℂ → ℝ) : Set (Circle × ℂ) :=
  {p | Real.exp (g (p.2 ^ 2) * (p.1 : ℂ).re) < ‖1 - p.2 ^ 2‖}

/-- The root of `1 - k (1 - s²)` next to `s`. -/
def scaleRoot (k : ℝ) (s : ℂ) : ℂ :=
  s * halfPower ((k : ℂ) + (1 - k) / s ^ 2)

theorem scaleRoot_one (s : ℂ) : scaleRoot 1 s = s := by
  simp [scaleRoot, halfPower]

theorem scaleRoot_sq (k : ℝ) {s : ℂ} (hs : s ≠ 0) :
    1 - scaleRoot k s ^ 2 = (k : ℂ) * (1 - s ^ 2) := by
  rw [scaleRoot, mul_pow, halfPower_sq]
  field_simp
  ring

/-- Where the scaled root stays off the cut. -/
theorem add_div_sq_mem_slitPlane {k : ℝ} {s : ℂ} (hk : 0 ≤ k) (hs : s ≠ 0)
    (h : (k ≤ 1 ∧ s.re ≠ 0) ∨ (1 ≤ k ∧ (s.im ≠ 0 ∨ 1 < |s.re|))) :
    (k : ℂ) + (1 - k) / s ^ 2 ∈ slitPlane := by
  set u := s ^ 2 with hu
  have hu0 : u ≠ 0 := pow_ne_zero 2 hs
  have him : ((k : ℂ) + (1 - k) / u).im = -(1 - k) * u.im / normSq u := by
    simp [Complex.div_im]
    ring
  have hre : ((k : ℂ) + (1 - k) / u).re = k + (1 - k) * u.re / normSq u := by
    simp [Complex.div_re]
  by_cases h1 : k = 1
  · subst h1
    simp
  have h1' : 1 - k ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  by_cases hui : u.im = 0
  · refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
    have hn : normSq u = u.re ^ 2 := by rw [normSq_apply, hui]; ring
    have hur : u.re ≠ 0 := fun e => hu0 (Complex.ext e hui)
    rw [hre, hn, show (1 - k) * u.re / u.re ^ 2 = (1 - k) / u.re by field_simp]
    have hri : s.re = 0 ∨ s.im = 0 := by
      have : u.im = 2 * (s.re * s.im) := by rw [hu, sq, mul_im]; ring
      rw [hui] at this
      exact mul_eq_zero.1 (by linarith)
    have hur' : u.re = s.re * s.re - s.im * s.im := by rw [hu, sq, mul_re]
    rcases h with ⟨hk1, hsr⟩ | ⟨hk1, hs'⟩
    · have hsi := hri.resolve_left hsr
      have : 0 < u.re := by rw [hur', hsi]; nlinarith [mul_self_pos.2 hsr]
      have h2 : 0 < 1 - k := lt_of_le_of_ne (by linarith) h1'.symm
      positivity
    · have hk1' : 1 < k := lt_of_le_of_ne hk1 (Ne.symm h1)
      rcases lt_or_gt_of_ne hur with hneg | hpos
      · have := div_pos_of_neg_of_neg (show 1 - k < 0 by linarith) hneg
        linarith
      · have hsi : s.im = 0 := hri.elim (fun e => by
          rw [e] at hur'; nlinarith [mul_self_nonneg s.im]) id
        have hr := hs'.resolve_left (not_not.2 hsi)
        have h1u : 1 < u.re := by
          rw [hur', hsi]; nlinarith [sq_abs s.re, abs_nonneg s.re]
        have : (k - 1) / u.re < k - 1 := div_lt_self (by linarith) h1u
        rw [show (1 - k) / u.re = -((k - 1) / u.re) by ring]
        linarith
  · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    rw [him]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 h1') hui) (normSq_pos.2 hu0).ne'

theorem continuousAt_scaleRoot {k : ℝ} {s : ℂ} (hs : s ≠ 0)
    (hw : (k : ℂ) + (1 - k) / s ^ 2 ∈ slitPlane) :
    ContinuousAt (fun q : ℝ × ℂ => scaleRoot q.1 q.2) (k, s) := by
  have h2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hc : ContinuousAt (fun q : ℝ × ℂ => (q.1 : ℂ) + (1 - q.1) / q.2 ^ 2) (k, s) := by
    fun_prop (disch := assumption)
  exact continuousAt_snd.mul (ContinuousAt.cpow hc continuousAt_const hw)

/-- Off the imaginary axis the scaled root keeps the sign of the real part. -/
theorem sign_scaleRoot {σ k : ℝ} {s : ℂ} (hk : k ∈ Icc (0 : ℝ) 1) (hs : 0 < σ * s.re) :
    0 < σ * (scaleRoot k s).re := by
  have hsr : s.re ≠ 0 := fun e => by simp [e] at hs
  have hs0 : s ≠ 0 := fun e => hsr (by simp [e])
  have hne : ∀ l ∈ Icc (0 : ℝ) 1, σ * (scaleRoot l s).re ≠ 0 := fun l hl e => by
    have hσ : σ ≠ 0 := fun e => by simp [e] at hs
    have hre : (scaleRoot l s).re = 0 := (mul_eq_zero.1 e).resolve_left hσ
    have h2 : scaleRoot l s ^ 2 = (1 - l : ℂ) + l * s ^ 2 := by
      linear_combination -(scaleRoot_sq l hs0)
    have hr := congrArg Complex.re h2
    have hi := congrArg Complex.im h2
    simp [sq, hre] at hr hi
    rcases eq_or_ne l 0 with rfl | hl0
    · nlinarith [mul_self_nonneg (scaleRoot 0 s).im]
    · have hsi : s.im = 0 :=
        (mul_eq_zero.1 (show s.re * s.im = 0 by linarith [hi.resolve_left hl0])).resolve_left hsr
      rw [hsi] at hr
      nlinarith [mul_self_nonneg (scaleRoot l s).im, hl.1, hl.2,
        mul_pos (lt_of_le_of_ne hl.1 hl0.symm) (mul_self_pos.2 hsr)]
  by_contra hle
  have hc : ContinuousOn (fun l : ℝ => σ * (scaleRoot l s).re) (Icc k 1) := fun l hl =>
    (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp
      ((continuousAt_scaleRoot hs0 (add_div_sq_mem_slitPlane (hk.1.trans hl.1) hs0
        (Or.inl ⟨hl.2, hsr⟩))).comp (f := fun l : ℝ => (l, s)) (by fun_prop)))).continuousWithinAt
  obtain ⟨l, hl, he⟩ := intermediate_value_Icc hk.2 hc
    (show (0 : ℝ) ∈ Icc (σ * (scaleRoot k s).re) (σ * (scaleRoot 1 s).re) from
      ⟨not_lt.1 hle, by rw [scaleRoot_one]; exact hs.le⟩)
  exact hne l ⟨hk.1.trans hl.1, hl.2⟩ he

namespace IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

theorem abs_mul_re_le (c : Circle) (u : ℂ) : |g u * (c : ℂ).re| ≤ 1 / 4 := by
  rw [abs_mul, abs_of_nonneg (hg.nonneg u)]
  calc _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (hg.le u)
        ((abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe c))) (abs_nonneg _) (by norm_num)
    _ = _ := mul_one _

/-- The logarithmic gap grows along the rays from zero. -/
theorem gap_pos (c : Circle) {v : ℂ} (hv : v ≠ 0) {k : ℝ} (hk : 1 < k)
    (h : 0 ≤ Real.log ‖v‖ - g (1 - v) * (c : ℂ).re) :
    0 < Real.log ‖(k : ℂ) * v‖ - g (1 - k * v) * (c : ℂ).re := by
  have hk0 : 0 < k := by linarith
  set l := Real.log ‖v‖ with hl
  set θ := arg v
  have hv' : v = exp ((l : ℂ) + θ * I) := by
    rw [exp_add, hl, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 hv), norm_mul_exp_arg_mul_I]
  set m := Real.log ‖(k : ℂ) * v‖ with hm
  have hkv : (k : ℂ) * v = exp ((m : ℂ) + θ * I) := by
    rw [hm, norm_mul, norm_real, Real.norm_of_nonneg hk0.le,
      Real.log_mul hk0.ne' (norm_ne_zero_iff.2 hv), ← hl, ofReal_add, add_assoc, exp_add,
      ← hv', ← ofReal_exp, Real.exp_log hk0]
  have hlm : m = Real.log k + l := by
    rw [hm, norm_mul, norm_real, Real.norm_of_nonneg hk0.le,
      Real.log_mul hk0.ne' (norm_ne_zero_iff.2 hv)]
  have hlt : l < m := by linarith [Real.log_pos hk]
  rcases lt_or_ge 1 m with h1 | h1
  · linarith [(abs_le.1 (hg.abs_mul_re_le c (1 - k * v))).2]
  have hl1 : -1 ≤ l := by linarith [(abs_le.1 (hg.abs_mul_re_le c (1 - v))).1]
  have := hg.radial_strictMono c θ ⟨hl1, by linarith⟩ ⟨by linarith, h1⟩ hlt
  simp only [← hkv, ← hv', mul_comm (c : ℂ).re] at this
  linarith

/-- Scaling by a factor at most one keeps a point above. -/
theorem mem_upperRegion_of_scale {c : Circle} {s s' : ℂ} (h : (c, s) ∈ upperRegion g) {k : ℝ}
    (hk : k ∈ Icc (0 : ℝ) 1) (hs : 1 - s' ^ 2 = (k : ℂ) * (1 - s ^ 2)) :
    (c, s') ∈ upperRegion g := by
  show ‖1 - s' ^ 2‖ < Real.exp (g (s' ^ 2) * (c : ℂ).re)
  rcases hk.2.eq_or_lt with rfl | hk1
  · rw [show s' ^ 2 = s ^ 2 by linear_combination (norm := (push_cast; ring)) -hs]
    exact h
  rcases eq_or_ne (1 - s' ^ 2) 0 with h0 | h0
  · rw [h0, norm_zero]
    exact Real.exp_pos _
  by_contra hle
  have hkp : 0 < k := lt_of_le_of_ne hk.1 fun e => h0 (by simp [hs, ← e])
  have hv : 1 - s ^ 2 = ((k⁻¹ : ℝ) : ℂ) * (1 - s' ^ 2) := by
    rw [hs, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hkp.ne', ofReal_one, one_mul]
  have hgap : 0 ≤ Real.log ‖1 - s' ^ 2‖ - g (1 - (1 - s' ^ 2)) * (c : ℂ).re := by
    rw [sub_sub_cancel, sub_nonneg, ← Real.log_exp (g _ * _)]
    exact Real.log_le_log (Real.exp_pos _) (not_lt.1 hle)
  have h' : Real.log ‖1 - s ^ 2‖ < g (s ^ 2) * (c : ℂ).re := by
    rw [← Real.log_exp (g _ * _)]
    exact Real.log_lt_log (norm_pos_iff.2 fun e => h0 (by simp [hs, e])) h
  have hlt := hg.gap_pos c h0 ((one_lt_inv₀ hkp).2 hk1) hgap
  rw [← hv, sub_sub_cancel] at hlt
  linarith

/-- Scaling by a factor at least one keeps a point below. -/
theorem mem_lowerRegion_of_scale {c : Circle} {s s' : ℂ} (h : (c, s) ∈ lowerRegion g) {k : ℝ}
    (hk : 1 ≤ k) (hs : 1 - s' ^ 2 = (k : ℂ) * (1 - s ^ 2)) :
    (c, s') ∈ lowerRegion g := by
  have hv0 : 1 - s ^ 2 ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans h)
  have hgap : 0 < Real.log ‖1 - s ^ 2‖ - g (1 - (1 - s ^ 2)) * (c : ℂ).re := by
    rw [sub_sub_cancel, sub_pos, ← Real.log_exp (g _ * _)]
    exact Real.log_lt_log (Real.exp_pos _) h
  show Real.exp _ < ‖1 - s' ^ 2‖
  rcases hk.eq_or_lt with rfl | hk1
  · rw [show s' ^ 2 = s ^ 2 by linear_combination (norm := (push_cast; ring)) -hs]
    exact h
  have hlt := hg.gap_pos c hv0 hk1 hgap.le
  rw [← hs, sub_sub_cancel, sub_pos] at hlt
  have hs' : 0 < ‖1 - s' ^ 2‖ := by
    rw [hs, norm_pos_iff]
    exact mul_ne_zero (ofReal_ne_zero.2 (by linarith)) hv0
  rw [← Real.exp_log hs']
  exact Real.exp_lt_exp.2 hlt

end IsSaddleProfile

open SeifertBlocks.Sweep (profile)

variable {ε : ℝ}

theorem profile_le (hε : 0 ≤ ε) (u : ℂ) : profile ε u ∈ Icc 0 ε :=
  ⟨mul_nonneg hε (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right hε (Real.smoothTransition.le_one _)⟩

theorem profile_const {u : ℂ} (hu : ‖u‖ ≤ 1 / 144) : profile ε u = ε := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Above, the imaginary axis is met in a disc near zero only; below, so is the real segment. -/
theorem profile_seam (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) {c : Circle} {s : ℂ} :
    ((c, s) ∈ upperRegion (profile ε) → s.re = 0 → 0 < (c : ℂ).re ∧ s.im ^ 2 < 2 * ε ∧
      1 + s.im ^ 2 < Real.exp (ε * (c : ℂ).re)) ∧
    ((c, s) ∈ lowerRegion (profile ε) → s.im = 0 → |s.re| ≤ 1 → (c : ℂ).re < 0 ∧
      s.re ^ 2 < 2 * ε ∧ Real.exp (ε * (c : ℂ).re) < 1 - s.re ^ 2) := by
  obtain ⟨hp0, hp1⟩ := profile_le hε.le (s ^ 2)
  have hc := abs_le.1 ((abs_re_le_norm (c : ℂ)).trans (le_of_eq (Circle.norm_coe c)))
  have hexp : Real.exp ε < 1 + 2 * ε := by
    refine lt_of_lt_of_le (Real.exp_bound_div_one_sub_of_interval' hε (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨fun h hre => ?_, fun h him hre => ?_⟩
  · have hv : ‖1 - s ^ 2‖ = 1 + s.im ^ 2 := by
      rw [show (1 : ℂ) - s ^ 2 = ((1 + s.im ^ 2 : ℝ) : ℂ) from
        Complex.ext (by simp [sq, hre]) (by simp [sq, hre]), norm_real,
        Real.norm_of_nonneg (by positivity)]
    have h' : 1 + s.im ^ 2 < Real.exp (profile ε (s ^ 2) * (c : ℂ).re) := hv ▸ h
    have h1 : 0 < profile ε (s ^ 2) * (c : ℂ).re :=
      Real.exp_lt_exp.1 (Real.exp_zero.le.trans_lt (by nlinarith [sq_nonneg s.im]))
    have hcp : 0 < (c : ℂ).re := pos_of_mul_pos_right h1 hp0
    have hs : s.im ^ 2 < 2 * ε := by
      have := Real.exp_le_exp.2 (show profile ε (s ^ 2) * (c : ℂ).re ≤ ε by nlinarith)
      linarith
    refine ⟨hcp, hs, ?_⟩
    rw [← profile_const (ε := ε) (u := s ^ 2) (by
      rw [norm_pow, Complex.sq_norm, normSq_apply, hre]; nlinarith)]
    exact h'
  · have hv : ‖1 - s ^ 2‖ = 1 - s.re ^ 2 := by
      rw [show (1 : ℂ) - s ^ 2 = ((1 - s.re ^ 2 : ℝ) : ℂ) from
        Complex.ext (by simp [sq, him]) (by simp [sq, him]), norm_real,
        Real.norm_of_nonneg (by nlinarith [sq_abs s.re, abs_nonneg s.re])]
    have h' : Real.exp (profile ε (s ^ 2) * (c : ℂ).re) < 1 - s.re ^ 2 := hv ▸ h
    have h1 : profile ε (s ^ 2) * (c : ℂ).re < 0 :=
      Real.exp_lt_exp.1 (lt_of_lt_of_le h' (by nlinarith [sq_nonneg s.re, Real.exp_zero]))
    have hcn : (c : ℂ).re < 0 := by
      by_contra hge
      exact h1.not_ge (mul_nonneg hp0 (not_lt.1 hge))
    have hs : s.re ^ 2 < 2 * ε := by
      have h2 := Real.add_one_le_exp (profile ε (s ^ 2) * (c : ℂ).re)
      nlinarith
    refine ⟨hcn, hs, ?_⟩
    rw [← profile_const (ε := ε) (u := s ^ 2) (by
      rw [norm_pow, Complex.sq_norm, normSq_apply, him]; nlinarith)]
    exact h'

/-- The discs have product neighbourhoods. -/
theorem profile_band (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) {c : Circle} {x y : ℝ} :
    (|x| ≤ 1 / 50 → 1 + y ^ 2 < Real.exp (ε * (c : ℂ).re) →
      (c, (⟨x, y⟩ : ℂ)) ∈ upperRegion (profile ε)) ∧
    (|y| ≤ 1 / 50 → x ^ 2 < 2 * ε → Real.exp (ε * (c : ℂ).re) < 1 - x ^ 2 →
      (c, (⟨x, y⟩ : ℂ)) ∈ lowerRegion (profile ε)) := by
  have hsq : ∀ x y : ℝ, (1 : ℂ) - (⟨x, y⟩ : ℂ) ^ 2 = ⟨1 - x ^ 2 + y ^ 2, -(2 * x * y)⟩ :=
    fun x y => Complex.ext (by simp [sq]; ring) (by simp [sq]; ring)
  have hn : ∀ x y : ℝ, ‖(⟨x, y⟩ : ℂ) ^ 2‖ = x ^ 2 + y ^ 2 := fun x y => by
    rw [norm_pow, Complex.sq_norm, normSq_mk]; ring
  refine ⟨fun hx h => ?_, fun hy hx2 h => ?_⟩
  · have hc := abs_le.1 ((abs_re_le_norm (c : ℂ)).trans (le_of_eq (Circle.norm_coe c)))
    have hx2 : x ^ 2 ≤ 1 / 2500 := by nlinarith [sq_abs x, abs_nonneg x]
    have hy2 : y ^ 2 < 2 * ε := by
      have h1 := Real.exp_le_exp.2 (show ε * (c : ℂ).re ≤ ε by nlinarith)
      have h2 := Real.exp_bound_div_one_sub_of_interval' hε (by linarith)
      rw [lt_div_iff₀ (by linarith)] at h2
      nlinarith [Real.exp_pos ε]
    show ‖1 - (⟨x, y⟩ : ℂ) ^ 2‖ < Real.exp (profile ε _ * _)
    rw [profile_const (by rw [hn]; linarith), hsq]
    refine lt_of_le_of_lt ?_ h
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_mk]
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 2 - x ^ 2 - 2 * y ^ 2 by linarith)]
  · have hy2 : y ^ 2 ≤ 1 / 2500 := by nlinarith [sq_abs y, abs_nonneg y]
    show Real.exp (profile ε _ * _) < ‖1 - (⟨x, y⟩ : ℂ) ^ 2‖
    rw [profile_const (by rw [hn]; linarith), hsq]
    refine lt_of_lt_of_le h (le_trans ?_ (Complex.re_le_norm _))
    show 1 - x ^ 2 ≤ 1 - x ^ 2 + y ^ 2
    nlinarith

end Manifold3.SeifertIsotopy

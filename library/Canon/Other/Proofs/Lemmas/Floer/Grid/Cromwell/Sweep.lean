import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sweeping an arc of the unit circle through the disc

For `0 < α < π` the two arcs from `1` to `exp (2 α i)` are the ends of a family of circular arcs
in the closed disc. They are parametrised so that both ends are run at constant angular speed and
each member is symmetric about its middle, where it comes nearest to the centre.
-/

noncomputable section

open Real Set
open scoped ContDiff Topology ComplexConjugate

namespace Canon.GridDiagram

variable {α u q : ℝ}

/-- The share of the far end in the point at time `q` of the arc of half angle `α`. -/
def arcShare (α q : ℝ) : ℝ := (1 + tan ((q - 1 / 2) * α) / tan (α / 2)) / 2

/-- The share of the far end in the point at time `q` of the arc at stage `u`. -/
def sweepShare (α u q : ℝ) : ℝ := (1 - u) * arcShare α q + u * arcShare (π - α) q

/-- The point dividing the chord from `1` to `exp (γ i)`. -/
def chordPoint (γ h : ℝ) : ℂ := ((1 - h : ℝ) : ℂ) + (h : ℂ) * Complex.exp ((γ : ℂ) * Complex.I)

/-- The arcs sweeping from the positive arc at `u = 0` to the negative one at `u = 1`. -/
def sweepArc (α u q : ℝ) : ℂ :=
  chordPoint (α + u * π) (sweepShare α u q) / chordPoint (u * π - α) (sweepShare α u q)

theorem cos_arc_pos (hα : α ∈ Ioo 0 π) (hq : q ∈ Icc (0 : ℝ) 1) :
    0 < cos ((q - 1 / 2) * α) :=
  cos_pos_of_mem_Ioo ⟨by nlinarith [hα.1, hα.2, hq.1], by nlinarith [hα.1, hα.2, hq.2]⟩

theorem tan_half_pos (hα : α ∈ Ioo 0 π) : 0 < tan (α / 2) :=
  tan_pos_of_pos_of_lt_pi_div_two (by linarith [hα.1]) (by linarith [hα.2])

theorem arcShare_zero (hα : α ∈ Ioo 0 π) : arcShare α 0 = 0 := by
  have := (tan_half_pos hα).ne'
  rw [arcShare, show (0 - 1 / 2) * α = -(α / 2) by ring, tan_neg]
  field_simp
  ring

theorem arcShare_one (hα : α ∈ Ioo 0 π) : arcShare α 1 = 1 := by
  have := (tan_half_pos hα).ne'
  rw [arcShare, show (1 - 1 / 2) * α = α / 2 by ring]
  field_simp
  ring

theorem arcShare_flip (α q : ℝ) : arcShare α (1 - q) = 1 - arcShare α q := by
  rw [arcShare, arcShare, show (1 - q - 1 / 2) * α = -((q - 1 / 2) * α) by ring, tan_neg]
  ring

theorem exists_hasDerivAt_arcShare (hα : α ∈ Ioo 0 π) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ D, 0 < D ∧ HasDerivAt (arcShare α) D q := by
  have hc := cos_arc_pos hα hq
  have h := HasDerivAt.comp q (Real.hasDerivAt_tan hc.ne')
    (((hasDerivAt_id' q).sub_const (1 / 2)).mul_const α)
  refine ⟨_, ?_, (((h.div_const (tan (α / 2))).const_add 1).div_const 2)⟩
  have := hα.1
  have := tan_half_pos hα
  positivity

theorem pi_sub_mem (hα : α ∈ Ioo 0 π) : π - α ∈ Ioo 0 π :=
  ⟨by linarith [hα.2], by linarith [hα.1]⟩

theorem exists_hasDerivAt_sweepShare (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : ∃ D, 0 < D ∧ HasDerivAt (sweepShare α u) D q := by
  obtain ⟨D, hD, h⟩ := exists_hasDerivAt_arcShare hα hq
  obtain ⟨D', hD', h'⟩ := exists_hasDerivAt_arcShare (pi_sub_mem hα) hq
  refine ⟨_, ?_, (h.const_mul (1 - u)).fun_add (h'.const_mul u)⟩
  rcases hu.2.eq_or_lt with rfl | h₁
  · linarith
  · nlinarith [hu.1, mul_pos (sub_pos.2 h₁) hD, mul_nonneg hu.1 hD'.le]

theorem sweepShare_strictMonoOn (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (sweepShare α u) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (fun q hq => ?_) fun q hq => ?_
  · obtain ⟨D, -, h⟩ := exists_hasDerivAt_sweepShare hα hu hq
    exact h.continuousAt.continuousWithinAt
  · obtain ⟨D, hD, h⟩ := exists_hasDerivAt_sweepShare hα hu (interior_subset hq)
    rwa [h.deriv]

theorem sweepShare_zero (hα : α ∈ Ioo 0 π) (u : ℝ) : sweepShare α u 0 = 0 := by
  simp [sweepShare, arcShare_zero hα, arcShare_zero (pi_sub_mem hα)]

theorem sweepShare_one (hα : α ∈ Ioo 0 π) (u : ℝ) : sweepShare α u 1 = 1 := by
  rw [sweepShare, arcShare_one hα, arcShare_one (pi_sub_mem hα)]
  ring

theorem sweepShare_flip (α u q : ℝ) : sweepShare α u (1 - q) = 1 - sweepShare α u q := by
  simp only [sweepShare, arcShare_flip]
  ring

theorem sweepShare_mem (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) :
    sweepShare α u q ∈ Icc (0 : ℝ) 1 := by
  have hm := (sweepShare_strictMonoOn hα hu).monotoneOn
  have h₀ := hm ⟨le_rfl, zero_le_one⟩ hq hq.1
  have h₁ := hm hq ⟨zero_le_one, le_rfl⟩ hq.2
  rw [sweepShare_zero hα] at h₀
  rw [sweepShare_one hα] at h₁
  exact ⟨h₀, h₁⟩

theorem chordPoint_re (γ h : ℝ) : (chordPoint γ h).re = 1 - h + h * cos γ := by
  simp [chordPoint, Complex.exp_ofReal_mul_I_re]

theorem chordPoint_im (γ h : ℝ) : (chordPoint γ h).im = h * sin γ := by
  simp [chordPoint, Complex.exp_ofReal_mul_I_im]

theorem normSq_chordPoint (γ h : ℝ) :
    Complex.normSq (chordPoint γ h) = 1 - 2 * (h * (1 - h)) * (1 - cos γ) := by
  rw [Complex.normSq_apply, chordPoint_re, chordPoint_im]
  linear_combination h ^ 2 * sin_sq_add_cos_sq γ

theorem chordPoint_ne_zero {γ : ℝ} (hγ : γ ∈ Ioo (-π) π) (h : ℝ) :
    chordPoint γ h ≠ 0 := by
  intro e
  have he := congrArg Complex.normSq e
  rw [normSq_chordPoint, map_zero] at he
  have hc : -1 < cos γ := by
    rcases (neg_one_le_cos γ).eq_or_lt with h' | h'
    · have hs : sin γ = 0 := by nlinarith [sin_sq_add_cos_sq γ]
      obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
      have h₁ : (k : ℝ) < 1 := by nlinarith [pi_pos, hγ.2]
      have h₂ : (-1 : ℝ) < k := by nlinarith [pi_pos, hγ.1]
      have : k = 0 := by
        have : k < 1 := by exact_mod_cast h₁
        have : -1 < k := by exact_mod_cast h₂
        omega
      subst this
      rw [show γ = 0 by simpa using hk.symm, cos_zero] at h'
      norm_num at h'
    · exact h'
  have hx : h * (1 - h) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * h - 1)]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (show 0 ≤ 1 - cos γ by linarith [cos_le_one γ])]

theorem chordPoint_zero (γ : ℝ) : chordPoint γ 0 = 1 := by simp [chordPoint]

theorem chordPoint_one (γ : ℝ) : chordPoint γ 1 = Complex.exp (γ * Complex.I) := by
  simp [chordPoint]

theorem sweepArc_denom_ne_zero (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1) (q : ℝ) :
    chordPoint (u * π - α) (sweepShare α u q) ≠ 0 :=
  chordPoint_ne_zero ⟨by nlinarith [hα.1, hα.2, hu.1, pi_pos],
    by nlinarith [hα.1, hα.2, hu.2, pi_pos]⟩ _

theorem chordPoint_arcShare (hα : α ∈ Ioo 0 π) (hq : q ∈ Icc (0 : ℝ) 1) :
    chordPoint α (arcShare α q) =
      ((cos (α / 2) / cos ((q - 1 / 2) * α) : ℝ) : ℂ) *
        Complex.exp (((q * α : ℝ) : ℂ) * Complex.I) := by
  have hc := (cos_arc_pos hα hq).ne'
  have hC : cos (α / 2) ≠ 0 :=
    (cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], by linarith [hα.2]⟩).ne'
  have hS : sin (α / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, pi_pos])).ne'
  have e₁ : cos α = 2 * cos (α / 2) ^ 2 - 1 := by
    rw [← cos_two_mul, show 2 * (α / 2) = α by ring]
  have e₂ : sin α = 2 * sin (α / 2) * cos (α / 2) := by
    rw [← sin_two_mul, show 2 * (α / 2) = α by ring]
  have es := sin_sq_add_cos_sq (α / 2)
  rw [show q * α = (q - 1 / 2) * α + α / 2 by ring, arcShare]
  generalize (q - 1 / 2) * α = t at hc ⊢
  apply Complex.ext
  · simp only [chordPoint_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      tan_eq_sin_div_cos, cos_add, e₁]
    field_simp
    linear_combination (2 * sin t * cos (α / 2)) * es
  · simp only [chordPoint_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      tan_eq_sin_div_cos, sin_add, e₂]
    field_simp
    ring

theorem chordPoint_neg (γ h : ℝ) : chordPoint (-γ) h = conj (chordPoint γ h) :=
  Complex.ext (by simp [chordPoint_re]) (by simp [chordPoint_im])

theorem chordPoint_arcShare_div (hα : α ∈ Ioo 0 π) (hq : q ∈ Icc (0 : ℝ) 1) :
    chordPoint α (arcShare α q) / chordPoint (-α) (arcShare α q) =
      Complex.exp (((2 * (q * α) : ℝ) : ℂ) * Complex.I) := by
  have hK : ((cos (α / 2) / cos ((q - 1 / 2) * α) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (div_ne_zero (cos_pos_of_mem_Ioo ⟨by linarith [hα.1, pi_pos], by linarith [hα.2]⟩).ne'
      (cos_arc_pos hα hq).ne')
  have hconj : conj (Complex.exp (((q * α : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((q * α : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_conj]
    simp
  rw [chordPoint_neg, chordPoint_arcShare hα hq, map_mul, Complex.conj_ofReal, hconj,
    mul_div_mul_left _ _ hK, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem sweepArc_start (hα : α ∈ Ioo 0 π) (hq : q ∈ Icc (0 : ℝ) 1) :
    sweepArc α 0 q = Complex.exp (((2 * (q * α) : ℝ) : ℂ) * Complex.I) := by
  have h : sweepShare α 0 q = arcShare α q := by simp [sweepShare]
  rw [sweepArc, h, show α + 0 * π = α by ring, show 0 * π - α = -α by ring,
    chordPoint_arcShare_div hα hq]

theorem sweepArc_finish (hα : α ∈ Ioo 0 π) (hq : q ∈ Icc (0 : ℝ) 1) :
    sweepArc α 1 q = Complex.exp (((2 * (q * (α - π)) : ℝ) : ℂ) * Complex.I) := by
  have h : sweepShare α 1 q = arcShare (π - α) q := by simp [sweepShare]
  have hp : ∀ x, chordPoint (α + 1 * π) x = chordPoint (-(π - α)) x := fun x =>
    Complex.ext (by simp [chordPoint_re, show -(π - α) = α - π by ring, cos_add_pi, cos_sub_pi])
      (by simp [chordPoint_im, show -(π - α) = α - π by ring, sin_add_pi, sin_sub_pi])
  rw [sweepArc, h, hp, show 1 * π - α = π - α by ring, ← inv_div,
    chordPoint_arcShare_div (pi_sub_mem hα) hq, ← Complex.exp_neg]
  congr 1
  push_cast
  ring

theorem sweepArc_zero (hα : α ∈ Ioo 0 π) (u : ℝ) : sweepArc α u 0 = 1 := by
  simp [sweepArc, sweepShare_zero hα, chordPoint_zero]

theorem sweepArc_one (hα : α ∈ Ioo 0 π) (u : ℝ) :
    sweepArc α u 1 = Complex.exp (((2 * α : ℝ) : ℂ) * Complex.I) := by
  rw [sweepArc, sweepShare_one hα, chordPoint_one, chordPoint_one, ← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem sweepArc_exp_ne (hα : α ∈ Ioo 0 π) (u : ℝ) :
    Complex.exp (((α + u * π : ℝ) : ℂ) * Complex.I) ≠
      Complex.exp (((u * π - α : ℝ) : ℂ) * Complex.I) := by
  intro h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have := congrArg Complex.im hk
  simp at this
  have h₁ : (k : ℝ) < 1 := by nlinarith [pi_pos, hα.2]
  have h₂ : (0 : ℝ) < k := by nlinarith [pi_pos, hα.1]
  have : k < 1 := by exact_mod_cast h₁
  have : 0 < k := by exact_mod_cast h₂
  omega

theorem sweepArc_injOn (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1) :
    InjOn (sweepArc α u) (Icc 0 1) := by
  intro a ha b hb h
  refine (sweepShare_strictMonoOn hα hu).injOn ha hb ?_
  rw [sweepArc, sweepArc, div_eq_div_iff (sweepArc_denom_ne_zero hα hu _)
    (sweepArc_denom_ne_zero hα hu _)] at h
  have h' : ((sweepShare α u a : ℂ) - sweepShare α u b) *
      (Complex.exp (((α + u * π : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((u * π - α : ℝ) : ℂ) * Complex.I)) = 0 := by
    simp only [chordPoint] at h
    push_cast at h ⊢
    linear_combination h
  exact Complex.ofReal_inj.1
    (sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right (sub_ne_zero.2 (sweepArc_exp_ne hα u))))

theorem exists_hasDerivAt_sweepArc (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : ∃ w, w ≠ 0 ∧ HasDerivAt (sweepArc α u) w q := by
  obtain ⟨D, hD, hs⟩ := exists_hasDerivAt_sweepShare hα hu hq
  have hc : ∀ γ : ℝ, HasDerivAt (fun x => chordPoint γ (sweepShare α u x))
      ((D : ℂ) * (Complex.exp ((γ : ℂ) * Complex.I) - 1)) q := fun γ =>
    (((hs.const_sub 1).ofReal_comp).fun_add (hs.ofReal_comp.mul_const _)).congr_deriv
      (by push_cast; ring)
  refine ⟨(D : ℂ) * (Complex.exp (((α + u * π : ℝ) : ℂ) * Complex.I) -
    Complex.exp (((u * π - α : ℝ) : ℂ) * Complex.I)) /
      chordPoint (u * π - α) (sweepShare α u q) ^ 2,
    div_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hD.ne')
      (sub_ne_zero.2 (sweepArc_exp_ne hα u))) (pow_ne_zero _ (sweepArc_denom_ne_zero hα hu _)),
    ((hc _).fun_div (hc _) (sweepArc_denom_ne_zero hα hu _)).congr_deriv ?_⟩
  congr 1
  simp only [chordPoint]
  push_cast
  ring

theorem sweepArc_ne_zero (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hne : q ≠ 1 / 2) : sweepArc α u q ≠ 0 := by
  refine div_ne_zero (fun e => hne ?_) (sweepArc_denom_ne_zero hα hu _)
  have h := sweepShare_mem hα hu hq
  have he := congrArg Complex.normSq e
  rw [normSq_chordPoint, map_zero] at he
  have hh : sweepShare α u q = 1 / 2 := by
    nlinarith [neg_one_le_cos (α + u * π), mul_nonneg h.1 (sub_nonneg.2 h.2),
      sq_nonneg (sweepShare α u q - 1 / 2)]
  refine (sweepShare_strictMonoOn hα hu).injOn hq ⟨by norm_num, by norm_num⟩ ?_
  have := sweepShare_flip α u (1 / 2)
  norm_num at this
  linarith

theorem normSq_sweepArc (α u q : ℝ) : Complex.normSq (sweepArc α u q) =
    (1 - 2 * (sweepShare α u q * (1 - sweepShare α u q)) * (1 - cos (α + u * π))) /
      (1 - 2 * (sweepShare α u q * (1 - sweepShare α u q)) * (1 - cos (u * π - α))) := by
  rw [sweepArc, map_div₀, normSq_chordPoint, normSq_chordPoint]

theorem cos_sweepArc_num_le (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1) :
    cos (α + u * π) ≤ cos (u * π - α) := by
  have h₁ : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα.1.le hα.2.le
  have h₂ : 0 ≤ sin (u * π) := sin_nonneg_of_nonneg_of_le_pi (by nlinarith [pi_pos, hu.1])
    (by nlinarith [pi_pos, hu.2])
  rw [cos_add, cos_sub]
  nlinarith

theorem normSq_sweepArc_le_one (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : Complex.normSq (sweepArc α u q) ≤ 1 := by
  have hd := Complex.normSq_pos.2 (sweepArc_denom_ne_zero hα hu q)
  rw [normSq_chordPoint] at hd
  rw [normSq_sweepArc, div_le_one hd]
  nlinarith [cos_sweepArc_num_le hα hu, mul_nonneg (sweepShare_mem hα hu hq).1
    (sub_nonneg.2 (sweepShare_mem hα hu hq).2)]

theorem normSq_sweepArc_flip (α u q : ℝ) :
    Complex.normSq (sweepArc α u (1 - q)) = Complex.normSq (sweepArc α u q) := by
  simp only [normSq_sweepArc, sweepShare_flip]
  ring_nf

theorem exists_hasDerivAt_normSq_sweepArc (hα : α ∈ Ioo 0 π) (hu : u ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ g, 0 ≤ g * (2 * q - 1) ∧
      HasDerivAt (fun x => Complex.normSq (sweepArc α u x)) g q := by
  obtain ⟨D, hD, hs⟩ := exists_hasDerivAt_sweepShare hα hu hq
  set h := sweepShare α u q with hh
  set a := 2 * (1 - cos (α + u * π))
  set b := 2 * (1 - cos (u * π - α))
  have hd : 0 < 1 - b * (h * (1 - h)) := by
    have hd := Complex.normSq_pos.2 (sweepArc_denom_ne_zero hα hu q)
    rw [normSq_chordPoint] at hd
    linarith
  have hx : HasDerivAt (fun x => sweepShare α u x * (1 - sweepShare α u x))
      (D * (1 - 2 * h)) q :=
    (hs.fun_mul (hs.const_sub 1)).congr_deriv (by rw [← hh]; ring)
  have hq' : 0 ≤ (2 * q - 1) * (2 * h - 1) := by
    have hm := (sweepShare_strictMonoOn hα hu).monotoneOn
    have hmid : sweepShare α u (1 / 2) = 1 / 2 := by
      have := sweepShare_flip α u (1 / 2)
      norm_num at this
      linarith
    rcases le_total q (1 / 2) with hle | hle
    · have := hm hq ⟨by norm_num, by norm_num⟩ hle
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have := hm ⟨by norm_num, by norm_num⟩ hq hle
      exact mul_nonneg (by linarith) (by linarith)
  refine ⟨(a - b) * D * (2 * h - 1) / (1 - b * (h * (1 - h))) ^ 2, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    refine div_nonneg ?_ (sq_nonneg _)
    have hab : 0 ≤ a - b := by linarith [cos_sweepArc_num_le hα hu]
    nlinarith [mul_nonneg (mul_nonneg hab hD.le) hq']
  · refine ((((hx.const_mul a).const_sub 1).fun_div ((hx.const_mul b).const_sub 1)
      hd.ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp only [normSq_sweepArc]
      ring
    · rw [← hh]
      congr 1
      ring

theorem contDiffAt_sweepArc (hα : α ∈ Ioo 0 π) {p : ℝ × ℝ} (hu : p.1 ∈ Icc (0 : ℝ) 1)
    (hq : p.2 ∈ Icc (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => sweepArc α p.1 p.2) p := by
  have ha : ∀ β ∈ Ioo (0 : ℝ) π, ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => arcShare β p.2) p :=
    fun β hβ => (contDiffAt_const.add (((Real.contDiffAt_tan.2 (cos_arc_pos hβ hq).ne').comp p
      ((contDiffAt_snd.sub contDiffAt_const).mul contDiffAt_const)).div_const _)).div_const _
  have hs : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => sweepShare α p.1 p.2) p :=
    ((contDiffAt_const.sub contDiffAt_fst).mul (ha α hα)).add
      (contDiffAt_fst.mul (ha _ (pi_sub_mem hα)))
  have hof : ∀ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g p →
      ContDiffAt ℝ ∞ (fun p => (g p : ℂ)) p :=
    fun g hg => Complex.ofRealCLM.contDiff.contDiffAt.comp p hg
  have hc : ∀ g : ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g p →
      ContDiffAt ℝ ∞ (fun p => chordPoint (g p) (sweepShare α p.1 p.2)) p :=
    fun g hg => (hof _ (contDiffAt_const.sub hs)).add
      ((hof _ hs).mul ((hof _ hg).mul contDiffAt_const).cexp)
  simp only [sweepArc, div_eq_mul_inv]
  exact (hc _ (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const))).mul
    ((hc _ ((contDiffAt_fst.mul contDiffAt_const).sub contDiffAt_const)).inv
      (sweepArc_denom_ne_zero hα hu _))

end Canon.GridDiagram

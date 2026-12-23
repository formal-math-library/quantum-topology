/-
The core of a leaf with one twist and the ribbon about it, in coordinates about the axis.
-/
import Canon.Lemmas.Clasper.TwistedYLeaf
import Canon.Lemmas.Skein.SmoothTransitionHalf
import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.PoincareStar.Twist

/-!
# The core of a twisted leaf

The twist `Canon.PoincareStar.twist` of a leaf turns the half planes about its axis about the points
where they meet the hairpin.  A closed curve about the axis which runs along the hairpin there is
fixed by the twist, and a ribbon in the leaf turns once about this curve.

## Main definitions and results

* `Links5.TwistedStar.coreDist`: the distance of the curve from the axis, by the direction.
* `Links5.TwistedStar.coreRibbon`: the direction of the ribbon, which turns `-1` times.
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff

namespace Links5.TwistedStar

open Canon.PoincareStar
open Clasper (re_sq_add_im_sq)

variable {e : ℂ}

/-! ### The curve -/

/-- The step from the part of the curve on the hairpin to the part at the edge. -/
def coreStep (x : ℝ) : ℝ := Real.smoothTransition (2 * x + 9 / 5)

/-- One over the distance of the hairpin from the axis in the direction `e`. -/
def hairInv (e : ℂ) : ℝ := (√(e.re ^ 2 + 6 * e.im ^ 2) - e.re) / 3

/-- The distance of the core from the axis in the direction `e`. -/
def coreDist (e : ℂ) : ℝ :=
  ((1 - coreStep e.re) * hairInv e + coreStep e.re * ((8 - 3 * e.re) / 10))⁻¹

theorem coreStep_mem (x : ℝ) : 0 ≤ coreStep x ∧ coreStep x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem hairInv_eq (he : ‖e‖ = 1) : hairInv e = (√(6 - 5 * e.re ^ 2) - e.re) / 3 := by
  rw [hairInv, show e.re ^ 2 + 6 * e.im ^ 2 = 6 - 5 * e.re ^ 2 by linarith [re_sq_add_im_sq he]]

theorem hairInv_le (he : ‖e‖ = 1) : hairInv e ≤ 10 / 9 := by
  have h := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
  have h1 : √(6 - 5 * e.re ^ 2) ≤ 10 / 3 + e.re :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg (e.re + 5 / 9)]⟩
  rw [hairInv_eq he]
  linarith

theorem hairInv_ge (he : ‖e‖ = 1) (h : e.re ≤ 0) : 2 / 3 ≤ hairInv e := by
  have h' := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
  have h1 : 2 + e.re ≤ √(6 - 5 * e.re ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hairInv_eq he]
  linarith

theorem hairInv_nonneg (he : ‖e‖ = 1) : 0 ≤ hairInv e := by
  have h' := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
  have h1 : e.re ≤ √(6 - 5 * e.re ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hairInv_eq he]
  linarith

theorem coreDist_den_pos (he : ‖e‖ = 1) :
    0 < (1 - coreStep e.re) * hairInv e + coreStep e.re * ((8 - 3 * e.re) / 10) := by
  have h' := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
  obtain ⟨h0, h1⟩ := coreStep_mem e.re
  rcases le_or_gt e.re 0 with h | h
  · nlinarith [hairInv_ge he h]
  · have hs : coreStep e.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    rw [hs]
    linarith

theorem coreDist_ge (he : ‖e‖ = 1) : 9 / 10 ≤ coreDist e := by
  have h' := abs_le.1 ((Complex.abs_re_le_norm e).trans he.le)
  obtain ⟨h0, h1⟩ := coreStep_mem e.re
  rw [coreDist, le_inv_comm₀ (by norm_num) (coreDist_den_pos he)]
  nlinarith [hairInv_le he]

theorem coreDist_le (he : ‖e‖ = 1) (h : e.re ≤ 0) : coreDist e ≤ 3 / 2 := by
  obtain ⟨h0, h1⟩ := coreStep_mem e.re
  rw [coreDist, inv_le_comm₀ (coreDist_den_pos he) (by norm_num)]
  nlinarith [hairInv_ge he h]

theorem coreDist_of_ge (h : -2 / 5 ≤ e.re) : coreDist e = 10 / (8 - 3 * e.re) := by
  have hs : coreStep e.re = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [coreDist, hs, sub_self, zero_mul, zero_add, one_mul, inv_div]

/-- On the far side of the axis the curve runs along the hairpin. -/
theorem coreDist_mul_re (h : e.re ≤ -9 / 10) : coreDist e * e.re = hairAt (e.im / e.re) := by
  have hs : coreStep e.re = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have hx : e.re < 0 := by linarith
  have h1 : √(1 + 6 * (e.im / e.re) ^ 2) = √(e.re ^ 2 + 6 * e.im ^ 2) / -e.re := by
    rw [← Real.sqrt_sq (show 0 ≤ -e.re by linarith), ← Real.sqrt_div' _ (sq_nonneg _)]
    congr 1
    field_simp [hx.ne]
  have h2 := Real.sqrt_nonneg (e.re ^ 2 + 6 * e.im ^ 2)
  rw [coreDist, hs, sub_zero, one_mul, zero_mul, add_zero, hairInv, hairAt, h1]
  generalize √(e.re ^ 2 + 6 * e.im ^ 2) = s at h2 ⊢
  have h3 : s - e.re ≠ 0 := by linarith
  have h4 : 1 + s / -e.re = (s - e.re) / -e.re := by field_simp [hx.ne]; ring
  rw [h4, inv_div, div_div_eq_mul_div]
  field_simp

theorem contDiffAt_coreDist (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ coreDist e := by
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) e := Complex.reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) e := Complex.imCLM.contDiff.contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun z : ℂ => coreStep z.re) e :=
    Real.smoothTransition.contDiff.contDiffAt.comp e
      ((contDiffAt_const.mul hre).add contDiffAt_const)
  have h0 : e.re ^ 2 + 6 * e.im ^ 2 ≠ 0 := by nlinarith [re_sq_add_im_sq he, sq_nonneg e.im]
  have hL : ContDiffAt ℝ ∞ hairInv e :=
    ((((hre.pow 2).add (contDiffAt_const.mul (him.pow 2))).sqrt h0).sub hre).div_const 3
  exact (((contDiffAt_const.sub hs).mul hL).add (hs.mul
    ((contDiffAt_const.sub (contDiffAt_const.mul hre)).div_const 10))).inv (coreDist_den_pos he).ne'

/-! ### The ribbon -/

/-- The turn of the ribbon in the direction `e`. -/
def coreTurn (e : ℂ) : ℂ :=
  if e.re < 0 then Complex.exp (-(twistAngle (e.im / e.re) : ℂ) * Complex.I) else 1

/-- The direction of the ribbon over the direction `e`. -/
def coreRibbon (e : ℂ) : ℂ := -((1 / 64 : ℝ) * coreTurn e)

theorem norm_coreTurn (e : ℂ) : ‖coreTurn e‖ = 1 := by
  rw [coreTurn]
  split_ifs
  · rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  · exact norm_one

theorem norm_coreRibbon (e : ℂ) : ‖coreRibbon e‖ = 1 / 64 := by
  rw [coreRibbon, norm_neg, norm_mul, norm_coreTurn, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)]

/-- Away from the far side of the axis the ribbon does not turn. -/
theorem coreTurn_eq_one (h : 0 ≤ e.re ∨ -e.re ≤ 4 * |e.im|) : coreTurn e = 1 := by
  rw [coreTurn]
  split_ifs with hre
  · have h' := h.resolve_left (not_le.2 hre)
    have ht : 1 / 4 ≤ |e.im / e.re| := by
      rw [abs_div, abs_of_neg hre, le_div_iff₀ (by linarith)]
      linarith
    rcases le_abs'.1 ht with ht | ht
    · simp [twistAngle_of_le (by linarith : e.im / e.re ≤ -1 / 4)]
    · rw [twistAngle_of_ge ht]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  · rfl

theorem contDiffAt_coreTurn (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ coreTurn e := by
  rcases lt_or_ge e.re 0 with h | h
  · have hev : coreTurn =ᶠ[𝓝 e] fun z =>
        Complex.exp (((-twistAngle (z.im / z.re) : ℝ) : ℂ) * Complex.I) := by
      filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds h] with z hz
      rw [coreTurn, if_pos hz, Complex.ofReal_neg]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hθ : ContDiffAt ℝ ∞ (fun z : ℂ => -twistAngle (z.im / z.re)) e :=
      (contDiff_twistAngle.contDiffAt.comp e (Complex.imCLM.contDiff.contDiffAt.div
        Complex.reCLM.contDiff.contDiffAt h.ne)).neg
    exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp e hθ).mul contDiffAt_const).cexp
  · refine (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    have hlt : -e.re < 4 * |e.im| ∨ 0 < e.re := by
      rcases h.eq_or_lt with h | h
      · refine Or.inl ?_
        have := re_sq_add_im_sq he
        rw [← h] at this ⊢
        have h1 : e.im ≠ 0 := fun h0 => by norm_num [h0] at this
        have := abs_pos.2 h1
        linarith
      · exact Or.inr h
    rcases hlt with h | h
    · filter_upwards [(isOpen_lt Complex.continuous_re.neg
        (continuous_const.mul Complex.continuous_im.abs)).mem_nhds h] with z hz
      exact coreTurn_eq_one (Or.inr (le_of_lt hz))
    · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds h] with z hz
      exact coreTurn_eq_one (Or.inl (le_of_lt hz))

theorem contDiffAt_coreRibbon (he : ‖e‖ = 1) : ContDiffAt ℝ ∞ coreRibbon e :=
  (contDiffAt_const.mul (contDiffAt_coreTurn he)).neg

theorem coreRibbon_ne_zero (e : ℂ) : coreRibbon e ≠ 0 := fun h => by
  have := norm_coreRibbon e
  norm_num [h] at this

/-- The product of the turn over `e` and `e` is nowhere a negative real number or zero. -/
theorem coreTurn_mul_mem (he : ‖e‖ = 1) : coreTurn e * e ∈ Complex.slitPlane := by
  have hu := re_sq_add_im_sq he
  rcases lt_or_ge e.re 0 with h | h
  · set θ := twistAngle (e.im / e.re) with hθ
    have hmul : coreTurn e * e = ⟨e.re * Real.cos θ + e.im * Real.sin θ,
        e.im * Real.cos θ - e.re * Real.sin θ⟩ := by
      have h0 : coreTurn e = ⟨Real.cos θ, -Real.sin θ⟩ := by
        rw [coreTurn, if_pos h, ← Complex.ofReal_neg]
        exact Complex.ext ((Complex.exp_ofReal_mul_I_re _).trans (Real.cos_neg _))
          ((Complex.exp_ofReal_mul_I_im _).trans (Real.sin_neg _))
      rw [h0]
      refine Complex.ext ?_ ?_ <;> simp <;> ring
    rw [hmul, Complex.mem_slitPlane_iff]
    by_contra hcon
    rw [not_or, not_lt, not_not] at hcon
    obtain ⟨h1, h2⟩ := hcon
    have hcs := Real.sin_sq_add_cos_sq θ
    have h3 : (e.re * Real.cos θ + e.im * Real.sin θ) ^ 2 = 1 := by
      have : (e.re * Real.cos θ + e.im * Real.sin θ) ^ 2 +
        (e.im * Real.cos θ - e.re * Real.sin θ) ^ 2 =
          (e.re ^ 2 + e.im ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      have h2' : e.im * Real.cos θ - e.re * Real.sin θ = 0 := h2
      rw [h2', hu, hcs] at this
      linarith
    have h4 : e.re * Real.cos θ + e.im * Real.sin θ = -1 := by
      have h1' : e.re * Real.cos θ + e.im * Real.sin θ ≤ 0 := h1
      nlinarith
    have h2' : e.im * Real.cos θ - e.re * Real.sin θ = 0 := h2
    -- the direction is the opposite of the turn
    have hx : e.re = -Real.cos θ := by
      linear_combination Real.cos θ * h4 - Real.sin θ * h2' - e.re * hcs
    have hy : e.im = -Real.sin θ := by
      linear_combination Real.sin θ * h4 + Real.cos θ * h2' - e.im * hcs
    have hpi := Real.pi_pos
    rcases lt_trichotomy e.im 0 with hi | hi | hi
    · -- the angle lies between `π` and `2π`
      have h7 : 1 / 2 ≤ Real.smoothTransition (2 * (e.im / e.re) + 1 / 2) :=
        Skein.smoothTransition_half.ge.trans (Real.smoothTransition.monotone (by
          linarith [div_pos_of_neg_of_neg hi h]))
      have h8 := Real.smoothTransition.le_one (2 * (e.im / e.re) + 1 / 2)
      have h9 : Real.sin θ ≤ 0 := by
        rw [← Real.sin_sub_two_pi]
        refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;> rw [hθ, twistAngle] <;> nlinarith
      linarith
    · have h7 : θ = Real.pi := by
        rw [hθ, twistAngle, hi, zero_div, mul_zero, zero_add, Skein.smoothTransition_half]
        ring
      rw [h7, Real.cos_pi] at hx
      linarith
    · -- the angle lies between `0` and `π`
      have h7 : Real.smoothTransition (2 * (e.im / e.re) + 1 / 2) ≤ 1 / 2 :=
        (Real.smoothTransition.monotone (by linarith [div_neg_of_pos_of_neg hi h])).trans
          Skein.smoothTransition_half.le
      have h8 := Real.smoothTransition.nonneg (2 * (e.im / e.re) + 1 / 2)
      have h9 : 0 ≤ Real.sin θ := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_ <;> rw [hθ, twistAngle] <;> nlinarith
      linarith
  · rw [coreTurn_eq_one (Or.inl h), one_mul, Complex.mem_slitPlane_iff]
    rcases h.eq_or_lt with h | h
    · refine Or.inr fun h0 => ?_
      rw [h0, ← h] at hu
      norm_num at hu
    · exact Or.inl h

/-- The ribbon turns `-1` times about the curve. -/
theorem coreRibbon_mul_mem (he : ‖e‖ = 1) :
    -(coreRibbon e * e ^ (-(-1 : ℤ))) ∈ Complex.slitPlane := by
  have h := coreTurn_mul_mem he
  have h1 : -(coreRibbon e * e ^ (-(-1 : ℤ))) = ((1 / 64 : ℝ) : ℂ) * (coreTurn e * e) := by
    rw [coreRibbon, neg_neg, zpow_one]
    ring
  rw [Complex.mem_slitPlane_iff] at h
  rw [h1, Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  exact h.imp (fun h => mul_pos (by norm_num) h) fun h => mul_ne_zero (by norm_num) h

end Links5.TwistedStar

/-
The saddle surface unrolled on the plane with slits.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Blowup
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SaddleSurface
import Mathlib.Data.Real.Sign

/-!
# The sheets of the saddle surface

A point `(x, ψ)` of the plane gives the point of the saddle surface with circle coordinate
`exp (2π ψ i)` over the angle `4π x`, on the sheet given by the sign of `sin (2π x)`. Off the
slits this is continuous, periodic and injective up to the periods, and it covers the surface less
the circle of real `s` in `(-1, 1)`; the lines `x = k/2` go to the points with `re s = 0`. On
each slit the two sheets give the two halves of that circle.

## Main definitions

* `Manifold3.SeifertIsotopy.IsSaddleProfile.sheet`,
  `Manifold3.SeifertIsotopy.IsSaddleProfile.fullSheet`

## Main results

* `Manifold3.SeifertIsotopy.IsSaddleProfile.continuousAt_fullSheet`
* `Manifold3.SeifertIsotopy.IsSaddleProfile.exists_sheet_eq`
* `Manifold3.SeifertIsotopy.IsSaddleProfile.fullSheet_eq_iff`
-/

open Set Function Filter Topology Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A continuous function times the sign of another, where the second vanishes only with it. -/
theorem continuousAt_sign_mul {X : Type*} [TopologicalSpace X] {f h : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hh : ContinuousAt h x) (h0 : h x = 0 → f x = 0) :
    ContinuousAt (fun y => Real.sign (h y) * f y) x := by
  rcases lt_trichotomy (h x) 0 with hlt | he | hlt
  · refine hf.neg.congr ?_
    filter_upwards [hh.eventually_lt continuousAt_const hlt] with y hy
    simp [Real.sign_of_neg hy]
  · rw [ContinuousAt, h0 he, mul_zero]
    refine squeeze_zero_norm (a := fun y => |f y|) (fun y => ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_of_le_one_left (abs_nonneg _) ?_
      rcases Real.sign_apply_eq (h y) with hs | hs | hs <;> simp [hs]
    · simpa [h0 he] using hf.abs.tendsto
  · refine hf.congr ?_
    filter_upwards [continuousAt_const.eventually_lt hh hlt] with y hy
    simp [Real.sign_of_pos hy]

namespace IsSaddleProfile

open Blowup

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- The point `1 - s²` over a point of the torus does not depend on the choice of the angle. -/
theorem value_add_int (c : Circle) (θ : ℝ) (n : ℤ) :
    hg.value c (θ + n * (2 * π)) = hg.value c θ := by
  set s := halfPower (1 - hg.value c θ)
  have hs : s ^ 2 = 1 - hg.value c θ := halfPower_sq _
  have h := hg.eq_value (hg.mem_of_sq_eq hs) (θ := θ + n * (2 * π)) (by
    rw [hs, sub_sub_cancel]
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (hg.value c θ)]
    congr 1
    have harg : Complex.exp (θ * Complex.I) = Complex.exp (((θ + n * (2 * π)) : ℝ) * Complex.I) := by
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
      push_cast
      ring
    rw [← harg]
    have hv : hg.value c θ = (‖hg.value c θ‖ : ℂ) * Complex.exp (θ * Complex.I) := by
      rw [value, Complex.norm_exp, Complex.exp_add]
      simp
    have hne : (‖hg.value c θ‖ : ℂ) ≠ 0 := by simp [value]
    exact mul_left_cancel₀ hne ((Complex.norm_mul_exp_arg_mul_I _).trans hv))
  rw [hs, sub_sub_cancel] at h
  exact h.symm

/-- The point `s²` over `(x, ψ)`. -/
def radicand (q : ℝ × ℝ) : ℂ :=
  1 - hg.value (Circle.exp (2 * π * q.2)) (4 * π * q.1)

/-- The size of the real part of a square root of the radicand. -/
def rootRe (q : ℝ × ℝ) : ℝ :=
  √((‖hg.radicand q‖ + (hg.radicand q).re) / 2)

/-- The size of the imaginary part of a square root of the radicand. -/
def rootIm (q : ℝ × ℝ) : ℝ :=
  √((‖hg.radicand q‖ - (hg.radicand q).re) / 2)

/-- The point over `(x, ψ)` on the sheet `σ`. -/
def sheet (σ : ℝ) (q : ℝ × ℝ) : ℂ :=
  ⟨-σ * hg.rootRe q, Real.sign (cos (2 * π * q.1)) * hg.rootIm q⟩

/-- The point over `(x, ψ)` on the sheet of the sign of `sin (2π x)`. -/
def fullSheet (q : ℝ × ℝ) : ℂ :=
  hg.sheet (Real.sign (sin (2 * π * q.1))) q

theorem continuous_radicand : Continuous hg.radicand :=
  continuous_const.sub (hg.continuous_value.comp
    (f := fun q : ℝ × ℝ => (Circle.exp (2 * π * q.2), 4 * π * q.1)) (by fun_prop))

theorem continuous_rootRe : Continuous hg.rootRe :=
  (((hg.continuous_radicand.norm).add
    (Complex.continuous_re.comp hg.continuous_radicand)).div_const 2).sqrt

theorem continuous_rootIm : Continuous hg.rootIm :=
  (((hg.continuous_radicand.norm).sub
    (Complex.continuous_re.comp hg.continuous_radicand)).div_const 2).sqrt

theorem radicand_re_im (q : ℝ × ℝ) :
    ∃ l : ℝ, (hg.radicand q).re = 1 - exp l * cos (4 * π * q.1) ∧
      (hg.radicand q).im = -(exp l * sin (4 * π * q.1)) ∧
      (0 ≤ cos (2 * π * q.2) → sin (2 * π * q.1) = 0 → 0 ≤ l) ∧
      (cos (2 * π * q.2) ≤ 0 → sin (2 * π * q.1) = 0 → l ≤ 0) ∧
      (0 < cos (2 * π * q.2) → sin (2 * π * q.1) = 0 → 0 < l) := by
  obtain ⟨hre, him⟩ := hg.value_re_im (Circle.exp (2 * π * q.2)) (4 * π * q.1)
  refine ⟨hg.radius (Circle.exp (2 * π * q.2)) (4 * π * q.1), by simp [radicand, hre],
    by simp [radicand, him], ?_⟩
  have hs := (hg.radius_spec (Circle.exp (2 * π * q.2)) (4 * π * q.1)).2
  have hc : ((Circle.exp (2 * π * q.2) : Circle) : ℂ).re = cos (2 * π * q.2) := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  set u := 1 - Complex.exp ((hg.radius (Circle.exp (2 * π * q.2)) (4 * π * q.1) : ℂ) +
    ((4 * π * q.1 : ℝ) : ℂ) * Complex.I)
  rw [hc] at hs
  have hn := hg.nonneg u
  refine ⟨fun h _ => hs ▸ mul_nonneg h hn, fun h _ => hs ▸ mul_nonpos_of_nonpos_of_nonneg h hn,
    fun h hsin => lt_of_le_of_ne (hs ▸ mul_nonneg h.le hn) fun h0 => ?_⟩
  have hu : u = 0 := by
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hsin
    rw [show u = 1 - Complex.exp ((hg.radius (Circle.exp (2 * π * q.2)) (4 * π * q.1) : ℂ) +
      ((4 * π * q.1 : ℝ) : ℂ) * Complex.I) from rfl, ← h0, Complex.ofReal_zero, zero_add,
      show 4 * π * q.1 = k * (2 * π) by linarith]
    rw [sub_eq_zero, eq_comm, Complex.exp_eq_one_iff]
    exact ⟨k, by push_cast; ring⟩
  rw [hu, ← h0, eq_comm, mul_eq_zero] at hs
  exact hs.elim h.ne' hg.pos.ne'

theorem rootRe_sq (q : ℝ × ℝ) :
    hg.rootRe q ^ 2 = (‖hg.radicand q‖ + (hg.radicand q).re) / 2 := by
  rw [rootRe, sq_sqrt]
  linarith [abs_le.1 (Complex.abs_re_le_norm (hg.radicand q))]

theorem rootIm_sq (q : ℝ × ℝ) :
    hg.rootIm q ^ 2 = (‖hg.radicand q‖ - (hg.radicand q).re) / 2 := by
  rw [rootIm, sq_sqrt]
  linarith [abs_le.1 (Complex.abs_re_le_norm (hg.radicand q))]

theorem rootRe_mul_rootIm (q : ℝ × ℝ) :
    hg.rootRe q * hg.rootIm q = |(hg.radicand q).im| / 2 := by
  have h := Complex.sq_norm (hg.radicand q)
  rw [Complex.normSq_apply] at h
  have hne := abs_le.1 (Complex.abs_re_le_norm (hg.radicand q))
  rw [rootRe, rootIm, ← sqrt_mul (by linarith), show (‖hg.radicand q‖ + (hg.radicand q).re) / 2 *
    ((‖hg.radicand q‖ - (hg.radicand q).re) / 2) = ((hg.radicand q).im / 2) ^ 2 by nlinarith,
    sqrt_sq_eq_abs, abs_div, abs_two]

omit hg in
theorem four_pi (x : ℝ) :
    sin (4 * π * x) = 2 * sin (2 * π * x) * cos (2 * π * x) ∧
      cos (4 * π * x) = 2 * cos (2 * π * x) ^ 2 - 1 ∧
      cos (4 * π * x) = 1 - 2 * sin (2 * π * x) ^ 2 := by
  rw [show 4 * π * x = 2 * (2 * π * x) by ring, sin_two_mul, cos_two_mul]
  refine ⟨rfl, rfl, ?_⟩
  linarith [sin_sq_add_cos_sq (2 * π * x)]

theorem rootIm_eq_zero {q : ℝ × ℝ} (h : cos (2 * π * q.1) = 0) : hg.rootIm q = 0 := by
  obtain ⟨l, hre, him, -⟩ := hg.radicand_re_im q
  obtain ⟨hs, hc, -⟩ := four_pi q.1
  rw [hs, h] at him
  rw [hc, h] at hre
  have : ‖hg.radicand q‖ = (hg.radicand q).re := by
    rw [← Complex.abs_re_eq_norm.2 (by simpa using him), abs_of_pos]
    rw [hre]
    linarith [exp_pos l]
  rw [rootIm, this, sub_self, zero_div, sqrt_zero]

theorem rootRe_eq_zero {q : ℝ × ℝ} (h : sin (2 * π * q.1) = 0) (hψ : 0 ≤ cos (2 * π * q.2)) :
    hg.rootRe q = 0 := by
  obtain ⟨l, hre, him, hl, -⟩ := hg.radicand_re_im q
  obtain ⟨hs, -, hc⟩ := four_pi q.1
  rw [hs, h] at him
  rw [hc, h] at hre
  have : ‖hg.radicand q‖ = -(hg.radicand q).re := by
    rw [← Complex.abs_re_eq_norm.2 (by simpa using him), abs_of_nonpos]
    rw [hre]
    linarith [one_le_exp (hl hψ h)]
  rw [rootRe, this, neg_add_cancel, zero_div, sqrt_zero]

theorem continuous_sheet (σ : ℝ) : Continuous (hg.sheet σ) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  have him : ContinuousAt (fun p : ℝ × ℝ => Real.sign (cos (2 * π * p.1)) * hg.rootIm p) q :=
    continuousAt_sign_mul hg.continuous_rootIm.continuousAt (by fun_prop) hg.rootIm_eq_zero
  exact (Complex.equivRealProdCLM.symm.continuous.continuousAt).comp
    (f := fun p => (-σ * hg.rootRe p, Real.sign (cos (2 * π * p.1)) * hg.rootIm p))
    ((continuousAt_const.mul hg.continuous_rootRe.continuousAt).prodMk him)

/-- **Off the slits the point of the sheets is continuous.** -/
theorem continuousAt_fullSheet {q : ℝ × ℝ} (hq : q ∉ slits) : ContinuousAt hg.fullSheet q := by
  have hre : ContinuousAt (fun p : ℝ × ℝ => Real.sign (sin (2 * π * p.1)) * hg.rootRe p) q :=
    continuousAt_sign_mul hg.continuous_rootRe.continuousAt (by fun_prop) fun h0 =>
      hg.rootRe_eq_zero h0 (not_le.1 fun hc => hq ⟨h0, hc⟩).le
  have him : ContinuousAt (fun p : ℝ × ℝ => Real.sign (cos (2 * π * p.1)) * hg.rootIm p) q :=
    continuousAt_sign_mul hg.continuous_rootIm.continuousAt (by fun_prop) hg.rootIm_eq_zero
  refine ((Complex.equivRealProdCLM.symm.continuous.continuousAt).comp
    (f := fun p : ℝ × ℝ => (-(Real.sign (sin (2 * π * p.1)) * hg.rootRe p),
      Real.sign (cos (2 * π * p.1)) * hg.rootIm p)) (hre.neg.prodMk him)).congr
    (Eventually.of_forall fun p => ?_)
  apply Complex.ext <;> simp [fullSheet, sheet]

/-- A sheet through `q`: a sign that agrees with that of `sin (2π x)`. -/
theorem sheet_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ} (h : 0 ≤ σ * sin (2 * π * q.1)) :
    hg.sheet σ q ^ 2 = hg.radicand q := by
  obtain ⟨l, -, him, -⟩ := hg.radicand_re_im q
  obtain ⟨hs, -, -⟩ := four_pi q.1
  have hP := hg.rootRe_sq q
  have hQ := hg.rootIm_sq q
  have hPQ := hg.rootRe_mul_rootIm q
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  set C := cos (2 * π * q.1) with hC
  apply Complex.ext
  · simp only [sq, sheet, Complex.mul_re, ← hC]
    rcases eq_or_ne C 0 with h0 | h0
    · rw [hg.rootIm_eq_zero h0] at hQ ⊢
      linear_combination (hg.rootRe q * hg.rootRe q) * hσ2 + hP - hQ
    · have hsg : Real.sign C * Real.sign C = 1 := by
        rcases Real.sign_apply_eq_of_ne_zero C h0 with hh | hh <;> simp [hh]
      linear_combination (hg.rootRe q * hg.rootRe q) * hσ2 + hP - hQ -
        (hg.rootIm q * hg.rootIm q) * hsg
  · simp only [sq, sheet, Complex.mul_im, ← hC]
    rw [hs] at him
    have hkey : σ * Real.sign C * |(hg.radicand q).im| = -(hg.radicand q).im := by
      rw [him, abs_neg, abs_mul, abs_of_pos (exp_pos l), neg_neg, abs_mul, abs_mul,
        abs_of_pos (two_pos (α := ℝ))]
      have hS : σ * |sin (2 * π * q.1)| = sin (2 * π * q.1) := by
        rcases hσ with rfl | rfl
        · rw [abs_of_nonneg (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith)]; ring
      have hCC : Real.sign C * |C| = C := by
        rcases lt_trichotomy C 0 with hh | hh | hh <;>
          simp [hh, Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos]
      linear_combination (2 * exp l * Real.sign C * |C|) * hS +
        (2 * exp l * sin (2 * π * q.1)) * hCC
    linear_combination (-2 * σ * Real.sign C) * hPQ - hkey

theorem sheet_mem {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ} (h : 0 ≤ σ * sin (2 * π * q.1)) :
    (Circle.exp (2 * π * q.2), hg.sheet σ q) ∈ saddleSurface g :=
  hg.mem_of_sq_eq (hg.sheet_sq hσ h)

/-- Off the slits the sheets agree with the sheet of the sign. -/
theorem sheet_eq_fullSheet {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ}
    (h : 0 ≤ σ * sin (2 * π * q.1)) (hq : q ∉ slits) : hg.sheet σ q = hg.fullSheet q := by
  rcases eq_or_ne (sin (2 * π * q.1)) 0 with h0 | h0
  · rw [fullSheet, sheet, sheet, hg.rootRe_eq_zero h0 (not_le.1 fun hc => hq ⟨h0, hc⟩).le]
    simp
  · rcases hσ with rfl | rfl
    · rw [fullSheet, Real.sign_of_pos (lt_of_le_of_ne (by linarith) h0.symm)]
    · rw [fullSheet, Real.sign_of_neg (lt_of_le_of_ne (by linarith) h0)]

omit hg in
theorem exists_sign (q : ℝ × ℝ) : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * sin (2 * π * q.1) := by
  rcases le_or_gt 0 (sin (2 * π * q.1)) with h | h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · exact ⟨-1, Or.inr rfl, by linarith⟩

theorem fullSheet_mem {q : ℝ × ℝ} (hq : q ∉ slits) :
    (Circle.exp (2 * π * q.2), hg.fullSheet q) ∈ saddleSurface g := by
  obtain ⟨σ, hσ, h⟩ := exists_sign q
  exact hg.sheet_eq_fullSheet hσ h hq ▸ hg.sheet_mem hσ h

omit hg in
theorem trig_add_half (x : ℝ) (k : ℤ) :
    sin (2 * π * (x + k / 2)) = (-1) ^ k * sin (2 * π * x) ∧
      cos (2 * π * (x + k / 2)) = (-1) ^ k * cos (2 * π * x) := by
  rw [show 2 * π * (x + k / 2) = 2 * π * x + k * π by ring]
  exact ⟨sin_add_int_mul_pi _ _, cos_add_int_mul_pi _ _⟩

theorem sheet_add_half (σ : ℝ) (q : ℝ × ℝ) (k n : ℤ) :
    hg.sheet σ (q.1 + k / 2, q.2 + n) =
      ((-1 : ℝ) ^ k : ℝ) * hg.sheet ((-1) ^ k * σ) q := by
  have hr : hg.radicand (q.1 + k / 2, q.2 + n) = hg.radicand q := by
    rw [radicand, radicand, show 4 * π * (q.1 + k / 2) = 4 * π * q.1 + k * (2 * π) by ring,
      value_add_int, show 2 * π * (q.2 + n) = 2 * π * q.2 + n * (2 * π) by ring,
      Circle.periodic_exp.int_mul n]
  obtain ⟨-, hc⟩ := trig_add_half q.1 k
  have hP : hg.rootRe (q.1 + k / 2, q.2 + n) = hg.rootRe q := by rw [rootRe, rootRe, hr]
  have hQ : hg.rootIm (q.1 + k / 2, q.2 + n) = hg.rootIm q := by rw [rootIm, rootIm, hr]
  have hsg : Real.sign ((-1 : ℝ) ^ k * cos (2 * π * q.1)) =
      (-1) ^ k * Real.sign (cos (2 * π * q.1)) := by
    rcases Int.even_or_odd k with hk | hk
    · simp [hk.neg_one_zpow]
    · simp [hk.neg_one_zpow, Real.sign_neg]
  rw [sheet, sheet, hP, hQ, hc, hsg]
  rcases Int.even_or_odd k with hk | hk <;>
    apply Complex.ext <;> simp [hk.neg_one_zpow]

theorem fullSheet_add_half (q : ℝ × ℝ) (k n : ℤ) :
    hg.fullSheet (q.1 + k / 2, q.2 + n) = ((-1 : ℝ) ^ k : ℝ) * hg.fullSheet q := by
  obtain ⟨hs, -⟩ := trig_add_half q.1 k
  rw [fullSheet, sheet_add_half, hs, fullSheet]
  congr 2
  rcases Int.even_or_odd k with hk | hk <;> simp [hk.neg_one_zpow, Real.sign_neg]

theorem fullSheet_add_int (q : ℝ × ℝ) (m n : ℤ) :
    hg.fullSheet (q.1 + m, q.2 + n) = hg.fullSheet q := by
  have h := hg.fullSheet_add_half q (2 * m) n
  rw [show ((2 * m : ℤ) : ℝ) / 2 = m by push_cast; ring,
    (even_two_mul m).neg_one_zpow] at h
  simpa using h

/-- Every point of the surface lies on a sheet over the fundamental domain. -/
theorem exists_sheet_eq {p : Circle × ℂ} (hp : p ∈ saddleSurface g) :
    ∃ (σ : ℝ) (q : ℝ × ℝ), (σ = 1 ∨ σ = -1) ∧ 0 ≤ σ * sin (2 * π * q.1) ∧
      q.1 ∈ Ico (0 : ℝ) 1 ∧ q.2 ∈ Ico (0 : ℝ) 1 ∧ Circle.exp (2 * π * q.2) = p.1 ∧
      hg.sheet σ q = p.2 := by
  obtain ⟨c, s⟩ := p
  obtain ⟨θ, hv⟩ : ∃ θ : ℝ, 1 - s ^ 2 = hg.value c θ :=
    ⟨_, hg.eq_value hp (Complex.norm_mul_exp_arg_mul_I _).symm⟩
  obtain ⟨ψ, hψ0, hψ⟩ : ∃ ψ : ℝ, ψ ∈ Ico (0 : ℝ) 1 ∧ Circle.exp (2 * π * ψ) = c := by
    refine ⟨Int.fract (Complex.arg (c : ℂ) / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      ?_⟩
    rw [show 2 * π * Int.fract (Complex.arg (c : ℂ) / (2 * π)) = Complex.arg (c : ℂ) +
      (-⌊Complex.arg (c : ℂ) / (2 * π)⌋ : ℤ) * (2 * π) by
        rw [Int.fract]; push_cast; field_simp; ring, Circle.periodic_exp.int_mul, Circle.exp_arg]
  obtain ⟨x, k, hx, hxθ⟩ : ∃ (x : ℝ) (k : ℤ), x ∈ Ico (0 : ℝ) (1 / 2) ∧
      4 * π * x = θ + k * (2 * π) := by
    have h1 := Int.fract_nonneg (θ / (2 * π))
    have h2 := Int.fract_lt_one (θ / (2 * π))
    refine ⟨Int.fract (θ / (2 * π)) / 2, -⌊θ / (2 * π)⌋, ⟨by linarith, by linarith⟩, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring
  have hr : hg.radicand (x, ψ) = s ^ 2 := by
    rw [radicand, hψ, hxθ, value_add_int, ← hv, sub_sub_cancel]
  have h0 : 0 ≤ (1 : ℝ) * sin (2 * π * x) := by
    rw [one_mul]
    exact sin_nonneg_of_nonneg_of_le_pi (mul_nonneg two_pi_pos.le hx.1)
      (by nlinarith [pi_pos, hx.2])
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 ((hg.sheet_sq (q := (x, ψ)) (Or.inl rfl) h0).trans hr) with he | he
  · exact ⟨1, (x, ψ), Or.inl rfl, h0, ⟨hx.1, by linarith [hx.2]⟩, hψ0, hψ, he⟩
  · have h1 := hg.sheet_add_half (-1) (x, ψ) 1 0
    rw [Int.cast_one, Int.cast_zero, add_zero, zpow_one, neg_one_mul, neg_neg, he] at h1
    have h2 : sin (2 * π * (x + 1 / 2)) = -sin (2 * π * x) := by
      rw [mul_add, show 2 * π * (1 / 2) = π by ring, sin_add_pi]
    refine ⟨-1, (x + 1 / 2, ψ), Or.inr rfl, ?_, ⟨by linarith [hx.1], by linarith [hx.2]⟩, hψ0, hψ,
      ?_⟩
    · show 0 ≤ -1 * sin (2 * π * (x + 1 / 2))
      rw [h2]
      linarith
    · rw [h1, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_neg]

/-- The slits lie over the real points of `(-1, 1)`. -/
theorem mem_slits_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {q : ℝ × ℝ}
    (h : 0 ≤ σ * sin (2 * π * q.1)) :
    ((hg.sheet σ q).im = 0 ∧ |(hg.sheet σ q).re| < 1) ↔ q ∈ slits := by
  obtain ⟨l, hre, him, hl0, hl1, hl2⟩ := hg.radicand_re_im q
  obtain ⟨hs, hc, hc'⟩ := four_pi q.1
  have hsq := hg.sheet_sq hσ h
  have hl := exp_pos l
  constructor
  · rintro ⟨hi, hr⟩
    have h2 : hg.radicand q = (((hg.sheet σ q).re ^ 2 : ℝ) : ℂ) := by
      rw [← hsq, sq, sq]
      apply Complex.ext <;> simp [hi]
    rw [h2] at hre him
    have hlt : (hg.sheet σ q).re ^ 2 < 1 := by nlinarith [abs_lt.1 hr]
    simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
    have hsin : sin (2 * π * q.1) = 0 := by
      by_contra hne
      have hC : cos (2 * π * q.1) = 0 := by
        rw [hs] at him
        simpa [hne, hl.ne'] using him.symm
      rw [hc, hC] at hre
      linarith
    refine ⟨hsin, le_of_not_gt fun hpos => ?_⟩
    rw [hc', hsin] at hre
    nlinarith [one_lt_exp_iff.2 (hl2 hpos hsin)]
  · rintro ⟨hsin, hψ⟩
    have hle := exp_le_one_iff.2 (hl1 hψ hsin)
    rw [hs, hsin] at him
    rw [hc', hsin] at hre
    have hn : ‖hg.radicand q‖ = (hg.radicand q).re := by
      rw [← Complex.abs_re_eq_norm.2 (by simpa using him), abs_of_nonneg]
      rw [hre]; linarith
    refine ⟨by simp [sheet, rootIm, hn], ?_⟩
    have hP := hg.rootRe_sq q
    have h1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
    show |-σ * hg.rootRe q| < 1
    rw [abs_mul, abs_neg, h1, one_mul, abs_of_nonneg (show 0 ≤ hg.rootRe q from sqrt_nonneg _)]
    rw [hn, hre] at hP
    nlinarith [sqrt_nonneg ((‖hg.radicand q‖ + (hg.radicand q).re) / 2)]

/-- The lines `x = k/2` are the points of the full sheet with real part zero. -/
theorem re_fullSheet_eq_zero_iff {q : ℝ × ℝ} :
    (hg.fullSheet q).re = 0 ↔ sin (2 * π * q.1) = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [fullSheet, sheet, h]⟩
  by_contra hne
  obtain ⟨l, hre, him, -⟩ := hg.radicand_re_im q
  obtain ⟨hs, hc, -⟩ := four_pi q.1
  simp only [fullSheet, sheet, neg_mul, neg_eq_zero, mul_eq_zero, Real.sign_eq_zero_iff,
    hne, false_or] at h
  have hP := hg.rootRe_sq q
  have hPQ := hg.rootRe_mul_rootIm q
  rw [h] at hP hPQ
  have him0 : (hg.radicand q).im = 0 := by
    rw [zero_mul, eq_comm, div_eq_zero_iff, abs_eq_zero] at hPQ
    exact hPQ.resolve_right two_ne_zero
  have hC : cos (2 * π * q.1) = 0 := by
    rw [him0, hs] at him
    simpa [hne, (exp_pos l).ne'] using him.symm
  rw [← Complex.abs_re_eq_norm.2 him0, hre, hc, hC] at hP
  rw [abs_of_pos (by linarith [exp_pos l])] at hP
  linarith [exp_pos l]

/-- **Off the slits the point determines `(x, ψ)` up to periods.** -/
theorem fullSheet_eq_iff {q r : ℝ × ℝ} (hq : q ∉ slits) :
    (Circle.exp (2 * π * q.2) = Circle.exp (2 * π * r.2) ∧ hg.fullSheet q = hg.fullSheet r ∧
        r ∉ slits) ↔
      ∃ m n : ℤ, r = (q.1 + m, q.2 + n) := by
  constructor
  · rintro ⟨hc, hs, hr⟩
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 hc.symm
    obtain ⟨σ, hσ, h⟩ := exists_sign q
    obtain ⟨τ, hτ, h'⟩ := exists_sign r
    have hu : hg.radicand q = hg.radicand r := by
      rw [← hg.sheet_sq hσ h, ← hg.sheet_sq hτ h', hg.sheet_eq_fullSheet hσ h hq,
        hg.sheet_eq_fullSheet hτ h' hr, hs]
    rw [radicand, radicand, sub_right_inj, value, value,
      Complex.exp_eq_exp_iff_exists_int] at hu
    obtain ⟨k, hk⟩ := hu
    have hk' : 4 * π * q.1 = 4 * π * r.1 + k * (2 * π) := by
      have := congrArg Complex.im hk
      simpa [mul_comm] using this
    have hr1 : r = (q.1 + (-k : ℤ) / 2, q.2 + n) := by
      refine Prod.ext ?_ ?_
      · push_cast
        field_simp
        nlinarith [pi_pos]
      · have : 2 * π * r.2 = 2 * π * (q.2 + n) := by linarith
        exact mul_left_cancel₀ two_pi_pos.ne' this
    rcases Int.even_or_odd (-k) with ⟨m, hm⟩ | hodd
    · exact ⟨m, n, by rw [hr1, hm]; push_cast; congr 1; ring⟩
    · exfalso
      rw [hr1, hg.fullSheet_add_half, hodd.neg_one_zpow] at hs
      have h0 : hg.fullSheet q = 0 := by
        push_cast at hs
        linear_combination hs / 2
      refine hq ((hg.mem_slits_iff hσ h).1 ?_)
      rw [hg.sheet_eq_fullSheet hσ h hq, h0]
      simp
  · rintro ⟨m, n, rfl⟩
    refine ⟨?_, (hg.fullSheet_add_int q m n).symm, fun hr => hq ?_⟩
    · rw [show 2 * π * (q.2 + n) = 2 * π * q.2 + n * (2 * π) by ring,
        Circle.periodic_exp.int_mul]
    · obtain ⟨h1, h2⟩ := hr
      rw [show (m : ℝ) = ((2 * m : ℤ) : ℝ) / 2 by push_cast; ring,
        (trig_add_half q.1 (2 * m)).1, (even_two_mul m).neg_one_zpow, one_mul] at h1
      rw [show 2 * π * (q.2 + n) = 2 * π * q.2 + n * (2 * π) by ring,
        cos_add_int_mul_two_pi] at h2
      exact ⟨h1, h2⟩

end IsSaddleProfile

end Manifold3.SeifertIsotopy

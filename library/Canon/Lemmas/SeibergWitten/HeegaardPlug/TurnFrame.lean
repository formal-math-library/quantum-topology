/-
Frames in which a quarter turn of the plane is the multiplication by `I`.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineTurn
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Frames for quarter turns

For a quarter turn of the plane we take a frame of area one in which it is the multiplication by
`I`, and find the derivatives of this frame and of the quarter turn.

## Main definitions

* `SeibergWitten.HeegaardPlug.turnFrame`: the frame.
* `SeibergWitten.HeegaardPlug.turnCoord`: the coordinates in the frame.
* `SeibergWitten.HeegaardPlug.turnRate`: the rate at which a quarter turn changes.
-/

open Complex
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A frame in which the quarter turn that takes `1` to `ν` is the multiplication by `I`. -/
def turnFrame (ν : ℂ) : ℂ →L[ℝ] ℂ :=
  (√ν.im)⁻¹ • (reCLM.smulRight (1 : ℂ) + imCLM.smulRight ν)

/-- The coordinates of a vector in the frame `turnFrame ν`. -/
def turnCoord (ν : ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (√ν.im : ℂ) + imCLM.smulRight ((√ν.im)⁻¹ * (I - ν.re))

/-- The rate at which the quarter turn changes in its frame, if `ν` changes by `ν'`. -/
def turnRate (ν ν' : ℂ) : ℂ := ν'.re - ν'.im / ν.im * ν.re + ν'.im / ν.im * I

/-- The derivative of the frame in the frame itself, if the quarter turn changes at the rate `g`. -/
def frameRate (g b : ℂ) : ℂ := g.re * b.im - g.im / 2 * conj b

theorem map_ofReal_mul (L : ℂ →L[ℝ] ℂ) (r : ℝ) (b : ℂ) : L (r * b) = r * L b := by
  rw [← real_smul, map_smul, real_smul]

theorem map_eq_re_im (L : ℂ →L[ℝ] ℂ) (b : ℂ) : L b = b.re * L 1 + b.im * L I := by
  conv_lhs => rw [← re_add_im b, ← mul_one (b.re : ℂ)]
  rw [map_add, map_ofReal_mul, map_ofReal_mul]

theorem norm_frameRate_le (g b : ℂ) : ‖frameRate g b‖ ≤ 2 * ‖g‖ * ‖b‖ := by
  have h1 := norm_mul_le_of_le ((norm_real _).trans_le (abs_re_le_norm g)) ((norm_real _).trans_le
    (abs_im_le_norm b))
  have h2 : ‖(g.im / 2 * conj b : ℂ)‖ ≤ ‖g‖ * ‖b‖ := by
    rw [norm_mul, norm_conj, norm_div, norm_real, Complex.norm_two]
    have := abs_im_le_norm g
    gcongr
    rw [Real.norm_eq_abs]
    linarith [norm_nonneg g]
  refine (norm_sub_le_of_le h1 h2).trans_eq (by ring)

variable {ν : ℂ}

theorem turnFrame_apply (ν b : ℂ) : turnFrame ν b = (√ν.im)⁻¹ * (b.re + b.im * ν) := by
  simp [turnFrame, mul_add]

theorem turnCoord_apply (ν a : ℂ) :
    turnCoord ν a = a.re * √ν.im + a.im * ((√ν.im)⁻¹ * (I - ν.re)) := by
  simp [turnCoord]

theorem turnCoord_turnFrame (hν : 0 < ν.im) (b : ℂ) : turnCoord ν (turnFrame ν b) = b := by
  have h' := Real.sq_sqrt hν.le
  apply Complex.ext <;> simp [turnFrame_apply, turnCoord_apply] <;> field_simp
  · linear_combination b.im * ν.re * h'
  · linear_combination -b.im * h'

theorem turnFrame_turnCoord (hν : 0 < ν.im) (a : ℂ) : turnFrame ν (turnCoord ν a) = a := by
  have h' := Real.sq_sqrt hν.le
  apply Complex.ext <;> simp [turnFrame_apply, turnCoord_apply] <;> field_simp
  · ring
  · linear_combination -a.im * h'

theorem quarterTurn_turnFrame (hν : 0 < ν.im) (b : ℂ) :
    quarterTurn ν (turnFrame ν b) = turnFrame ν (I * b) := by
  apply Complex.ext <;> simp [turnFrame_apply, quarterTurn] <;> field_simp
  · ring
  · ring

theorem im_conj_turnFrame_mul (hν : 0 < ν.im) (a b : ℂ) :
    (conj (turnFrame ν a) * turnFrame ν b).im = (conj a * b).im := by
  have h' := Real.sq_sqrt hν.le
  simp [turnFrame_apply]
  field_simp
  linear_combination (a.im * b.re - a.re * b.im) * h'

theorem turnSq_turnFrame (hν : 0 < ν.im) (b : ℂ) (u : ℝ) :
    turnSq ν (turnFrame ν b, u) = ‖b‖ ^ 2 + u ^ 2 := by
  rw [turnSq, quarterTurn_turnFrame hν, im_conj_turnFrame_mul hν, Complex.sq_norm, normSq_apply]
  simp

/-- The left multiplication in the frame. -/
theorem lineTurn_turnFrame (hν : 0 < ν.im) (σ u : ℝ) (v a b : ℂ) :
    lineTurn σ ν (turnFrame ν v, u) (a, turnFrame ν b) =
      (σ * (conj v * b).re * I - (conj v * b).im - σ * u * I * a,
        turnFrame ν (u * (I * b) + a.re * (I * v) - σ * a.im * v)) := by
  have h1 : (conj v * (I * b)).im = (conj v * b).re := by simp
  simp only [lineTurn, quarterTurn_turnFrame hν, im_conj_turnFrame_mul hν, h1, map_sub, map_add,
    mul_assoc, map_ofReal_mul]

theorem turnRate_eq (hν : 0 < ν.im) (ν' : ℂ) :
    turnRate ν ν' = (√ν.im)⁻¹ * turnCoord ν ν' := by
  have h' := Real.sq_sqrt hν.le
  apply Complex.ext <;> simp [turnRate, turnCoord_apply] <;> field_simp <;> rw [h']
  ring

theorem contDiffOn_inv_sqrt : ContDiffOn ℝ ∞ (fun ν : ℂ => (((√ν.im)⁻¹ : ℝ) : ℂ)) {ν | 0 < ν.im} :=
  ofRealCLM.contDiff.comp_contDiffOn fun _ hν =>
    ((imCLM.contDiff.contDiffAt.sqrt (ne_of_gt hν)).inv (Real.sqrt_pos.2 hν).ne').contDiffWithinAt

theorem contDiffOn_turnFrame : ContDiffOn ℝ ∞ turnFrame {ν | 0 < ν.im} := by
  refine contDiffOn_clm_apply.2 fun b => ?_
  simp only [turnFrame_apply]
  exact contDiffOn_inv_sqrt.mul (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn

theorem contDiffOn_turnCoord : ContDiffOn ℝ ∞ turnCoord {ν | 0 < ν.im} := by
  refine contDiffOn_clm_apply.2 fun a => ?_
  simp only [turnCoord_apply]
  have h : ContDiffOn ℝ ∞ (fun ν : ℂ => (√ν.im : ℂ)) {ν | 0 < ν.im} := fun ν hν =>
    (ofRealCLM.contDiff.contDiffAt.comp ν (imCLM.contDiff.contDiffAt.sqrt
      (ne_of_gt hν))).contDiffWithinAt
  have h1 : ContDiff ℝ ∞ (fun ν : ℂ => (ν.re : ℂ)) := ofRealCLM.contDiff.comp reCLM.contDiff
  exact (contDiffOn_const.mul h).add (contDiffOn_const.mul (contDiffOn_inv_sqrt.mul
    (contDiffOn_const.sub h1.contDiffOn)))

variable {n a : ℝ → ℂ} {n' a' : ℂ} {t : ℝ}

theorem hasDerivAt_turnFrame (hn : HasDerivAt n n' t) (ha : HasDerivAt a a' t)
    (h : 0 < (n t).im) : HasDerivAt (fun s => turnFrame (n s) (a s))
      (turnFrame (n t) (frameRate (turnRate (n t) n') (a t) + a')) t := by
  have hq : √(n t).im ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h' := Real.sq_sqrt h.le
  have h1 : HasDerivAt (fun s => (n s).im) n'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hn
  have h2 : HasDerivAt (fun s => (a s).re) a'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t ha
  have h3 : HasDerivAt (fun s => (a s).im) a'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t ha
  obtain ⟨q, h4, h5⟩ : ∃ q, HasDerivAt (fun s => (√(n s).im)⁻¹) q t ∧
      q * √(n t).im * (n t).im = -n'.im / 2 :=
    ⟨_, (h1.sqrt h.ne').inv hq, by field_simp; linear_combination n'.im * h'⟩
  refine (h4.ofReal_comp.mul (h2.ofReal_comp.add (h3.ofReal_comp.mul hn))).congr_deriv
    ?_ |>.congr_of_eventuallyEq (.of_forall fun s => by simp [turnFrame_apply])
  apply Complex.ext <;> simp [turnFrame_apply, frameRate, turnRate] <;> field_simp
  · linear_combination 2 * ((a t).re + (a t).im * (n t).re) * h5
  · linear_combination 2 * (a t).im * h5

theorem hasDerivAt_turnCoord (hn : HasDerivAt n n' t) (ha : HasDerivAt a a' t)
    (h : 0 < (n t).im) : HasDerivAt (fun s => turnCoord (n s) (a s))
      (turnCoord (n t) a' - frameRate (turnRate (n t) n') (turnCoord (n t) (a t))) t := by
  have hq : √(n t).im ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have h1 : HasDerivAt (fun s => (n s).im) n'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hn
  have h2 : HasDerivAt (fun s => (n s).re) n'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t hn
  have h3 : HasDerivAt (fun s => (a s).re) a'.re t := reCLM.hasFDerivAt.comp_hasDerivAt t ha
  have h4 : HasDerivAt (fun s => (a s).im) a'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t ha
  have h5 := h1.sqrt h.ne'
  obtain ⟨c, hc⟩ : ∃ c, HasDerivAt (fun s => turnCoord (n s) (a s)) c t :=
    ⟨_, ((h3.ofReal_comp.mul h5.ofReal_comp).add (h4.ofReal_comp.mul
      ((h5.inv hq).ofReal_comp.mul (h2.ofReal_comp.const_sub I)))).congr_of_eventuallyEq
        (.of_forall fun s => by simp [turnCoord_apply])⟩
  have h6 := (hasDerivAt_turnFrame hn hc h).unique (ha.congr_of_eventuallyEq (by
    filter_upwards [h1.continuousAt.eventually_const_lt h] with s hs
      using turnFrame_turnCoord hs _))
  rwa [← h6, turnCoord_turnFrame h, add_sub_cancel_left]

theorem quarterTurn_eq_turnFrame (hν : 0 < ν.im) (a : ℂ) :
    quarterTurn ν a = turnFrame ν (I * turnCoord ν a) := by
  rw [← quarterTurn_turnFrame hν, turnFrame_turnCoord hν]

theorem hasDerivAt_quarterTurn (hn : HasDerivAt n n' t) (ha : HasDerivAt a a' t)
    (h : 0 < (n t).im) : HasDerivAt (fun s => quarterTurn (n s) (a s)) (turnFrame (n t)
      (turnRate (n t) n' * conj (turnCoord (n t) (a t)) + I * turnCoord (n t) a')) t := by
  have h1 : HasDerivAt (fun s => (n s).im) n'.im t := imCLM.hasFDerivAt.comp_hasDerivAt t hn
  refine (hasDerivAt_turnFrame hn ((hasDerivAt_turnCoord hn ha h).const_mul I) h).congr_deriv ?_
    |>.congr_of_eventuallyEq (by
      filter_upwards [h1.continuousAt.eventually_const_lt h] with s hs
        using quarterTurn_eq_turnFrame hs _)
  congr 1
  apply Complex.ext <;> simp [frameRate] <;> ring

/-- The derivative of the left multiplication, if the field and the quarter turn change. -/
theorem hasDerivAt_lineTurn {V : ℝ → ℂ × ℝ} {v v' : ℂ} {u' : ℝ} (hn : HasDerivAt n n' t)
    (hV : HasDerivAt V (turnFrame (n t) v', u') t) (h : 0 < (n t).im)
    (hv : (V t).1 = turnFrame (n t) v) (σ : ℝ) (a b : ℂ) :
    let g := turnRate (n t) n'
    HasDerivAt (fun s => lineTurn σ (n s) (V s) (a, turnFrame (n t) b))
      (σ * ((conj v' * b).re + (conj v * (g * conj b)).im) * I - (conj v' * b).im - σ * u' * I * a,
        turnFrame (n t) (u' * (I * b) + (V t).2 * (g * conj b) + a.re * (g * conj v + I * v') -
          σ * a.im * v')) t := by
  have h1 : HasDerivAt (fun s => (V s).1) (turnFrame (n t) v') t := hV.fst
  have h2 : HasDerivAt (fun s => (V s).2) u' t := hV.snd
  have h3 := hasDerivAt_quarterTurn hn (hasDerivAt_const t (turnFrame (n t) b)) h
  have h4 := hasDerivAt_quarterTurn hn h1 h
  have h5 : HasDerivAt (fun s => conj (V s).1) (conj (turnFrame (n t) v')) t := h1.star
  have h6 : HasDerivAt (fun s => (conj (V s).1 * quarterTurn (n s) (turnFrame (n t) b)).im) _ t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (h5.mul h3)
  have h7 : HasDerivAt (fun s => (conj (V s).1 * turnFrame (n t) b).im) _ t :=
    imCLM.hasFDerivAt.comp_hasDerivAt t (h5.mul_const _)
  refine (HasDerivAt.prodMk ((((h6.ofReal_comp.const_mul (σ : ℂ)).mul_const I).sub
    h7.ofReal_comp).sub (((h2.ofReal_comp.const_mul (σ : ℂ)).mul_const I).mul_const a))
    (((h2.ofReal_comp.mul h3).add (h4.const_mul (a.re : ℂ))).sub
      (h1.const_mul (σ * a.im : ℂ)))).congr_deriv ?_
  have h8 (a b : ℂ) : (conj a * (I * b)).im = (conj a * b).re := by simp
  simp only [hv, imCLM_apply, map_zero, mul_zero, add_zero, turnCoord_turnFrame h,
    quarterTurn_turnFrame h, im_conj_turnFrame_mul h, h8, map_add, map_sub, mul_assoc,
    map_ofReal_mul, ofReal_add]

end SeibergWitten.HeegaardPlug

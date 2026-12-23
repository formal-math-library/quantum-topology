/-
One-forms that turn parallel lines in a given way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideForm

/-!
# Forms that turn lines

The one-forms of the guides behind the front are given by four functions of two variables, which are
smooth there. We compute the fields of such one-forms.

## Main definition

* `SeibergWitten.HeegaardPlug.shearForm`: these one-forms.

## Main result

* `SeibergWitten.HeegaardPlug.curlField_shearForm`: their fields.
-/

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w : ℝ} {a q ρ X : ℝ × ℝ → ℝ} {x : ℝ × ℂ × ℝ}

/-- A one-form that turns the lines by the numbers `a`, `q` and `ρ`. -/
def shearForm (w : ℝ) (a q ρ X : ℝ × ℝ → ℝ) (x : ℝ × ℂ × ℝ) : ℝ × ℝ :=
  let y : ℝ × ℝ := (x.1, x.2.2)
  (a y * x.2.1.im,
    q y * x.2.1.im - ρ y * (w / (2 * π) * Real.sin (2 * π * (x.2.1.re - X y) / w)))

/-- These one-forms are smooth. -/
theorem contDiffAt_shearForm {n : ℕ∞ω} (ha : ContDiffAt ℝ n a (x.1, x.2.2))
    (hq : ContDiffAt ℝ n q (x.1, x.2.2)) (hρ : ContDiffAt ℝ n ρ (x.1, x.2.2))
    (hX : ContDiffAt ℝ n X (x.1, x.2.2)) : ContDiffAt ℝ n (shearForm w a q ρ X) x := by
  have hy : ContDiffAt ℝ n (fun x : ℝ × ℂ × ℝ => (x.1, x.2.2)) x := by fun_prop
  have hi : ContDiffAt ℝ n (fun x : ℝ × ℂ × ℝ => x.2.1.im) x :=
    imCLM.contDiff.contDiffAt.comp x (by fun_prop)
  have hr : ContDiffAt ℝ n (fun x : ℝ × ℂ × ℝ => x.2.1.re) x :=
    reCLM.contDiff.contDiffAt.comp x (by fun_prop)
  refine ContDiffAt.prodMk ((ha.comp x hy).mul hi) (((hq.comp x hy).mul hi).sub ?_)
  refine (hρ.comp x hy).mul (contDiffAt_const.mul ?_)
  exact Real.contDiff_sin.contDiffAt.comp x
    ((contDiffAt_const.mul (hr.sub (hX.comp x hy))).div_const _)

/-- The field of the one-form. -/
theorem curlField_shearForm (hw : w ≠ 0) (ha : DifferentiableAt ℝ a (x.1, x.2.2))
    (h : DifferentiableAt ℝ (shearForm w a q ρ X) x) :
    let y : ℝ × ℝ := (x.1, x.2.2)
    curlField (shearForm w a q ρ X) x = (⟨q y, fderiv ℝ a y (0, 1) * x.2.1.im +
      ρ y * Real.cos (2 * π * (x.2.1.re - X y) / w)⟩, 1 - a y) := by
  obtain ⟨s, z, t⟩ := x
  have h1 (v : ℝ × ℂ × ℝ) : HasDerivAt (fun ε : ℝ => shearForm w a q ρ X ((s, z, t) + ε • v))
      (fderiv ℝ (shearForm w a q ρ X) (s, z, t) v) 0 := by
    have h2 : HasDerivAt (fun ε : ℝ => (s, z, t) + ε • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (s, z, t)
    have h3 : HasFDerivAt (shearForm w a q ρ X) (fderiv ℝ (shearForm w a q ρ X) (s, z, t))
        ((s, z, t) + (0 : ℝ) • v) := by simpa using h.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  have hf {g : ℝ → ℝ × ℝ} {g' : ℝ × ℝ} (hg : HasDerivAt g g' 0) :
      HasDerivAt (fun ε => (g ε).1) g'.1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
  have hs {g : ℝ → ℝ × ℝ} {g' : ℝ × ℝ} (hg : HasDerivAt g g' 0) :
      HasDerivAt (fun ε => (g ε).2) g'.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hg
  have h2 (c b : ℝ) : HasDerivAt (fun ε : ℝ => c * (b + ε)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add b).const_mul c
  have h3 := h1 (0, I, 0)
  have h4 := h1 (0, 0, 1)
  have h5 := h1 (0, 1, 0)
  simp only [shearForm, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, real_smul, add_im,
    add_re, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, sub_self,
    smul_eq_mul] at h3 h4 h5
  have h6 := (hf h3).unique (h2 (a (s, t)) z.im)
  have h7 := (hs h3).unique ((h2 (q (s, t)) z.im).sub_const _)
  have h8 : HasDerivAt (fun ε : ℝ => a (s, t + ε)) (fderiv ℝ a (s, t) (0, 1)) 0 := by
    have h9 : HasDerivAt (fun ε : ℝ => (s, t + ε)) ((0 : ℝ), (1 : ℝ)) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add t)
    have h10 : HasFDerivAt a (fderiv ℝ a (s, t)) (s, t + (0 : ℝ)) := by simpa using ha.hasFDerivAt
    exact h10.comp_hasDerivAt 0 h9
  have h10 := (hf h4).unique (h8.mul_const z.im)
  have h11 : HasDerivAt (fun ε : ℝ => q (s, t) * z.im - ρ (s, t) * (w / (2 * π) *
      Real.sin (2 * π * (z.re + ε - X (s, t)) / w)))
      (-(ρ (s, t) * Real.cos (2 * π * (z.re - X (s, t)) / w))) 0 := by
    have h12 : HasDerivAt (fun ε : ℝ => 2 * π * (z.re + ε - X (s, t)) / w) (2 * π / w) 0 := by
      simpa using ((((hasDerivAt_id (0 : ℝ)).const_add z.re).sub_const (X (s, t))).const_mul
        (2 * π)).div_const w
    refine (((h12.sin.const_mul (w / (2 * π))).const_mul (ρ (s, t))).const_sub
      (q (s, t) * z.im)).congr_deriv ?_
    rw [add_zero]
    field_simp
  have h12 := (hs h5).unique h11
  simp only [curlField]
  rw [h7, h6, h10, h12, sub_neg_eq_add]

end SeibergWitten.HeegaardPlug

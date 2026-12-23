/-
The one-forms of guides in the neck, and their fields.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckCurve
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShearForm

/-!
# The field of a guide in the neck

Behind the front the one-form of a guide is given by the angle by which the lines turn, and by the
curve that they follow. We compute its field.

## Main definitions

* `SeibergWitten.HeegaardPlug.neckForm`: the one-form.
* `SeibergWitten.HeegaardPlug.neckField`: the field.

## Main results

* `SeibergWitten.HeegaardPlug.form_edgeGuide`: the one-form belongs to the guide.
* `SeibergWitten.HeegaardPlug.curlField_neckForm`: the field belongs to the one-form.
-/

open Complex Filter Set Topology
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The one-form of a guide in the neck, if the lines turn by the angle `β` and have to follow the
curve `X + i Y`. The second coordinate of these functions is the distance from the handle. -/
def neckForm (w μ D : ℝ) (S : ℝ → ℝ) (β X Y : ℝ × ℝ → ℝ) : ℝ × ℂ × ℝ → ℝ × ℝ :=
  let τ (y : ℝ × ℝ) : ℝ × ℝ := (y.1, (D - y.2) / μ)
  shearForm w (fun y => 1 - Real.cos (β (τ y))) (fun y => -Real.sin (β (τ y)) / (μ * S (τ y).2))
    (fun y => Real.sin (β (τ y)) * fderiv ℝ β (τ y) (0, 1) / μ * Y (τ y)) fun y => X (τ y)

/-- The field of a guide in the neck. -/
def neckField (w μ D : ℝ) (S : ℝ → ℝ) (β X Y : ℝ × ℝ → ℝ) (x : ℝ × ℂ × ℝ) : ℂ × ℝ :=
  let y : ℝ × ℝ := (x.1, (D - x.2.2) / μ)
  (⟨-Real.sin (β y) / (μ * S y.2), Real.sin (β y) * fderiv ℝ β y (0, 1) / μ *
    (Y y * Real.cos (2 * π * (x.2.1.re - X y) / w) - x.2.1.im)⟩, Real.cos (β y))

variable {w σ κ ℓ μ d D s t : ℝ} {C : ℕ → ℝ} {S h θ : ℝ → ℝ} {ν : ℂ × ℝ → ℂ} {f : ℝ × ℝ → ℂ}
  {β X Y : ℝ × ℝ → ℝ} {x : ℝ × ℂ × ℝ} {y : ℝ × ℝ}

/-- The one-form is smooth. -/
theorem contDiffAt_neckForm (hμ : μ ≠ 0) (hS : ContDiff ℝ ∞ S) (hS0 : S ((D - x.2.2) / μ) ≠ 0)
    (hβ : ContDiffAt ℝ ∞ β (x.1, (D - x.2.2) / μ)) (hX : ContDiffAt ℝ ∞ X (x.1, (D - x.2.2) / μ))
    (hY : ContDiffAt ℝ ∞ Y (x.1, (D - x.2.2) / μ)) :
    ContDiffAt ℝ ∞ (neckForm w μ D S β X Y) x := by
  have hτ : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ => (y.1, (D - y.2) / μ)) (x.1, x.2.2) := by fun_prop
  have h1 := hβ.comp (x.1, x.2.2) hτ
  have h2 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ β y (0, 1)) (x.1, (D - x.2.2) / μ) :=
    (hβ.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiffAt_const
  rw [neckForm]
  refine contDiffAt_shearForm (contDiffAt_const.sub (Real.contDiff_cos.contDiffAt.comp _ h1))
    ?_ ?_ (hX.comp (x.1, x.2.2) hτ)
  · refine (Real.contDiff_sin.contDiffAt.comp _ h1).neg.div (contDiffAt_const.mul ?_)
      (mul_ne_zero hμ hS0)
    exact hS.contDiffAt.comp (x.1, x.2.2) hτ.snd
  · exact (((Real.contDiff_sin.contDiffAt.comp _ h1).mul (h2.comp (x.1, x.2.2) hτ)).div_const
      μ).mul (hY.comp (x.1, x.2.2) hτ)

/-- The change of the cosine along the lines. -/
theorem fderiv_cos_comp (hβ : DifferentiableAt ℝ β (s, (D - t) / μ)) :
    DifferentiableAt ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) (s, t) ∧
      fderiv ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) (s, t) (0, 1) =
        Real.sin (β (s, (D - t) / μ)) * fderiv ℝ β (s, (D - t) / μ) (0, 1) / μ := by
  have h1 : DifferentiableAt ℝ (fun y : ℝ × ℝ => (y.1, (D - y.2) / μ)) (s, t) := by fun_prop
  have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ))) (s, t) :=
    (hβ.comp (s, t) h1).cos
  have h3 : HasLineDerivAt ℝ (fun y : ℝ × ℝ => Real.cos (β (y.1, (D - y.2) / μ)))
      (Real.sin (β (s, (D - t) / μ)) * fderiv ℝ β (s, (D - t) / μ) (0, 1) / μ) (s, t) (0, 1) := by
    have h4 : HasDerivAt (fun ε : ℝ => (s + ε * 0, (D - (t + ε * 1)) / μ)) (0, -μ⁻¹) 0 := by
      simpa [div_eq_mul_inv] using (hasDerivAt_const (0 : ℝ) s).prodMk
        ((((hasDerivAt_id (0 : ℝ)).const_add t).const_sub D).div_const μ)
    have h5 : ((0 : ℝ), -μ⁻¹) = (-μ⁻¹) • ((0 : ℝ), (1 : ℝ)) := by simp
    refine ((hβ.hasFDerivAt.comp_hasDerivAt_of_eq 0 h4 (by simp)).cos).congr_deriv ?_
    rw [h5, map_smul, Function.comp_apply, smul_eq_mul]
    simp only [zero_mul, add_zero, mul_zero]
    ring
  exact ⟨h2, by rw [← h2.lineDeriv_eq_fderiv, h3.lineDeriv]⟩

/-- **The field of a guide** in the neck. -/
theorem curlField_neckForm (hw : w ≠ 0) (hμ : μ ≠ 0) (hS : ContDiff ℝ ∞ S)
    (hS0 : S ((D - x.2.2) / μ) ≠ 0)
    (hβ : ContDiffAt ℝ ∞ β (x.1, (D - x.2.2) / μ)) (hX : ContDiffAt ℝ ∞ X (x.1, (D - x.2.2) / μ))
    (hY : ContDiffAt ℝ ∞ Y (x.1, (D - x.2.2) / μ)) :
    curlField (neckForm w μ D S β X Y) x = neckField w μ D S β X Y x := by
  have h1 := fderiv_cos_comp (hβ.differentiableAt (by simp))
  have h2 := contDiffAt_neckForm (w := w) hμ hS hS0 hβ hX hY
  rw [neckForm] at h2 ⊢
  refine (curlField_shearForm hw (h1.1.const_sub 1) (h2.differentiableAt (by simp))).trans ?_
  simp only
  rw [fderiv_const_sub, neg_apply, h1.2, neckField]
  refine Prod.ext (Complex.ext rfl ?_) (by simp)
  simp only
  ring

/-- The angle is smooth. -/
theorem contDiffAt_neckAngle (hS : ContDiff ℝ ∞ S) (hS0 : S y.2 ≠ 0) (hθ : ContDiff ℝ ∞ θ)
    (hN : neckRun S μ d θ y ≠ 0) : ContDiffAt ℝ ∞ (neckAngle S μ d θ) y := by
  have h1 : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.1 hθ).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv θ)) := (contDiff_infty_iff_deriv.1 h1).2
  have h3 := contDiff_neckFade d
  have h4 : ContDiff ℝ ∞ (deriv (neckFade d)) := (contDiff_infty_iff_deriv.1 h3).2
  have h5 := contDiff_neckArea hS d
  have h6 : ContDiff ℝ ∞ (neckRun S μ d θ) := by
    unfold neckRun
    fun_prop
  have h7 : ContDiffAt ℝ ∞ (neckTangent S μ d θ) y := by
    unfold neckTangent
    refine ContDiffAt.mul (ContDiffAt.add (by fun_prop) (ContDiffAt.mul (by fun_prop) ?_))
      (h6.contDiffAt.inv hN)
    exact (hS.contDiffAt.comp y contDiffAt_snd).inv hS0
  exact h7.arctan

/-- Behind the front the lines need not turn in the direction of the circles. -/
theorem tilt_edgeGuide (ht : μ ≤ t) (hh : 0 < h t)
    (hv : ((edgeGuide w σ μ d D ν h f).vector (s, t)).1.im = 0) :
    (edgeGuide w σ μ d D ν h f).tilt (s, t) = 0 := by
  have h1 (z : ℂ) : (edgeGuide w σ μ d D ν h f).turn (z, t) = h t * I := if_neg ht.not_gt
  have h2 (a : ℂ) : (edgeGuide w σ μ d D ν h f).slope (s, t) a = 0 := by
    simp only [Guide.slope, h1]
    simp
  have h3 : (edgeGuide w σ μ d D ν h f).pairing (s, t) (I, 0) = 0 := by
    have h4 := Guide.pairing_eq (x := (s, t)) hh (h1 _) hv
    have h5 : (I, (0 : ℝ)) = (((1 : ℝ) : ℂ) * I, (1 : ℝ)) - (((0 : ℝ) : ℂ) * I, 1) := by simp
    rw [Guide.pairing, h5, map_sub, sub_div]
    exact sub_eq_zero.2 ((h4 1).trans (h4 0).symm)
  rw [Guide.tilt, h2, h2, h3]
  simp
  rfl

/-- **The one-form of a guide** behind the front. -/
theorem form_edgeGuide (hf : IsEdge σ κ ℓ C ν f) (hℓ : 0 < ℓ) (hσ : σ ^ 2 = 1) (hμ : 0 < μ)
    (hS : ContDiff ℝ ∞ S) (hS0 : ∀ r, 0 < S r)
    (hN : ∀ s, ∀ t ∈ Ioo μ D, 0 < neckRun S μ d (fun s => (f (s, 0)).re) (s, (D - t) / μ))
    (hx : x.2.2 ∈ Ioo μ D) :
    let θ (s : ℝ) : ℝ := (f (s, 0)).re
    (edgeGuide w σ μ d D ν (neckHeight S μ D) f).form x =
      neckForm w μ D S (neckAngle S μ d θ) (fun y => neckFade d y.2 * θ y.1)
        (fun y => σ * deriv θ y.1 * (μ ^ 3 * neckArea S d y.2)) x := by
  intro θ
  obtain ⟨s, z, t⟩ := x
  have h1 (s t : ℝ) (ht : t ∈ Ioo μ D) := vector_edgeGuide w hf hℓ hσ hμ ht hS (hS0 _) (hN s t ht)
  have h2 : (edgeGuide w σ μ d D ν (neckHeight S μ D) f).tilt (s, t) = 0 :=
    tilt_edgeGuide hx.1.le (neckHeight_pos hS0 hμ.ne' t) (by rw [h1 s t hx, ofReal_im])
  have h3 : (edgeGuide w σ μ d D ν (neckHeight S μ D) f).change (s, t) =
      Real.sin (neckAngle S μ d θ (s, (D - t) / μ)) *
        fderiv ℝ (neckAngle S μ d θ) (s, (D - t) / μ) (0, 1) / μ := by
    have h4 := contDiffAt_neckAngle (y := (s, (D - t) / μ)) hS (hS0 _).ne' (hf.contDiff_re hℓ)
      (hN s t hx).ne'
    rw [← (fderiv_cos_comp (h4.differentiableAt (by simp))).2, Guide.change]
    refine congrFun (congrArg DFunLike.coe (EventuallyEq.fderiv_eq ?_)) _
    filter_upwards [continuous_snd.continuousAt.eventually (Ioo_mem_nhds hx.1 hx.2)] with y hy
    rw [show y = (y.1, y.2) from rfl, h1 y.1 y.2 hy]
  have h4 : (edgeGuide w σ μ d D ν (neckHeight S μ D) f).curve (s, t) =
      ⟨neckFade d ((D - t) / μ) * θ s,
        σ * deriv θ s * (μ ^ 3 * neckArea S d ((D - t) / μ))⟩ :=
    edgeCurve_eq hμ hx.1.le hx.2.le
  have h5 : (edgeGuide w σ μ d D ν (neckHeight S μ D) f).period = w := rfl
  simp only [Guide.form, Guide.wave]
  rw [h2, h3, h4, h1 s t hx, h5]
  simp only [neckForm, shearForm, ofReal_re, ofReal_im, sub_re, zero_add, zero_re, zero_im,
    zero_mul, zero_div, sub_zero]
  rfl

end SeibergWitten.HeegaardPlug

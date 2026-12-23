/-
The derivative of a one-form relative to a moving curve.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckCutForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RelativeForm

/-!
# The derivative of a relative one-form

A one-form that vanishes on the surface of a moving curve is cut off far from the curve. We compute
its derivative also where it is cut off.

## Main result

* `SeibergWitten.HeegaardPlug.Guide.fderiv_relativeForm`: the derivative.
-/

open Complex
open scoped Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The derivative** of a relative one-form. -/
theorem Guide.fderiv_relativeForm (E : Guide) {η : ℝ} {h p q : ℝ → ℝ} {x : ℝ × ℂ × ℝ}
    (hξ : ContDiffAt ℝ 2 E.curve (x.1, x.2.2)) (hv : DifferentiableAt ℝ E.vector (x.1, x.2.2))
    (hp : DifferentiableAt ℝ p x.2.2) (hq : DifferentiableAt ℝ q x.2.2)
    (hχ : DifferentiableAt ℝ (neckFactor η h) x) (v : ℝ × ℂ × ℝ) :
    let y : ℝ × ℝ := (x.1, x.2.2)
    let l := (E.vector y).2
    let u := x.2.1 - E.curve y
    let χ := neckFactor η h x
    let χ' := fderiv ℝ (neckFactor η h) x v
    let a := χ * (x.2.1.im - l * u.im)
    let ξ' := fderiv ℝ E.curve y
    let ξ'' := fderiv ℝ (fderiv ℝ E.curve) y (v.1, v.2.2)
    let m := χ' * (l * u.im) + χ * ((fderiv ℝ E.vector y (v.1, v.2.2)).2 * u.im +
      l * (v.2.1.im - (ξ' (v.1, v.2.2)).im))
    let b := χ' * x.2.1.im + χ * v.2.1.im - m
    fderiv ℝ (E.relativeForm (fun t => η * h t / 2) p q) x v =
      ((b, m * (ξ' (0, 1)).re + χ * (l * u.im) * (ξ'' (0, 1)).re),
        m * (ξ' (1, 0)).re + χ * (l * u.im) * (ξ'' (1, 0)).re + E.sign *
          (deriv p x.2.2 * v.2.2 * (x.2.1.im - a) ^ 2 +
            2 * p x.2.2 * (x.2.1.im - a) * (v.2.1.im - b) -
            (deriv q x.2.2 * v.2.2 * χ + q x.2.2 * χ') *
              (1 - Real.cos (2 * π * u.re / E.period)) -
            q x.2.2 * χ * (2 * π / E.period * Real.sin (2 * π * u.re / E.period) *
              (v.2.1.re - (ξ' (v.1, v.2.2)).re)))) := by
  intro y l u χ χ' a ξ' ξ'' m b
  let P : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)))
  have hP : HasFDerivAt (fun x : ℝ × ℂ × ℝ => (x.1, x.2.2)) P x := P.hasFDerivAt
  have h0 : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ)) x := hasFDerivAt_snd
  have hz := (hasFDerivAt_fst (𝕜 := ℝ)).comp x h0
  have ht := (hasFDerivAt_snd (𝕜 := ℝ)).comp x h0
  have hu := hz.sub ((hξ.differentiableAt (by norm_num)).hasFDerivAt.comp x hP)
  have hl := (hasFDerivAt_snd (𝕜 := ℝ)).comp x (hv.hasFDerivAt.comp x hP)
  have hi := imCLM.hasFDerivAt.comp x hz
  have hΨ := (hχ.hasFDerivAt.mul hl).mul (imCLM.hasFDerivAt.comp x hu)
  have ha := (hχ.hasFDerivAt.mul hi).sub hΨ
  have hξ' := (hξ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD (a : ℝ × ℝ) := reCLM.hasFDerivAt.comp x
    ((ContinuousLinearMap.apply ℝ ℂ a).hasFDerivAt.comp x (hξ'.hasFDerivAt.comp x hP))
  have hp' := hp.hasDerivAt.comp_hasFDerivAt x ht
  have hq' := hq.hasDerivAt.comp_hasFDerivAt x ht
  have hcos := (((reCLM.hasFDerivAt.comp x hu).const_mul (2 * π)).mul_const E.period⁻¹).cos
  have h2 : HasFDerivAt (E.relativeForm (fun t => η * h t / 2) p q) _ x :=
    (ha.prodMk (hΨ.mul (hD (0, 1)))).prodMk
      ((hΨ.mul (hD (1, 0))).add (((hp'.mul ((hi.sub ha).pow 2)).sub
        ((hq'.mul hχ.hasFDerivAt).mul (hcos.const_sub 1))).const_mul E.sign))
  rw [h2.fderiv]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · simp [P, b, m, l, u, y, χ, χ', ξ']
    ring
  · simp [P, m, l, u, y, χ, χ', ξ', ξ'']
    ring
  · simp [P, b, m, a, l, u, y, χ, χ', ξ', ξ'', div_eq_mul_inv]
    ring

end SeibergWitten.HeegaardPlug

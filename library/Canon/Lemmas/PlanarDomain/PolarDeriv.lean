import Canon.Lemmas.PlanarDomain.Polar
import Mathlib.Analysis.InnerProductSpace.TwoDim
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The derivative of the polar collars

The polar collar `(t, w) ↦ a + r κ(t) w` of a round circle, read in the angular coordinate
`θ ↦ exp (θ * I)` of the circle, is the map `(t, θ) ↦ a + r κ(t) exp (θ * I)` of `ℝ × ℝ`.  This
file computes its derivative and shows that the two partial derivatives span a positive area for
the standard orientation of the complex plane: the polar collar preserves the orientation when
the cylinder is oriented with the radial coordinate first.

## Main results

* `PlanarDomain.hasFDerivAt_polarExp`: the derivative of the polar collar in angular coordinates.
* `PlanarDomain.areaForm_polarExp`, `PlanarDomain.areaForm_polarExp_pos`: the area spanned by its
  partial derivatives is `r ^ 2 * κ' t * κ t > 0`.
-/

open Set Metric Complex
open scoped ContDiff Manifold

noncomputable section

namespace PlanarDomain

/-- The polar collar in angular coordinates: `(t, θ) ↦ a + r κ(t) exp (θ * I)`. -/
def polarExp (a : ℂ) (r : ℝ) (p : ℝ × ℝ) : ℂ :=
  a + ((r * kappa p.1 : ℝ) : ℂ) * Complex.exp (p.2 * I)

/-- The polar collar in angular coordinates is the polar collar composed with the exponential
map `θ ↦ exp (θ * I)` of the circle. -/
theorem polar_circleExp (a : ℂ) (r t θ : ℝ) : polar a r (t, Circle.exp θ) = polarExp a r (t, θ) :=
  rfl

/-- The polar collar in angular coordinates is smooth. -/
theorem contDiff_polarExp (a : ℂ) (r : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (polarExp a r) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ => ((r * kappa p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_kappa.comp contDiff_fst))
  have hexp : ContDiff ℝ n Complex.exp :=
    (Complex.contDiff_exp (n := n)).restrict_scalars (𝕜 := ℝ) (𝕜' := ℂ)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * I)) :=
    hexp.comp ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  exact contDiff_const.add (h1.mul h2)

/-- The derivative of the polar collar in angular coordinates at `(t, θ)`: the radial vector
`r κ'(t) exp (θ * I)` in the first direction and the tangential vector `r κ(t) I exp (θ * I)`
in the second, where `κ'(t) = 1 / (1 + t ^ 2) / π`. -/
theorem hasFDerivAt_polarExp (a : ℂ) (r t θ : ℝ) :
    HasFDerivAt (polarExp a r)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          (((r * (1 / (1 + t ^ 2) / Real.pi) : ℝ) : ℂ) * Complex.exp (θ * I)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          (((r * kappa t : ℝ) : ℂ) * I * Complex.exp (θ * I)))
      (t, θ) := by
  have hρ : HasDerivAt (fun t : ℝ => r * kappa t) (r * (1 / (1 + t ^ 2) / Real.pi)) t :=
    (hasDerivAt_kappa t).const_mul r
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((r * kappa p.1 : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
        ((r * (1 / (1 + t ^ 2) / Real.pi) : ℝ) : ℂ)) (t, θ) := by
    have hc : HasDerivAt (fun t : ℝ => ((r * kappa t : ℝ) : ℂ))
        ((r * (1 / (1 + t ^ 2) / Real.pi) : ℝ) : ℂ) t := hρ.ofReal_comp
    have h := hc.hasFDerivAt.comp (t, θ) (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, θ)))
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => Complex.exp ((p.2 : ℂ) * I))
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * Complex.exp (θ * I))) (t, θ) := by
    have hc : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * I)) (I * Complex.exp (θ * I)) θ := by
      have h := ((hasDerivAt_id (θ : ℂ)).mul_const I).cexp
      have h' := h.comp_ofReal
      simpa [mul_comm] using h'
    have h := hc.hasFDerivAt.comp (t, θ) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, θ)))
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    simp
  have h3 := (h1.mul h2).const_add a
  refine h3.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  simp
  ring

/-- For the radial vector `u = c * exp (θ * I)` and the tangential vector
`v = d * I * exp (θ * I)`, with `c`, `d` real, the imaginary part of `conj u * v` is `c * d`. -/
theorem im_conj_radial_mul_tangential (c d θ : ℝ) :
    ((starRingEnd ℂ) ((c : ℂ) * Complex.exp (θ * I)) *
      ((d : ℂ) * I * Complex.exp (θ * I))).im = c * d := by
  have h : (starRingEnd ℂ) ((c : ℂ) * Complex.exp (θ * I)) * ((d : ℂ) * I * Complex.exp (θ * I))
      = ((c * d : ℝ) : ℂ) * I := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    have he : Complex.exp (θ * -I) * Complex.exp (θ * I) = 1 := by
      rw [← Complex.exp_add]
      simp
    calc (c : ℂ) * Complex.exp (θ * -I) * ((d : ℂ) * I * Complex.exp (θ * I))
        = (c : ℂ) * (d : ℂ) * I * (Complex.exp (θ * -I) * Complex.exp (θ * I)) := by ring
      _ = ((c * d : ℝ) : ℂ) * I := by rw [he]; push_cast; ring
  rw [h]
  simp

section AreaForm

attribute [local instance] Complex.finrank_real_complex_fact

/-- The oriented area, for the standard orientation of the complex plane, spanned by the two
partial derivatives of the polar collar in angular coordinates (`hasFDerivAt_polarExp`). -/
theorem areaForm_polarExp (r t θ : ℝ) :
    Complex.orientation.areaForm
        (((r * (1 / (1 + t ^ 2) / Real.pi) : ℝ) : ℂ) * Complex.exp (θ * I))
        (((r * kappa t : ℝ) : ℂ) * I * Complex.exp (θ * I)) =
      r * (1 / (1 + t ^ 2) / Real.pi) * (r * kappa t) := by
  rw [Complex.areaForm]
  exact im_conj_radial_mul_tangential _ _ θ

/-- The partial derivatives of the polar collar in angular coordinates, radial direction first,
span a positive area: the polar collar preserves the orientation. -/
theorem areaForm_polarExp_pos {r : ℝ} (hr : r ≠ 0) (t θ : ℝ) :
    0 < Complex.orientation.areaForm
        (((r * (1 / (1 + t ^ 2) / Real.pi) : ℝ) : ℂ) * Complex.exp (θ * I))
        (((r * kappa t : ℝ) : ℂ) * I * Complex.exp (θ * I)) := by
  rw [areaForm_polarExp]
  have h1 := deriv_kappa_pos t
  have h2 := kappa_pos t
  have h3 : 0 < r * r := mul_self_pos.2 hr
  calc (0 : ℝ) < r * r * ((1 / (1 + t ^ 2) / Real.pi) * kappa t) := mul_pos h3 (mul_pos h1 h2)
    _ = r * (1 / (1 + t ^ 2) / Real.pi) * (r * kappa t) := by ring

end AreaForm

end PlanarDomain

/-
Solutions near a flat ray in coordinates of another scale.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.Basic
import Canon.Lemmas.SeibergWitten.MovingField.Scaling

/-!
# Other scales near a flat ray

In coordinates of the scale `l` at a point of the ray, a solution near a flat ray is again one: the
length of the field along the ray is divided by `l`, and `κ` is multiplied by `l ^ 3`.

## Main results

* `SeibergWitten.FlatRay.rayFst_zoomProfile`, `SeibergWitten.FlatRay.raySnd_zoomProfile`: the field.
* `SeibergWitten.FlatRay.isSolutionOn_zoom`: **the equations** at another scale.
* `SeibergWitten.FlatRay.zoomForm_zoomForm`, `SeibergWitten.FlatRay.zoomSection_zoomSection`,
  `SeibergWitten.FlatRay.zoomProfile_zoomProfile`: two changes of the scale.
-/

open Complex SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate

noncomputable section

namespace SeibergWitten

/-- The equations on a smaller set. -/
theorem ZeroLine.IsSolutionOn.mono {κ : ℝ} {c : ℂ × ℂ → ℝ} {w α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U V : Set (ℂ × ℂ)} (h : IsSolutionOn κ c w U A α β) (hV : V ⊆ U) :
    IsSolutionOn κ c w V A α β where
  contDiffOn_form := h.contDiffOn_form.mono hV
  contDiffOn_first := h.contDiffOn_first.mono hV
  contDiffOn_second := h.contDiffOn_second.mono hV
  dbarAlong_fst p hp := h.dbarAlong_fst p (hV hp)
  dbarAlong_snd p hp := h.dbarAlong_snd p (hV hp)
  curvature_eq p hp := h.curvature_eq p (hV hp)
  trace_eq p hp := h.trace_eq p (hV hp)

namespace FlatRay

variable {κ l m : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)}

section Field

variable (b : ℂ) (p : ℂ × ℂ)

/-- The component of the field along the first factor. -/
theorem rayFst_zoomProfile :
    rayFst (zoomProfile b.im l k) p = l⁻¹ * rayFst k ((b, 0) + l • p) := by
  simp [rayFst, zoomProfile, div_eq_inv_mul]

/-- The derivative of the length of the field along the ray does not change. -/
theorem deriv_zoomProfile (hl : l ≠ 0) (t x : ℝ) :
    deriv (zoomProfile t l k) x = deriv k (t + l * x) := by
  have h := deriv_comp_mul_left l (fun s => k (t + s)) x
  rw [deriv_comp_const_add] at h
  rw [show zoomProfile t l k = fun x => k (t + l * x) / l from rfl, deriv_div_const, h, smul_eq_mul,
    mul_div_cancel_left₀ _ hl]

/-- The component of the field across the first factor. -/
theorem raySnd_zoomProfile (hl : l ≠ 0) :
    raySnd (zoomProfile b.im l k) p = l⁻¹ • raySnd k ((b, 0) + l • p) := by
  have h : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl
  simp only [raySnd, deriv_zoomProfile hl, real_smul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_im, im_ofReal_mul, re_ofReal_mul, zero_add, map_mul, conj_ofReal]
  push_cast
  field_simp

/-- The length of the field. -/
theorem rayLength_zoomProfile (hl : 0 < l) :
    rayLength (zoomProfile b.im l k) p = l⁻¹ * rayLength k ((b, 0) + l • p) := by
  rw [rayLength, rayLength, rayFst_zoomProfile, raySnd_zoomProfile b p hl.ne', norm_smul, norm_inv,
    Real.norm_of_nonneg hl.le, mul_pow, mul_pow, mul_left_comm, ← mul_add,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The size of the spinor. -/
theorem norm_zoomSection_sq (hl : 0 < l) (η : ℂ × ℂ → ℂ) :
    ‖zoomSection b l η p‖ ^ 2 = l⁻¹ * ‖η ((b, 0) + l • p)‖ ^ 2 := by
  rw [zoomSection, norm_mul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt hl.le]

/-- The product of the parts of the spinor. -/
theorem conj_zoomSection_mul (hl : 0 < l) :
    conj (zoomSection b l α p) * zoomSection b l β p =
      l⁻¹ • (conj (α ((b, 0) + l • p)) * β ((b, 0) + l • p)) := by
  have h : ((√l)⁻¹ : ℂ) ^ 2 = (l : ℂ)⁻¹ := by rw [inv_pow, ← ofReal_pow, Real.sq_sqrt hl.le]
  simp only [zoomSection, map_mul, conj_ofReal, real_smul]
  push_cast
  linear_combination conj (α ((b, 0) + l • p)) * β ((b, 0) + l • p) * h

/-- The part of the curvature that the equations do not determine. -/
theorem antiSelfDual_zoomForm (i : Fin 3) :
    antiSelfDual (zoomForm b l A) p i = l ^ 2 * antiSelfDual A ((b, 0) + l • p) i :=
  antiSelfDual_comp_scale _ _ _

end Field

/-- **The equations** at another scale. -/
theorem isSolutionOn_zoom (h : IsSolutionOn κ (rayFst k) (raySnd k) U A α β) (hl : 0 < l) (b : ℂ) :
    IsSolutionOn (l ^ 3 * κ) (rayFst (zoomProfile b.im l k)) (raySnd (zoomProfile b.im l k))
      ((fun p => (b, 0) + l • p) ⁻¹' U) (zoomForm b l A) (zoomSection b l α)
        (zoomSection b l β) := by
  have h1 := h.comp_scale hl (b, 0)
  rw [← funext (raySnd_zoomProfile b · hl.ne'), ← funext (rayFst_zoomProfile b ·)] at h1
  exact h1

section Twice

variable (b : ℂ)

/-- Two changes of the scale of a connection. -/
theorem zoomForm_zoomForm : zoomForm 0 m (zoomForm b l A) = zoomForm b (l * m) A := by
  funext p
  simp [zoomForm, smul_smul, mul_comm m l, Prod.mk_zero_zero]

/-- Two changes of the scale of a spinor. -/
theorem zoomSection_zoomSection (hl : 0 ≤ l) :
    zoomSection 0 m (zoomSection b l α) = zoomSection b (l * m) α := by
  funext p
  simp [zoomSection, smul_smul, Real.sqrt_mul hl, mul_assoc, mul_left_comm, Prod.mk_zero_zero]

/-- Two changes of the scale of the field. -/
theorem zoomProfile_zoomProfile (t : ℝ) :
    zoomProfile 0 m (zoomProfile t l k) = zoomProfile t (l * m) k := by
  funext x
  simp [zoomProfile, div_div, mul_assoc]

end Twice

end FlatRay

end SeibergWitten

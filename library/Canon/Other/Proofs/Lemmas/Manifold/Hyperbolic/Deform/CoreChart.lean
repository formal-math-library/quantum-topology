import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndModel

/-!
# Coordinates about the core of a deformed end

When the end of parameter `u` completes, the horoball above height `H` is developed round an axis.
In the coordinates `(σ, w)` of turns along the core and a transverse disc, the point of height
`H / ‖w‖` is developed at the point `coreChart u ω H (σ, w)`, which makes sense on the core too,
once it is pushed along the axis by the amount `coreTwist u H ‖w‖`.

## Main results

* `Canon.DeformedEnd.bend_eq_coreChart`
* `Canon.DeformedEnd.coreChart_zero`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon.DeformedEnd

open UpperHalfSpace3 LatticeCusp

/-- How much the point at radius `ρ` of a completed end is shrunk along the axis, against the
point at radius one. -/
def coreShrink (u : ℂ) (H ρ : ℝ) : ℝ :=
  √(1 + 1 / (H * ‖u‖) ^ 2) / √(1 + ρ ^ 2 / (H * ‖u‖) ^ 2)

/-- The shrinking is positive. -/
theorem coreShrink_pos (u : ℂ) (H ρ : ℝ) : 0 < coreShrink u H ρ := by
  unfold coreShrink
  positivity

/-- The shift along the axis between the height coordinate and the radius. -/
def coreTwist (u : ℂ) (H ρ : ℝ) : ℝ := Real.log (ρ * coreShrink u H ρ)

/-- There is no shift at radius one. -/
theorem coreTwist_one (u : ℂ) (H : ℝ) : coreTwist u H 1 = 0 := by
  unfold coreTwist coreShrink
  rw [one_pow, one_mul, div_self (by positivity), Real.log_one]

/-- The point with coordinates `(σ, w)` about the axis of a completed end of parameter `u` whose
core has complex length `ω`, before the axis is moved into place. -/
def coreChart (u ω : ℂ) {H : ℝ} (hH : 0 < H) (x : ℝ × ℂ) : UpperHalfSpace3 :=
  ⟨Complex.exp (x.1 * ω) * (x.2 / u) * coreShrink u H ‖x.2‖,
    ‖Complex.exp (x.1 * ω)‖ * H * coreShrink u H ‖x.2‖,
    mul_pos (mul_pos (norm_pos_iff.2 (Complex.exp_ne_zero _)) hH) (coreShrink_pos _ _ _)⟩

variable {u ω : ℂ} {H : ℝ}

/-- The coordinates are continuous. -/
theorem continuous_coreChart (hH : 0 < H) : Continuous (coreChart u ω hH) := by
  have h1 : Continuous fun x : ℝ × ℂ => coreShrink u H ‖x.2‖ := by
    unfold coreShrink
    refine continuous_const.div (by fun_prop) fun x => ?_
    positivity
  refine continuous_of_coordinates ?_ ?_ <;> unfold coreChart <;> simp only <;> fun_prop

/-- The core goes to the axis, at a height linear in the exponent. -/
theorem coreChart_zero (hH : 0 < H) (σ : ℝ) :
    coreChart u ω hH (σ, 0) =
      ⟨0, Real.exp (σ * ω.re + Real.log (H * coreShrink u H 0)), Real.exp_pos _⟩ := by
  ext1
  · simp [coreChart]
  · simp only [coreChart, norm_zero, Real.exp_add, Real.exp_log (mul_pos hH (coreShrink_pos u H 0)),
      Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

/-- A point of the end of radius `ρ`, turned by `θ` and shifted along the axis, is developed at
the point with those coordinates. -/
theorem bend_eq_coreChart (hu : u ≠ 0) (hH : 0 < H) {ρ : ℝ} (hρ : 0 < ρ) {σ θ : ℝ}
    {q : UpperHalfSpace3} (hq : q.height = H / ρ)
    (hz : u * q.base = σ * ω + θ * Complex.I + coreTwist u H ρ) :
    bend u q = translationMatrix (-u⁻¹) •
      coreChart u ω hH (σ, (ρ : ℂ) * Complex.exp (θ * Complex.I)) := by
  have hn : ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖ = ρ := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ]
  have hL : Real.exp (coreTwist u H ρ) = ρ * coreShrink u H ρ :=
    Real.exp_log (mul_pos hρ (coreShrink_pos _ _ _))
  have he : Complex.exp (u * q.base) =
      Complex.exp (σ * ω) * Complex.exp (θ * Complex.I) * (ρ * coreShrink u H ρ : ℝ) := by
    rw [hz, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, hL]
  ext1
  · refine mul_left_cancel₀ hu ?_
    simp only [translationMatrix_smul_base, bend, coreChart, mul_bendBase, he, hn]
    push_cast
    field_simp
    ring
  · simp only [translationMatrix_smul_height, bend, coreChart, hn, hq, hz]
    rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Real.exp_add, hL, Complex.norm_exp]
    simp
    field_simp

end Canon.DeformedEnd

end

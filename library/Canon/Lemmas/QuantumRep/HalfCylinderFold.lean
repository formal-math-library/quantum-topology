/-
A folded annulus of the half-cylinder, from its boundary circle to the boundary of a disc.
-/
import Canon.Lemmas.QuantumRep.HalfCylinderDisc

/-!
# A folded annulus of the half-cylinder

The relations of the operator space that fix the curves parallel to a boundary component are
written with injective collars.  To see what injectivity is for, one needs a continuous map of
the cylinder `Circle × [0, 1]` into the surface which covers the boundary component at the
level `0` and a circle that bounds a disc at the level `1`.  This file provides one in the
half-cylinder `[0, ∞) × S¹`: with the angle `θ = 2π Re ζ`, the map
`(ζ, s) ↦ (s (3 + cos θ), exp (i ((1 - s) θ + s sin θ)))`.  As `ζ` runs over the circle, the
angle `θ` runs from `2π` down to `-2π` and back, so that at the level `0` the map runs over the
boundary circle forth and back, and at the level `1` over the boundary circle of the disc
`QuantumRep.halfCylinderDisc`.  Nothing here refers to the operator space.

## Main definitions and results

* `QuantumRep.halfCylinderFold`: the folded annulus; it is continuous.
* `QuantumRep.image_halfCylinderFold_zero`: its circle at the level `0` is the boundary circle
  of the half-cylinder.
* `QuantumRep.image_halfCylinderFold_one`: its circle at the level `1` is the boundary circle
  of the disc.
-/

open Set Function Metric

noncomputable section

namespace QuantumRep

open Manifold (halfLineMk)

/-- The folded annulus of the half-cylinder `[0, ∞) × S¹`: with the angle `θ = 2π Re ζ`, the
point `(ζ, s)` of the cylinder goes to `(s (3 + cos θ), exp (i ((1 - s) θ + s sin θ)))`. -/
def halfCylinderFold (p : Circle × ℝ) : EuclideanHalfSpace 1 × Circle :=
  (halfLineMk (p.2 * (3 + Real.cos (2 * Real.pi * (p.1 : ℂ).re))),
    Circle.exp ((1 - p.2) * (2 * Real.pi * (p.1 : ℂ).re) +
      p.2 * Real.sin (2 * Real.pi * (p.1 : ℂ).re)))

/-- The folded annulus is continuous. -/
theorem continuous_halfCylinderFold : Continuous halfCylinderFold := by
  have hθ : Continuous fun p : Circle × ℝ => 2 * Real.pi * (p.1 : ℂ).re :=
    continuous_const.mul (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))
  exact (Manifold.continuous_halfLineMk.comp
    (continuous_snd.mul (continuous_const.add (Real.continuous_cos.comp hθ)))).prodMk
    (Circle.exp.continuous.comp (((continuous_const.sub continuous_snd).mul hθ).add
      (continuous_snd.mul (Real.continuous_sin.comp hθ))))

/-- Every point of the unit circle is `exp (2π i Re ζ)` for some point `ζ` of the circle: the
angle `2π Re ζ` takes all values between `-2π` and `2π`. -/
theorem exists_circle_exp_re_eq {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ ζ : Circle, Complex.exp ((2 * Real.pi * (ζ : ℂ).re : ℝ) * Complex.I) = z := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set x : ℝ := z.arg / (2 * Real.pi) with hx
  have hx1 : -1 ≤ x := by
    rw [hx, le_div_iff₀ hpi]
    linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
  have hx2 : x ≤ 1 := by
    rw [hx, div_le_iff₀ hpi]
    linarith [Complex.arg_le_pi z, Real.pi_pos]
  refine ⟨Circle.exp (Real.arccos x), ?_⟩
  have hre : ((Circle.exp (Real.arccos x) : Circle) : ℂ).re = x := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arccos hx1 hx2]
  have h2 : 2 * Real.pi * x = z.arg := by
    rw [hx]
    field_simp
  rw [hre, h2]
  have h := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at h

/-- At the level `0` the folded annulus covers the boundary circle of the half-cylinder. -/
theorem image_halfCylinderFold_zero :
    halfCylinderFold '' (univ ×ˢ {0}) = halfCylinderCollar '' (univ ×ˢ {0}) := by
  have h : ∀ ζ : Circle, halfCylinderFold (ζ, 0) =
      halfCylinderCollar (Circle.exp (2 * Real.pi * (ζ : ℂ).re), 0) := fun ζ => by
    simp [halfCylinderFold, halfCylinderCollar]
  ext q
  constructor
  · rintro ⟨⟨ζ, s⟩, ⟨-, hs⟩, rfl⟩
    obtain rfl : s = 0 := hs
    exact ⟨(Circle.exp (2 * Real.pi * (ζ : ℂ).re), 0), ⟨mem_univ _, rfl⟩, (h ζ).symm⟩
  · rintro ⟨⟨ξ, s⟩, ⟨-, hs⟩, rfl⟩
    obtain rfl : s = 0 := hs
    obtain ⟨ζ, hζ⟩ := exists_circle_exp_re_eq (Circle.norm_coe ξ)
    refine ⟨(ζ, 0), ⟨mem_univ _, rfl⟩, ?_⟩
    have hξ : Circle.exp (2 * Real.pi * (ζ : ℂ).re) = ξ :=
      Circle.ext (by rw [Circle.coe_exp]; exact hζ)
    rw [h ζ, hξ]

/-- At the level `1` the folded annulus covers the boundary circle of the disc
`halfCylinderDisc`. -/
theorem image_halfCylinderFold_one :
    halfCylinderFold '' (univ ×ˢ {1}) = halfCylinderDisc '' sphere 0 1 := by
  have h : ∀ ζ : Circle, halfCylinderFold (ζ, 1) =
      halfCylinderDisc (Complex.exp ((2 * Real.pi * (ζ : ℂ).re : ℝ) * Complex.I)) := fun ζ => by
    simp only [halfCylinderFold, halfCylinderDisc, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, one_mul, sub_self, zero_mul, zero_add]
  ext q
  constructor
  · rintro ⟨⟨ζ, s⟩, ⟨-, hs⟩, rfl⟩
    obtain rfl : s = 1 := hs
    exact ⟨_, by rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I], (h ζ).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨ζ, hζ⟩ := exists_circle_exp_re_eq (mem_sphere_zero_iff_norm.1 hz)
    exact ⟨(ζ, 1), ⟨mem_univ _, rfl⟩, by rw [h ζ, hζ]⟩

end QuantumRep

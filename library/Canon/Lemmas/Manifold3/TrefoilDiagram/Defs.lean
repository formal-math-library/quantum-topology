/-
The genus one diagram of the trefoil with two basepoints: the circles and the knot.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.CliffordCurves
import Canon.Lemmas.Knot.TorusPoint
import Canon.Lemmas.Manifold3.PointedEquator
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The genus one diagram of the trefoil: circles and knot

On the Clifford torus `|z₁| = |z₂|` of the three-sphere in `ℝ⁴ = ℂ²`, with angles `θ₁` of `z₁`
and `θ₂` of `z₂`, the trefoil has a Heegaard diagram of genus one with one basepoint of each
kind whose two circles meet in three points.  Its circles are the standard ones, sheared along
the torus by a trapezoid wave `trap θ = profile (sin θ)`, of slope `± 8 / (3 π)` at the
multiples of `π` and constant `±1` around the odd multiples of `π / 2`:

* the lower circle is `θ₂ = π + (π / 2) trap θ₁`;
* the upper circle is `θ₁ = π + (π / 2) trap θ₂`.

The knot is the torus knot `θ₁ = 2 t`, `θ₂ = 3 t`, pushed off the torus: its points are
`(cos ψ e^{2 i t}, sin ψ e^{3 i t})` with `ψ = π / 4 + (cos t - cos (2 π / 5)) / 4`, so that it
lies in the solid torus `|z₁| ≤ |z₂|` for `|t| ≤ 2 π / 5` and in the other one for the rest of
the period.

## Main definitions

* `Manifold3.TrefoilDiagram.profile`: the clamped arcsine behind the trapezoid wave.
* `Manifold3.TrefoilDiagram.lowerCircle`, `Manifold3.TrefoilDiagram.upperCircle`: the two
  circles.
* `Manifold3.TrefoilDiagram.knotCurve`: the pushed torus knot, as a curve in `ℝ⁴`.
-/

open Real Metric Set Knot

namespace Manifold3

namespace TrefoilDiagram

/-- The clamped arcsine: `profile (sin θ)` is the trapezoid wave of period `2 π` which is
`8 θ / (3 π)` for `|θ| ≤ 3 π / 8`, constant `1` for `3 π / 8 ≤ θ ≤ 5 π / 8`, and odd. -/
noncomputable def profile (v : ℝ) : ℝ :=
  max (-1) (min 1 (8 / (3 * π) * arcsin v))

/-- The angle by which the circles are sheared, over a point whose other complex coordinate
has imaginary part `v / √2`. -/
noncomputable def shearAngle (v : ℝ) : ℝ :=
  π / 2 * profile v

/-- The lower circle of the diagram: `u ↦ (u, -e^{i φ}) / √2` with `φ = (π / 2) profile (Im u)`,
in the coordinates of `ℝ⁴ = ℂ²`.  In the angles of the Clifford torus it is the curve
`θ₂ = π + (π / 2) profile (sin θ₁)`. -/
noncomputable def lowerCircle (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -cos (shearAngle (u : ℂ).im) / √2,
      -sin (shearAngle (u : ℂ).im) / √2], mem_sphere_fin_four (by
    have h := circle_re_sq_add_im_sq u
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hc := sin_sq_add_cos_sq (shearAngle (u : ℂ).im)
    field_simp
    nlinarith)⟩

/-- The upper circle of the diagram: `u ↦ (-e^{i φ}, u) / √2` with `φ = (π / 2) profile (Im u)`,
in the coordinates of `ℝ⁴ = ℂ²`.  In the angles of the Clifford torus it is the curve
`θ₁ = π + (π / 2) profile (sin θ₂)`. -/
noncomputable def upperCircle (u : Circle) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨!₂[-cos (shearAngle (u : ℂ).im) / √2, -sin (shearAngle (u : ℂ).im) / √2, (u : ℂ).re / √2,
      (u : ℂ).im / √2], mem_sphere_fin_four (by
    have h := circle_re_sq_add_im_sq u
    have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hc := sin_sq_add_cos_sq (shearAngle (u : ℂ).im)
    field_simp
    nlinarith)⟩

/-- The angle between the knot and the first complex axis: `π / 4` on the Clifford torus, more
inside the solid torus `|z₁| ≤ |z₂|`. -/
noncomputable def knotAngle (t : ℝ) : ℝ :=
  π / 4 + (cos t - cos (2 * π / 5)) / 4

/-- The pushed torus knot `t ↦ (cos ψ e^{2 i t}, sin ψ e^{3 i t})` with `ψ = knotAngle t`, as a
curve in `ℝ⁴ = ℂ²`. -/
noncomputable def knotCurve (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  torusPoint (cos (knotAngle t)) (sin (knotAngle t)) (2 * t) (3 * t)

/-- The point of the Clifford torus with the angles `θ₁` and `θ₂`. -/
noncomputable def cliffordAngles (θ₁ θ₂ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨torusPoint (1 / √2) (1 / √2) θ₁ θ₂, torusPoint.mem_sphere _ _ (by
    rw [div_pow, Real.sq_sqrt zero_le_two]
    norm_num)⟩

/-! ### Angles on the Clifford torus -/

/-- The coordinates of the point of the Clifford torus with given angles. -/
theorem coe_cliffordAngles (θ₁ θ₂ : ℝ) :
    (cliffordAngles θ₁ θ₂ : EuclideanSpace ℝ (Fin 4)) =
      torusPoint (1 / √2) (1 / √2) θ₁ θ₂ := rfl

/-- The point with the angles `θ₁` and `θ₂` is the point `(e^{i θ₁}, e^{i θ₂}) / √2` of the
standard parametrisation of the Clifford torus. -/
theorem cliffordAngles_eq_cliffordMap (θ₁ θ₂ : ℝ) :
    cliffordAngles θ₁ θ₂ = cliffordMap (Circle.exp θ₁) (Circle.exp θ₂) := by
  apply Subtype.ext
  ext j
  fin_cases j <;>
    simp [cliffordAngles, cliffordMap, cliffordRadius, torusPoint, sphereMk,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The point with given angles lies in both solid tori, that is, on the Clifford torus. -/
theorem cliffordAngles_mem_inter (θ₁ θ₂ : ℝ) :
    cliffordAngles θ₁ θ₂ ∈
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
        {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
            (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  rw [cliffordAngles_eq_cliffordMap]
  have h₁ := cliffordMap_sq_fst (Circle.exp θ₁) (Circle.exp θ₂)
  have h₂ := cliffordMap_sq_snd (Circle.exp θ₁) (Circle.exp θ₂)
  exact ⟨(h₁.trans h₂.symm).le, (h₂.trans h₁.symm).le⟩

/-- Two points of the Clifford torus given by angles coincide exactly when their angles differ
by integer multiples of `2 π`. -/
theorem cliffordAngles_eq_iff {a b a' b' : ℝ} :
    cliffordAngles a b = cliffordAngles a' b' ↔
      (∃ k : ℤ, a - a' = k * (2 * π)) ∧ ∃ l : ℤ, b - b' = l * (2 * π) := by
  have h2 : (1 / √2 : ℝ) ≠ 0 := by positivity
  rw [Subtype.ext_iff, coe_cliffordAngles, coe_cliffordAngles, torusPoint.eq_iff,
    or_iff_right h2, or_iff_right h2]

/-- The lower circle in the angles of the Clifford torus: it is the curve
`θ₂ = π + shearAngle (sin θ₁)`. -/
theorem lowerCircle_exp (θ : ℝ) :
    lowerCircle (Circle.exp θ) = cliffordAngles θ (π + shearAngle (sin θ)) := by
  have hre : (Circle.exp θ : ℂ).re = cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp θ : ℂ).im = sin θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine Subtype.ext ?_
  rw [coe_cliffordAngles, euclidean_four_ext_iff]
  change (Circle.exp θ : ℂ).re / √2 = _ ∧ (Circle.exp θ : ℂ).im / √2 = _ ∧
    -cos (shearAngle (Circle.exp θ : ℂ).im) / √2 = _ ∧
    -sin (shearAngle (Circle.exp θ : ℂ).im) / √2 = _
  rw [hre, him]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, cos_add, sin_add, cos_pi, sin_pi]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- The upper circle in the angles of the Clifford torus: it is the curve
`θ₁ = π + shearAngle (sin θ₂)`. -/
theorem upperCircle_exp (θ : ℝ) :
    upperCircle (Circle.exp θ) = cliffordAngles (π + shearAngle (sin θ)) θ := by
  have hre : (Circle.exp θ : ℂ).re = cos θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him : (Circle.exp θ : ℂ).im = sin θ := by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  refine Subtype.ext ?_
  rw [coe_cliffordAngles, euclidean_four_ext_iff]
  change -cos (shearAngle (Circle.exp θ : ℂ).im) / √2 = _ ∧
    -sin (shearAngle (Circle.exp θ : ℂ).im) / √2 = _ ∧
    (Circle.exp θ : ℂ).re / √2 = _ ∧ (Circle.exp θ : ℂ).im / √2 = _
  rw [hre, him]
  simp only [torusPoint.apply_zero, torusPoint.apply_one, torusPoint.apply_two,
    torusPoint.apply_three, cos_add, sin_add, cos_pi, sin_pi]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- A point of the Clifford torus lies on the lower circle exactly when its angles satisfy the
equation of the circle modulo `2 π`. -/
theorem cliffordAngles_mem_range_lowerCircle_iff {θ₁ θ₂ : ℝ} :
    cliffordAngles θ₁ θ₂ ∈ range lowerCircle ↔
      ∃ k : ℤ, θ₂ - (π + shearAngle (sin θ₁)) = k * (2 * π) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [lowerCircle_exp, cliffordAngles_eq_iff] at hu
    obtain ⟨⟨k, hk⟩, l, hl⟩ := hu
    have hθ : θ = θ₁ + k * (2 * π) := by linarith
    have hs : sin θ = sin θ₁ := by rw [hθ, sin_add_int_mul_two_pi]
    rw [hs] at hl
    exact ⟨-l, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨Circle.exp θ₁, ?_⟩
    rw [lowerCircle_exp, cliffordAngles_eq_iff]
    exact ⟨⟨0, by simp⟩, -k, by push_cast; linarith⟩

/-- A point of the Clifford torus lies on the upper circle exactly when its angles satisfy the
equation of the circle modulo `2 π`. -/
theorem cliffordAngles_mem_range_upperCircle_iff {θ₁ θ₂ : ℝ} :
    cliffordAngles θ₁ θ₂ ∈ range upperCircle ↔
      ∃ k : ℤ, θ₁ - (π + shearAngle (sin θ₂)) = k * (2 * π) := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    rw [upperCircle_exp, cliffordAngles_eq_iff] at hu
    obtain ⟨⟨k, hk⟩, l, hl⟩ := hu
    have hθ : θ = θ₂ + l * (2 * π) := by linarith
    have hs : sin θ = sin θ₂ := by rw [hθ, sin_add_int_mul_two_pi]
    rw [hs] at hk
    exact ⟨-k, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    refine ⟨Circle.exp θ₂, ?_⟩
    rw [upperCircle_exp, cliffordAngles_eq_iff]
    exact ⟨⟨-k, by push_cast; linarith⟩, 0, by simp⟩

end TrefoilDiagram

end Manifold3

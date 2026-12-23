/-
A hyperbolic circle in one face of the developed ideal square, and the knot over it.
-/
import Canon.Lemmas.Teichmuller.IdealSquare
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Canon.Lemmas.Skein.VerticalTangle
import Canon.Skein.VerticalArc
import Canon.Teichmuller.HolonomyLift

/-!
# A circle in the ideal square

The square cut by a diagonal is developed in the upper half-plane, for every `t > 0`, onto the
ideal triangles with vertices `∞, -1, 0` and `∞, 0, t` (`Teichmuller.squareDev`).  The hyperbolic
circle with centre `-1 / 2 + i` through the point `-1 / 2 + (5 / 4) i` lies inside the first of
these triangles.  This file writes the circle in the barycentric coordinates of the face, which
gives a smooth embedded closed curve of the square, the same for every `t`, carries a knot with
vertical framing over it, and computes the canonical lift of the holonomy along it: minus the
identity matrix.

## Main definitions and statements

* `Teichmuller.squareCircle`: the circle, as the orbit of a point under the rotations about its
  centre, run once in unit time.
* `Teichmuller.squareLoop`: the closed curve of the square developed onto the circle;
  `Teichmuller.squareDev_squareLoop`, `Teichmuller.contMDiff_squareLoop`,
  `Teichmuller.mfderiv_squareLoop_ne_zero`, `Teichmuller.exists_int_of_squareLoop_eq`.
* `Teichmuller.squareKnot`, `Teichmuller.isVerticalKnot_squareKnot`: the knot with vertical
  framing over the loop.
* `Teichmuller.isHolonomyLift_squareLoop`: the lift of the holonomy along the loop is `-1`.
-/

open UpperHalfPlane Topology
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

/-- The point `(5 / 4) i` of the upper half-plane. -/
noncomputable def circleBase : ℍ := ⟨(5 / 4 : ℝ) * Complex.I, by simp⟩

/-- The point `(5 / 4) i` as a complex number. -/
theorem circleBase_coe : (circleBase : ℂ) = (5 / 4 : ℝ) * Complex.I := rfl

/-- The point `(5 / 4) i` is not the point `i`. -/
theorem circleBase_ne_I : circleBase ≠ UpperHalfPlane.I := by
  intro h
  have h2 := congrArg (fun w : ℍ => (w : ℂ).im) h
  simp only [circleBase_coe, UpperHalfPlane.coe_I] at h2
  norm_num at h2

/-- The hyperbolic circle with centre `-1 / 2 + i` through the point `-1 / 2 + (5 / 4) i`, run
once in unit time: the orbit of this point under the rotations about the centre. -/
noncomputable def squareCircle (u : ℝ) : ℍ := trans (-1 / 2) • (rot (Real.pi * u) • circleBase)

/-- The points of the circle as complex numbers. -/
theorem squareCircle_coe (u : ℝ) :
    (squareCircle u : ℂ) = ((Real.cos (Real.pi * u) : ℂ) * ((5 / 4 : ℝ) * Complex.I) +
      (Real.sin (Real.pi * u) : ℂ)) / (-(Real.sin (Real.pi * u) : ℂ) * ((5 / 4 : ℝ) * Complex.I) +
      (Real.cos (Real.pi * u) : ℂ)) + ((-1 / 2 : ℝ) : ℂ) := by
  rw [squareCircle, trans_smul_coe, rot_smul_coe, circleBase_coe]

/-- The denominator in the coordinates of the points of the circle. -/
noncomputable def circleDenom (u : ℝ) : ℝ :=
  Real.cos (Real.pi * u) ^ 2 + 25 / 16 * Real.sin (Real.pi * u) ^ 2

/-- The denominator in terms of the sine alone. -/
theorem circleDenom_eq (u : ℝ) : circleDenom u = 1 + 9 / 16 * Real.sin (Real.pi * u) ^ 2 := by
  have := Real.cos_sq_add_sin_sq (Real.pi * u)
  unfold circleDenom
  linarith

/-- The denominator is at least `1`. -/
theorem one_le_circleDenom (u : ℝ) : 1 ≤ circleDenom u := by
  rw [circleDenom_eq]
  nlinarith [sq_nonneg (Real.sin (Real.pi * u))]

/-- The denominator is at most `25 / 16`. -/
theorem circleDenom_le (u : ℝ) : circleDenom u ≤ 25 / 16 := by
  rw [circleDenom_eq]
  nlinarith [Real.sin_sq_le_one (Real.pi * u)]

/-- The real and imaginary parts of the points of the circle. -/
theorem squareCircle_re_im (u : ℝ) :
    (squareCircle u : ℂ).re =
        -1 / 2 - 9 / 16 * (Real.sin (Real.pi * u) * Real.cos (Real.pi * u)) / circleDenom u ∧
      (squareCircle u : ℂ).im = 5 / 4 / circleDenom u := by
  have hD : circleDenom u ≠ 0 := (lt_of_lt_of_le one_pos (one_le_circleDenom u)).ne'
  have h1 := Real.cos_sq_add_sin_sq (Real.pi * u)
  set c := Real.cos (Real.pi * u) with hc
  set s := Real.sin (Real.pi * u) with hs
  have nre : ((c : ℂ) * ((5 / 4 : ℝ) * Complex.I) + (s : ℂ)).re = s := by simp
  have nim : ((c : ℂ) * ((5 / 4 : ℝ) * Complex.I) + (s : ℂ)).im = 5 / 4 * c := by
    simp
    ring
  have dre : (-(s : ℂ) * ((5 / 4 : ℝ) * Complex.I) + (c : ℂ)).re = c := by simp
  have dim : (-(s : ℂ) * ((5 / 4 : ℝ) * Complex.I) + (c : ℂ)).im = -(5 / 4 * s) := by
    simp
    ring
  have hn : Complex.normSq (-(s : ℂ) * ((5 / 4 : ℝ) * Complex.I) + (c : ℂ)) = circleDenom u := by
    rw [Complex.normSq_apply, dre, dim]
    unfold circleDenom
    ring
  rw [squareCircle_coe, Complex.add_re, Complex.add_im, Complex.div_re, Complex.div_im, nre, nim,
    dre, dim, hn, Complex.ofReal_re, Complex.ofReal_im]
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination (5 : ℝ) * h1

/-- The points of the circle lie above the interval `[-25 / 32, -7 / 32]`, at height at least
`4 / 5`. -/
theorem squareCircle_bounds (u : ℝ) :
    -25 / 32 ≤ (squareCircle u : ℂ).re ∧ (squareCircle u : ℂ).re ≤ -7 / 32 ∧
      4 / 5 ≤ (squareCircle u : ℂ).im := by
  obtain ⟨hre, him⟩ := squareCircle_re_im u
  have hD1 := one_le_circleDenom u
  have hD2 := circleDenom_le u
  have hD : 0 < circleDenom u := lt_of_lt_of_le one_pos hD1
  have h1 := Real.cos_sq_add_sin_sq (Real.pi * u)
  set c := Real.cos (Real.pi * u)
  set s := Real.sin (Real.pi * u)
  have hsc1 : s * c / circleDenom u ≤ 1 / 2 := by
    rw [div_le_iff₀ hD]
    nlinarith [sq_nonneg (s - c)]
  have hsc2 : -(1 / 2) ≤ s * c / circleDenom u := by
    rw [le_div_iff₀ hD]
    nlinarith [sq_nonneg (s + c)]
  have e : 9 / 16 * (s * c) / circleDenom u = 9 / 16 * (s * c / circleDenom u) := by ring
  rw [hre, him, e]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [le_div_iff₀ hD]
  linarith

/-- The point of the plane of barycentric coordinates that corresponds to the point `z` of the
ideal triangle with vertices `∞, -1, 0`: its two coordinates are the barycentric coordinates of
`z` with respect to the vertices `-1` and `0`. -/
noncomputable def trianglePlaneCoord (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-z.re / (1 + (z.im - Real.sqrt ((1 + z.re) * -z.re))),
    (1 + z.re) / (1 + (z.im - Real.sqrt ((1 + z.re) * -z.re)))]

/-- A point `z` above the interval `(-1, 0)` and above the half-circle on this interval has
positive barycentric coordinates in the ideal triangle with vertices `∞, -1, 0`, and it is the
point of the triangle with these coordinates. -/
theorem idealPoint_trianglePlaneCoord {z : ℂ} (h1 : -1 < z.re) (h0 : z.re < 0)
    (hq : Real.sqrt ((1 + z.re) * -z.re) < z.im) :
    (∀ i, 0 < Surface.planeToTriangle (trianglePlaneCoord z) i) ∧
      idealPoint (-1) 0 (Surface.planeToTriangle (trianglePlaneCoord z)) = z := by
  set σ := Real.sqrt ((1 + z.re) * -z.re) with hσ
  set q := z.im - σ with hqdef
  have hq0 : 0 < q := sub_pos.2 hq
  have hq1 : 0 < 1 + q := by linarith
  have e1 : Surface.planeToTriangle (trianglePlaneCoord z) 1 = -z.re / (1 + q) := rfl
  have e2 : Surface.planeToTriangle (trianglePlaneCoord z) 2 = (1 + z.re) / (1 + q) := rfl
  have e0 : Surface.planeToTriangle (trianglePlaneCoord z) 0 = q / (1 + q) := by
    rw [Surface.planeToTriangle_apply_zero]
    change 1 - -z.re / (1 + q) - (1 + z.re) / (1 + q) = q / (1 + q)
    field_simp
    ring
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · change 0 < Surface.planeToTriangle (trianglePlaneCoord z) 0
      rw [e0]
      positivity
    · change 0 < Surface.planeToTriangle (trianglePlaneCoord z) 1
      rw [e1]
      exact div_pos (by linarith) hq1
    · change 0 < Surface.planeToTriangle (trianglePlaneCoord z) 2
      rw [e2]
      exact div_pos (by linarith) hq1
  · have hsqrt : Real.sqrt (-z.re / (1 + q) * ((1 + z.re) / (1 + q))) = σ / (1 + q) := by
      have : -z.re / (1 + q) * ((1 + z.re) / (1 + q)) = (1 + z.re) * -z.re / (1 + q) ^ 2 := by
        field_simp
      rw [this, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hq1.le]
    apply Complex.ext
    · rw [idealPoint_re, e1, e2]
      field_simp
      ring
    · rw [idealPoint_im, e0, e1, e2, hsqrt]
      field_simp
      rw [hqdef]
      ring

/-! ### The circle in the face `0` of the square -/

/-- The circle is a smooth curve of the upper half-plane. -/
theorem contDiff_squareCircle {n : WithTop ℕ∞} : ContDiff ℝ n fun u => (squareCircle u : ℂ) := by
  have e : (fun u => (squareCircle u : ℂ)) =
      fun u => ((rot (Real.pi * u) • circleBase : ℍ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) :=
    funext fun u => trans_smul_coe _ _
  rw [e]
  exact (contDiff_rot_smul Real.pi circleBase).add contDiff_const

/-- The velocity of the circle vanishes nowhere. -/
theorem deriv_squareCircle_ne_zero (u : ℝ) : deriv (fun u => (squareCircle u : ℂ)) u ≠ 0 := by
  have e : (fun u => (squareCircle u : ℂ)) =
      fun u => ((rot (Real.pi * u) • circleBase : ℍ) : ℂ) + ((-1 / 2 : ℝ) : ℂ) :=
    funext fun u => trans_smul_coe _ _
  rw [e, deriv_add_const]
  exact deriv_rot_smul_ne_zero Real.pi Real.pi_ne_zero circleBase circleBase_ne_I u

/-- The circle is a closed curve: it has period `1`. -/
theorem squareCircle_add_one (u : ℝ) : squareCircle (u + 1) = squareCircle u := by
  rw [squareCircle, squareCircle, rot_pi_mul_add_one_smul]

/-- The circle is run once: two parameters with the same point differ by an integer. -/
theorem exists_int_of_squareCircle_eq {u u' : ℝ} (h : squareCircle u = squareCircle u') :
    ∃ k : ℤ, u' = u + k := by
  have h1 : rot (Real.pi * u) • circleBase = rot (Real.pi * u') • circleBase :=
    MulAction.injective (trans (-1 / 2)) h
  have h2 : rot (Real.pi * (u' - u)) • circleBase = circleBase := by
    have e : rot (Real.pi * u') = rot (Real.pi * u) * rot (Real.pi * (u' - u)) := by
      rw [← rot_add]
      congr 1
      ring
    rw [e, mul_smul] at h1
    exact (MulAction.injective (rot (Real.pi * u)) h1).symm
  have h3 := congrArg (fun w : ℍ => (w : ℂ)) h2
  simp only [rot_smul_coe, circleBase_coe] at h3
  have hden := sl2_denom_ne_zero (rot (Real.pi * (u' - u))) circleBase
  simp only [rot_apply, circleBase_coe] at hden
  have hden' : -(Real.sin (Real.pi * (u' - u)) : ℂ) * ((5 / 4 : ℝ) * Complex.I) +
      (Real.cos (Real.pi * (u' - u)) : ℂ) ≠ 0 := by simpa using hden
  rw [div_eq_iff hden'] at h3
  have h4 : (Real.sin (Real.pi * (u' - u)) : ℂ) * (1 + ((5 / 4 : ℝ) * Complex.I) ^ 2) = 0 := by
    linear_combination h3
  have h5 : (1 : ℂ) + ((5 / 4 : ℝ) * Complex.I) ^ 2 ≠ 0 := by
    rw [mul_pow, Complex.I_sq]
    intro h
    have := congrArg Complex.re h
    norm_num at this
  have h6 : Real.sin (Real.pi * (u' - u)) = 0 := by
    exact_mod_cast (mul_eq_zero.1 h4).resolve_right h5
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h6
  refine ⟨k, ?_⟩
  have hpi := Real.pi_ne_zero
  have : (k : ℝ) = u' - u := by
    apply mul_right_cancel₀ hpi
    rw [hk]
    ring
  linarith

/-- The curve of the plane of barycentric coordinates of the face `0` that is developed onto the
circle. -/
noncomputable def circleCurve (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  trianglePlaneCoord (squareCircle u : ℂ)

/-- The points of the curve have positive barycentric coordinates, and the point of the ideal
triangle with vertices `∞, -1, 0` with these coordinates is the point of the circle. -/
theorem circleCurve_spec (u : ℝ) :
    (∀ i, 0 < Surface.planeToTriangle (circleCurve u) i) ∧
      idealPoint (-1) 0 (Surface.planeToTriangle (circleCurve u)) = squareCircle u := by
  obtain ⟨h1, h2, h3⟩ := squareCircle_bounds u
  refine idealPoint_trianglePlaneCoord (by linarith) (by linarith) (lt_of_le_of_lt ?_
    (lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 4 / 5) h3))
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  nlinarith [sq_nonneg ((squareCircle u : ℂ).re + 1 / 2)]

/-- The curve of barycentric coordinates is smooth. -/
theorem contDiff_circleCurve : ContDiff ℝ ∞ circleCurve := by
  have hz : ContDiff ℝ ∞ fun u => (squareCircle u : ℂ) := contDiff_squareCircle
  have hx : ContDiff ℝ ∞ fun u => (squareCircle u : ℂ).re := Complex.reCLM.contDiff.comp hz
  have hy : ContDiff ℝ ∞ fun u => (squareCircle u : ℂ).im := Complex.imCLM.contDiff.comp hz
  have hpos : ∀ u, (1 + (squareCircle u : ℂ).re) * -(squareCircle u : ℂ).re ≠ 0 := by
    intro u
    obtain ⟨h1, h2, -⟩ := squareCircle_bounds u
    exact mul_ne_zero (by linarith) (by linarith)
  have hs : ContDiff ℝ ∞ fun u =>
      Real.sqrt ((1 + (squareCircle u : ℂ).re) * -(squareCircle u : ℂ).re) :=
    ((contDiff_const.add hx).mul hx.neg).sqrt hpos
  have hq : ∀ u, 1 + ((squareCircle u : ℂ).im -
      Real.sqrt ((1 + (squareCircle u : ℂ).re) * -(squareCircle u : ℂ).re)) ≠ 0 := by
    intro u
    obtain ⟨h1, h2, h3⟩ := squareCircle_bounds u
    have : Real.sqrt ((1 + (squareCircle u : ℂ).re) * -(squareCircle u : ℂ).re) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      nlinarith [sq_nonneg ((squareCircle u : ℂ).re + 1 / 2)]
    intro h
    linarith
  have hd : ContDiff ℝ ∞ fun u => 1 + ((squareCircle u : ℂ).im -
      Real.sqrt ((1 + (squareCircle u : ℂ).re) * -(squareCircle u : ℂ).re)) :=
    contDiff_const.add (hy.sub hs)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact hx.neg.div hd hq
  · exact (contDiff_const.add hx).div hd hq

/-- The parametrisation of the ideal triangle with vertices `∞, -1, 0` by the plane of
barycentric coordinates is differentiable at the points with positive coordinates. -/
theorem differentiableAt_idealPoint_planeToTriangle {p : EuclideanSpace ℝ (Fin 2)}
    (h0 : 0 < p 0) (h1 : 0 < p 1) :
    DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) => idealPoint (-1) 0 (Surface.planeToTriangle p)) p := by
  have d0 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) p :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have d1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 1) p :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have dA : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => -1 * p 0 + 0 * p 1) p :=
    (d0.const_mul _).add (d1.const_mul _)
  have dB : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
      1 - p 0 - p 1 + (0 - -1) * Real.sqrt (p 0 * p 1)) p :=
    (((differentiableAt_const _).sub d0).sub d1).add
      (((d0.mul d1).sqrt (mul_pos h0 h1).ne').const_mul _)
  have dC : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0 + p 1) p := d0.add d1
  have hne : (((p 0 + p 1 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (add_pos h0 h1).ne'
  have hA : DifferentiableAt ℝ
      (fun p : EuclideanSpace ℝ (Fin 2) => ((-1 * p 0 + 0 * p 1 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p dA
  have hB : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
      ((1 - p 0 - p 1 + (0 - -1) * Real.sqrt (p 0 * p 1) : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p dB
  have hC : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => ((p 0 + p 1 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p dC
  have key : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
      (((-1 * p 0 + 0 * p 1 : ℝ) : ℂ) +
        ((1 - p 0 - p 1 + (0 - -1) * Real.sqrt (p 0 * p 1) : ℝ) : ℂ) * Complex.I) *
          (((p 0 + p 1 : ℝ) : ℂ))⁻¹) p :=
    (hA.add (hB.mul (differentiableAt_const Complex.I))).mul (hC.inv hne)
  have e : (fun p : EuclideanSpace ℝ (Fin 2) => idealPoint (-1) 0 (Surface.planeToTriangle p)) =
      fun p : EuclideanSpace ℝ (Fin 2) => (((-1 * p 0 + 0 * p 1 : ℝ) : ℂ) +
        ((1 - p 0 - p 1 + (0 - -1) * Real.sqrt (p 0 * p 1) : ℝ) : ℂ) * Complex.I) *
          (((p 0 + p 1 : ℝ) : ℂ))⁻¹ := by
    funext p
    rw [idealPoint, div_eq_mul_inv]
    rfl
  rw [e]
  exact key

/-- The velocity of the curve of barycentric coordinates vanishes nowhere. -/
theorem deriv_circleCurve_ne_zero (u : ℝ) : deriv circleCurve u ≠ 0 := by
  intro h0
  have hΨ := differentiableAt_idealPoint_planeToTriangle
    (p := circleCurve u) ((circleCurve_spec u).1 1) ((circleCurve_spec u).1 2)
  have hc : DifferentiableAt ℝ circleCurve u := contDiff_circleCurve.differentiable (by simp) u
  have h := fderiv_comp_deriv u hΨ hc
  rw [h0, map_zero] at h
  have e : (fun p : EuclideanSpace ℝ (Fin 2) => idealPoint (-1) 0 (Surface.planeToTriangle p)) ∘
      circleCurve = fun u => (squareCircle u : ℂ) := funext fun u => (circleCurve_spec u).2
  rw [e] at h
  exact deriv_squareCircle_ne_zero u h

/-! ### The loop of the square and the knot over it -/

/-- The loop of the square, in its face `0`, that is developed onto the circle. -/
noncomputable def squareLoop (u : ℝ) : Surface.IdealRealization squareSide :=
  Surface.IdealRealization.planeFace squareSide 0 (circleCurve u)

/-- The points of the loop are points of the face `0` with positive barycentric coordinates. -/
theorem squareLoop_eq (u : ℝ) :
    squareLoop u = Surface.IdealRealization.mk squareSide 0
      ⟨Surface.planeToTriangle (circleCurve u),
        Surface.planeToTriangle_mem_of_pos (circleCurve_spec u).1⟩ :=
  Surface.IdealRealization.planeFace_of_mem 0 _

/-- The development of the square sends the loop onto the circle, for every `t > 0`. -/
theorem squareDev_squareLoop (t : ℝ) (ht : 0 < t) (u : ℝ) :
    squareDev t ht (squareLoop u) = squareCircle u := by
  apply UpperHalfPlane.ext
  rw [squareLoop_eq, squareDev_mk_zero]
  exact (circleCurve_spec u).2

/-- The loop is a closed curve: it has period `1`. -/
theorem periodic_squareLoop : Function.Periodic squareLoop 1 := fun u => by
  rw [squareLoop, squareLoop, circleCurve, circleCurve, squareCircle_add_one]

/-- The loop is run once: two parameters with the same point differ by an integer. -/
theorem exists_int_of_squareLoop_eq {u u' : ℝ} (h : squareLoop u = squareLoop u') :
    ∃ k : ℤ, u' = u + k :=
  exists_int_of_squareCircle_eq (by
    rw [← squareDev_squareLoop 1 one_pos, h, squareDev_squareLoop])

/-- The plane of barycentric coordinates is a neighbourhood of the points of the curve. -/
theorem planeTriangle_mem_nhds_circleCurve (u : ℝ) :
    Surface.planeToTriangle ⁻¹' Surface.idealTriangle ∈ 𝓝 (circleCurve u) :=
  Filter.mem_of_superset (Surface.isOpen_planeToTriangle_pos.mem_nhds (circleCurve_spec u).1)
    fun _ hp => Surface.planeToTriangle_mem_of_pos hp

/-- The loop is a smooth curve of the square. -/
theorem contMDiff_squareLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ squareLoop := by
  rw [← contMDiffOn_univ]
  exact (Surface.IdealRealization.contMDiffOn_planeFace (side := squareSide) 0).comp
    contDiff_circleCurve.contMDiff.contMDiffOn
    fun u _ => Surface.planeToTriangle_mem_of_pos (circleCurve_spec u).1

/-- The loop is immersed: its velocity vanishes nowhere. -/
theorem mfderiv_squareLoop_ne_zero (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) squareLoop u ≠ 0 := by
  intro h0
  have hp : Surface.planeToTriangle (circleCurve u) ∈ Surface.idealTriangle :=
    Surface.planeToTriangle_mem_of_pos (circleCurve_spec u).1
  have hnhds := planeTriangle_mem_nhds_circleCurve u
  have hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (Surface.IdealRealization.planeFace squareSide 0) (circleCurve u) :=
    ((Surface.IdealRealization.contMDiffOn_planeFace (side := squareSide) 0 _ hp).contMDiffAt
      hnhds).mdifferentiableAt (by simp)
  have hcd : DifferentiableAt ℝ circleCurve u := contDiff_circleCurve.differentiable (by simp) u
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (Surface.IdealRealization.planeFace squareSide 0 ∘ circleCurve) u = 0 := h0
  rw [mfderiv_comp u hg hcd.mdifferentiableAt] at hcomp
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (Surface.IdealRealization.planeFace squareSide 0) (circleCurve u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) circleCurve u (1 : ℝ)) = 0 :=
    DFunLike.congr_fun hcomp (1 : ℝ)
  rw [← mfderivWithin_of_mem_nhds hnhds] at h1
  obtain ⟨b, hb, -⟩ := Surface.IdealRealization.exists_basis_mfderivWithin_planeFace
    (side := squareSide) 0 hp
  have hinj := Surface.injective_of_single_eq_basis
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (Surface.IdealRealization.planeFace squareSide 0)
      (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) (circleCurve u) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap b hb
  have h2 := hinj (h1.trans (map_zero _).symm)
  rw [mfderiv_eq_fderiv] at h2
  exact deriv_circleCurve_ne_zero u h2

/-- The points of the loop are interior points of the square. -/
theorem isInteriorPoint_squareLoop (u : ℝ) : (𝓡∂ 2).IsInteriorPoint (squareLoop u) := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : squareLoop u ∈ (𝓡∂ 2).boundary (Surface.IdealRealization squareSide) := h
  rw [squareLoop_eq, Surface.IdealRealization.mk_mem_boundary_iff] at h'
  obtain ⟨j, hj, -⟩ := h'
  exact ((circleCurve_spec u).1 (j + 2)).ne' hj

/-- The vertical band of half-height `1` over the loop, at the height `0`, is a band family. -/
theorem isBandFamily_squareLoop :
    Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => Skein.verticalBand squareLoop (fun _ => 0) 1) :=
  Skein.isBandFamily_verticalBand_fin_one one_pos contMDiff_squareLoop contDiff_const
    periodic_squareLoop (fun _ => rfl) mfderiv_squareLoop_ne_zero
    (fun _ _ h => Or.inl (exists_int_of_squareLoop_eq h)) isInteriorPoint_squareLoop

/-- The knot with vertical framing over the loop of the square: the stated tangle without ends
whose points are the points over the loop at the heights between `-1` and `1`. -/
noncomputable def squareKnot (L : Type*) :
    Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (Surface.IdealRealization squareSide)) L :=
  Skein.linkTangle _ L isBandFamily_squareLoop

/-- The knot over the loop of the square is a knot with vertical framing over this loop. -/
theorem isVerticalKnot_squareKnot (L : Type*) : (squareKnot L).IsVerticalKnot squareLoop :=
  ⟨fun _ => 0, 1, Skein.isTangleParam_of_isBandFamily isBandFamily_squareLoop _, rfl,
    fun _ => rfl⟩

/-! ### The holonomy along the loop -/

/-- Following the direction of the circle once around gives the matrix `-1`: the rotations about
the centre carry the starting point and its direction along the circle, and they end at the
conjugate of the rotation matrix of angle `π`. -/
theorem isTangentLift_squareCircle : IsTangentLift squareCircle (-1) := by
  have hg : ∀ t s : ℝ, (trans (-1 / 2) * rot (Real.pi * t) * (trans (-1 / 2))⁻¹) • squareCircle s =
      squareCircle (t + s) := by
    intro t s
    rw [squareCircle, squareCircle, mul_smul, mul_smul, inv_smul_smul, mul_add, rot_add,
      mul_smul]
  refine ⟨fun t => trans (-1 / 2) * rot (Real.pi * t) * (trans (-1 / 2))⁻¹,
    (continuous_const.mul (continuous_rot.comp (continuous_const.mul continuous_id))).mul
      continuous_const, by simp [rot_zero], by simp [rot_pi], fun t _ => ⟨?_, 1, one_pos, ?_⟩⟩
  · rw [hg, add_zero]
  · simp only [hg, Complex.ofReal_one, one_mul]
    exact deriv_comp_const_add (fun s => (squareCircle s : ℂ)) t 0 |>.trans (by rw [add_zero])

/-- The identity of the square and its development, for `t > 0`, form a developing map. -/
theorem isDevelopment_squareDev (t : ℝ) (ht : 0 < t) :
    IsDevelopment (id : Surface.IdealRealization squareSide → Surface.IdealRealization squareSide)
      (squareDev t ht) :=
  ⟨isCoveringMap_id, continuous_squareDev t ht,
    fun _ => ⟨Set.univ, Filter.univ_mem, (injective_squareDev t ht).injOn⟩,
    fun _ _ hab => ⟨Homeomorph.refl _, 1, hab, fun _ => rfl, fun _ => (one_smul _ _).symm⟩⟩

/-- For the development of the square, for every `t > 0`, the canonical lift of the holonomy
along the loop is minus the identity matrix. -/
theorem isHolonomyLift_squareLoop (t : ℝ) (ht : 0 < t) :
    IsHolonomyLift (id : Surface.IdealRealization squareSide → Surface.IdealRealization squareSide)
      (squareDev t ht) squareLoop (-1) := by
  refine ⟨isDevelopment_squareDev t ht, periodic_squareLoop, squareLoop,
    contMDiff_squareLoop.continuous, fun _ => rfl, ?_, ?_, ?_⟩
  · simp only [squareDev_squareLoop]
    exact contDiff_squareCircle
  · simp only [squareDev_squareLoop]
    exact deriv_squareCircle_ne_zero
  · simp only [squareDev_squareLoop]
    exact isTangentLift_squareCircle

end Teichmuller

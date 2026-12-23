/-
A hyperbolic circle in one face of the sphere with three punctures, and the knot over it.
-/
import Canon.Lemmas.Teichmuller.SphereSurface
import Canon.Lemmas.Teichmuller.SphereVertex
import Canon.Lemmas.Teichmuller.SquareCircle

/-!
# A circle in the sphere with three punctures

The sphere with three punctures, made of two ideal triangles glued along their three sides, is
the quotient of the upper half-plane by the level two group; the projection
`Hyperbolic.Pleated.sphereProj` sends the ideal triangle with vertices `0`, `1`, `∞` onto the
face `0`, a point going to the point of the face with the same barycentric coordinates.  The
hyperbolic circle with centre `1 / 2 + i` through the point `1 / 2 + (5 / 4) i` lies inside this
triangle.  This file writes the circle in the barycentric coordinates of the face, which gives a
smooth embedded closed curve of the sphere with three punctures, carries a knot with vertical
framing over it, and computes the canonical lift of the holonomy along it for the complete
hyperbolic structure: minus the identity matrix.

## Main definitions and statements

* `Teichmuller.sphereCircle`: the circle, as the orbit of a point under the rotations about its
  centre, run once in unit time.
* `Teichmuller.sphereLoop`: the closed curve of the sphere with three punctures covered by the
  circle; `Teichmuller.sphereProj_sphereCircle`, `Teichmuller.contMDiff_sphereLoop`,
  `Teichmuller.mfderiv_sphereLoop_ne_zero`, `Teichmuller.exists_int_of_sphereLoop_eq`.
* `Teichmuller.sphereKnot`, `Teichmuller.isVerticalKnot_sphereKnot`: the knot with vertical
  framing over the loop.
* `Teichmuller.isHolonomyLift_sphereLoop`: the lift of the holonomy along the loop is `-1`.
-/

open UpperHalfPlane Topology
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

open Hyperbolic.Pleated Surface

/-! ### The circle -/

/-- The hyperbolic circle with centre `1 / 2 + i` through the point `1 / 2 + (5 / 4) i`, run
once in unit time: the orbit of this point under the rotations about the centre. -/
noncomputable def sphereCircle (u : ℝ) : ℍ := trans (1 / 2) • (rot (Real.pi * u) • circleBase)

/-- The circle is the circle of the ideal square moved by the translation `z ↦ z + 1`. -/
theorem sphereCircle_eq (u : ℝ) : sphereCircle u = trans 1 • squareCircle u := by
  rw [sphereCircle, squareCircle, ← mul_smul (trans 1), ← trans_add]
  norm_num

/-- The points of the circle as complex numbers. -/
theorem sphereCircle_coe (u : ℝ) : (sphereCircle u : ℂ) = (squareCircle u : ℂ) + 1 := by
  rw [sphereCircle_eq, trans_smul_coe]
  simp

/-- The points of the circle lie above the interval `[7 / 32, 25 / 32]`, at height at least
`4 / 5`. -/
theorem sphereCircle_bounds (u : ℝ) :
    7 / 32 ≤ (sphereCircle u : ℂ).re ∧ (sphereCircle u : ℂ).re ≤ 25 / 32 ∧
      4 / 5 ≤ (sphereCircle u : ℂ).im := by
  obtain ⟨h1, h2, h3⟩ := squareCircle_bounds u
  rw [sphereCircle_coe, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The circle is a smooth curve of the upper half-plane. -/
theorem contDiff_sphereCircle {n : WithTop ℕ∞} : ContDiff ℝ n fun u => (sphereCircle u : ℂ) := by
  have e : (fun u => (sphereCircle u : ℂ)) = fun u => (squareCircle u : ℂ) + 1 :=
    funext sphereCircle_coe
  rw [e]
  exact contDiff_squareCircle.add contDiff_const

/-- The circle is a continuous curve of the upper half-plane. -/
theorem continuous_sphereCircle : Continuous sphereCircle :=
  UpperHalfPlane.isEmbedding_coe.continuous_iff.2 (contDiff_sphereCircle (n := 0)).continuous

/-- The velocity of the circle vanishes nowhere. -/
theorem deriv_sphereCircle_ne_zero (u : ℝ) : deriv (fun u => (sphereCircle u : ℂ)) u ≠ 0 := by
  have e : (fun u => (sphereCircle u : ℂ)) = fun u => (squareCircle u : ℂ) + 1 :=
    funext sphereCircle_coe
  rw [e, deriv_add_const]
  exact deriv_squareCircle_ne_zero u

/-- The circle is a closed curve: it has period `1`. -/
theorem sphereCircle_add_one (u : ℝ) : sphereCircle (u + 1) = sphereCircle u := by
  rw [sphereCircle, sphereCircle, rot_pi_mul_add_one_smul]

/-- The circle is run once: two parameters with the same point differ by an integer. -/
theorem exists_int_of_sphereCircle_eq {u u' : ℝ} (h : sphereCircle u = sphereCircle u') :
    ∃ k : ℤ, u' = u + k := by
  rw [sphereCircle_eq, sphereCircle_eq] at h
  exact exists_int_of_squareCircle_eq (MulAction.injective (trans 1) h)

/-- The points of the circle lie in the ideal triangle with vertices `0`, `1`, `∞`. -/
theorem sphereCircle_mem_sphereTile (u : ℝ) : sphereCircle u ∈ sphereTile 0 := by
  obtain ⟨h1, h2, h3⟩ := sphereCircle_bounds u
  have e1 : (sphereCircle u).re = (sphereCircle u : ℂ).re := rfl
  have e2 : (sphereCircle u).im = (sphereCircle u : ℂ).im := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.val_zero, Nat.cast_zero, add_zero, e1]
    linarith
  · simp only [Fin.val_zero, Nat.cast_zero, add_zero, e1]
    linarith
  · simp only [Fin.val_zero, Nat.cast_zero, add_zero, e1, e2]
    nlinarith [sq_nonneg ((sphereCircle u : ℂ).re - 1 / 2)]

/-! ### The circle in barycentric coordinates -/

/-- The point of the plane of barycentric coordinates that corresponds to the point `z` of the
ideal triangle with vertices `0`, `1`, `∞`: its two coordinates are the barycentric coordinates
of `z` with respect to the vertices `1` and `∞`. -/
noncomputable def tilePlaneCoord (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.re / (1 + z.im ^ 2 - z.re * (1 - z.re)), 1 - 1 / (1 + z.im ^ 2 - z.re * (1 - z.re))]

/-- The barycentric coordinates of a point of the upper half-plane in the ideal triangle with
vertices `0`, `1`, `∞`, read in the plane of barycentric coordinates. -/
theorem planeToTriangle_tilePlaneCoord (z : ℍ) :
    planeToTriangle (tilePlaneCoord (z : ℂ)) = triangleChartInv (tilePoint 0 z) := by
  have hD : (1 : ℝ) + (z : ℂ).im ^ 2 - (z : ℂ).re * (1 - (z : ℂ).re) ≠ 0 := by
    nlinarith [sq_nonneg ((z : ℂ).re - 1 / 2), sq_nonneg (z : ℂ).im]
  funext i
  fin_cases i
  · change 1 - (z : ℂ).re / (1 + (z : ℂ).im ^ 2 - (z : ℂ).re * (1 - (z : ℂ).re)) -
        (1 - 1 / (1 + (z : ℂ).im ^ 2 - (z : ℂ).re * (1 - (z : ℂ).re))) = _
    simp only [triangleChartInv, tilePoint, Hyperbolic.UpperHalfSpace.mk_z,
      Hyperbolic.UpperHalfSpace.mk_t, Complex.ofReal_re, Fin.val_zero, Nat.cast_zero, add_zero]
    change _ = (1 - (z : ℂ).re) / (1 + (z : ℂ).im ^ 2 - (z : ℂ).re * (1 - (z : ℂ).re))
    field_simp
    ring
  · change (z : ℂ).re / (1 + (z : ℂ).im ^ 2 - (z : ℂ).re * (1 - (z : ℂ).re)) = _
    simp only [triangleChartInv, tilePoint, Hyperbolic.UpperHalfSpace.mk_z,
      Hyperbolic.UpperHalfSpace.mk_t, Complex.ofReal_re, Fin.val_zero, Nat.cast_zero, add_zero]
    rfl
  · change 1 - 1 / (1 + (z : ℂ).im ^ 2 - (z : ℂ).re * (1 - (z : ℂ).re)) = _
    simp only [triangleChartInv, tilePoint, Hyperbolic.UpperHalfSpace.mk_z,
      Hyperbolic.UpperHalfSpace.mk_t, Complex.ofReal_re, Fin.val_zero, Nat.cast_zero, add_zero]
    rfl

/-- The curve of the plane of barycentric coordinates of the face `0` that corresponds to the
circle. -/
noncomputable def sphereCurve (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  tilePlaneCoord (sphereCircle u : ℂ)

/-- The denominator of the barycentric coordinates is larger than `1` on the circle. -/
theorem one_lt_sphereCircle_denom (u : ℝ) :
    1 < 1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re) := by
  obtain ⟨-, -, h3⟩ := sphereCircle_bounds u
  nlinarith [sq_nonneg ((sphereCircle u : ℂ).re - 1 / 2)]

/-- The points of the curve have positive barycentric coordinates. -/
theorem sphereCurve_pos (u : ℝ) : ∀ i, 0 < planeToTriangle (sphereCurve u) i := by
  obtain ⟨h1, h2, -⟩ := sphereCircle_bounds u
  have hD := one_lt_sphereCircle_denom u
  have hD0 : 0 < 1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re) := by linarith
  intro i
  fin_cases i
  · change 0 < 1 - (sphereCircle u : ℂ).re / (1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re)) -
        (1 - 1 / (1 + (sphereCircle u : ℂ).im ^ 2 -
          (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re)))
    have e : 1 - (sphereCircle u : ℂ).re / (1 + (sphereCircle u : ℂ).im ^ 2 -
        (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re)) -
          (1 - 1 / (1 + (sphereCircle u : ℂ).im ^ 2 -
            (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re))) =
        (1 - (sphereCircle u : ℂ).re) / (1 + (sphereCircle u : ℂ).im ^ 2 -
          (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re)) := by
      field_simp
      ring
    rw [e]
    exact div_pos (by linarith) hD0
  · change 0 < (sphereCircle u : ℂ).re / (1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re))
    exact div_pos (by linarith) hD0
  · change 0 < 1 - 1 / (1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re))
    rw [sub_pos, div_lt_one hD0]
    exact hD

/-- The curve of barycentric coordinates is smooth. -/
theorem contDiff_sphereCurve : ContDiff ℝ ∞ sphereCurve := by
  have hz : ContDiff ℝ ∞ fun u => (sphereCircle u : ℂ) := contDiff_sphereCircle
  have hx : ContDiff ℝ ∞ fun u => (sphereCircle u : ℂ).re := Complex.reCLM.contDiff.comp hz
  have hy : ContDiff ℝ ∞ fun u => (sphereCircle u : ℂ).im := Complex.imCLM.contDiff.comp hz
  have hd : ContDiff ℝ ∞ fun u => 1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re) :=
    (contDiff_const.add (hy.pow 2)).sub (hx.mul (contDiff_const.sub hx))
  have hne : ∀ u, 1 + (sphereCircle u : ℂ).im ^ 2 -
      (sphereCircle u : ℂ).re * (1 - (sphereCircle u : ℂ).re) ≠ 0 := fun u =>
    (lt_trans one_pos (one_lt_sphereCircle_denom u)).ne'
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact hx.div hd hne
  · exact contDiff_const.sub (contDiff_const.div hd hne)

/-- The parametrisation of the ideal triangle with vertices `0`, `1`, `∞` by the plane of
barycentric coordinates: the point with coordinates `(x₀, x₁, x₂)`, `x₀ = 1 - p₀ - p₁`,
`x₁ = p₀`, `x₂ = p₁`, is the point over `x₁ / (x₀ + x₁)` at the height
`√(x₀ x₁ + x₁ x₂ + x₂ x₀) / (x₀ + x₁)`. -/
noncomputable def tilePlanePoint (p : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((p 0 : ℝ) + (Real.sqrt ((1 - p 0 - p 1) * p 0 + p 0 * p 1 + p 1 * (1 - p 0 - p 1)) : ℝ) *
    Complex.I) * (((1 - p 1 : ℝ)) : ℂ)⁻¹

/-- The parametrisation of the ideal triangle sends the barycentric coordinates of a point above
the half-circle on `[0, 1]` to this point. -/
theorem tilePlanePoint_tilePlaneCoord {z : ℂ} (hy : 0 < z.im)
    (hD : 1 < 1 + z.im ^ 2 - z.re * (1 - z.re)) : tilePlanePoint (tilePlaneCoord z) = z := by
  set D := 1 + z.im ^ 2 - z.re * (1 - z.re) with hDdef
  have hD0 : 0 < D := by linarith
  have e0 : tilePlaneCoord z 0 = z.re / D := rfl
  have e1 : tilePlaneCoord z 1 = 1 - 1 / D := rfl
  have hs : (1 - z.re / D - (1 - 1 / D)) * (z.re / D) + z.re / D * (1 - 1 / D) +
      (1 - 1 / D) * (1 - z.re / D - (1 - 1 / D)) = (z.im / D) ^ 2 := by
    field_simp
    rw [hDdef]
    ring
  have hsqrt : Real.sqrt ((1 - z.re / D - (1 - 1 / D)) * (z.re / D) + z.re / D * (1 - 1 / D) +
      (1 - 1 / D) * (1 - z.re / D - (1 - 1 / D))) = z.im / D := by
    rw [hs, Real.sqrt_sq (div_pos hy hD0).le]
  have hinv : (1 : ℝ) - (1 - 1 / D) = D⁻¹ := by
    field_simp
    ring
  rw [tilePlanePoint, e0, e1, hsqrt, hinv]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD0.ne'
  apply Complex.ext
  · simp only [Complex.ofReal_inv, inv_inv, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    field_simp
    ring
  · simp only [Complex.ofReal_inv, inv_inv, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_im, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im]
    field_simp
    ring

/-- The parametrisation of the ideal triangle sends the curve of barycentric coordinates onto
the circle. -/
theorem tilePlanePoint_sphereCurve (u : ℝ) :
    tilePlanePoint (sphereCurve u) = (sphereCircle u : ℂ) :=
  tilePlanePoint_tilePlaneCoord (lt_of_lt_of_le (by norm_num) (sphereCircle_bounds u).2.2)
    (one_lt_sphereCircle_denom u)

/-- The parametrisation of the ideal triangle with vertices `0`, `1`, `∞` by the plane of
barycentric coordinates is differentiable at the points with positive coordinates. -/
theorem differentiableAt_tilePlanePoint {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ∀ i, 0 < planeToTriangle p i) : DifferentiableAt ℝ tilePlanePoint p := by
  have h0 : 0 < 1 - p 0 - p 1 := hp 0
  have h1 : 0 < p 0 := hp 1
  have h2 : 0 < p 1 := hp 2
  have d0 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 0) p :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have d1 : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => p 1) p :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt
  have dc : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 0 - p 1) p :=
    ((differentiableAt_const _).sub d0).sub d1
  have hσ : (1 - p 0 - p 1) * p 0 + p 0 * p 1 + p 1 * (1 - p 0 - p 1) ≠ 0 := by positivity
  have dS : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
      Real.sqrt ((1 - p 0 - p 1) * p 0 + p 0 * p 1 + p 1 * (1 - p 0 - p 1))) p :=
    (((dc.mul d0).add (d0.mul d1)).add (d1.mul dc)).sqrt hσ
  have dB : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => 1 - p 1) p :=
    (differentiableAt_const _).sub d1
  have hne : (((1 - p 1 : ℝ)) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 1 - p 1 := by linarith
    exact_mod_cast this.ne'
  have hA : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => ((p 0 : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p d0
  have hS : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) =>
      ((Real.sqrt ((1 - p 0 - p 1) * p 0 + p 0 * p 1 + p 1 * (1 - p 0 - p 1)) : ℝ) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p dS
  have hB : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin 2) => (((1 - p 1 : ℝ)) : ℂ)) p :=
    Complex.ofRealCLM.differentiableAt.comp p dB
  exact (hA.add (hS.mul (differentiableAt_const Complex.I))).mul (hB.inv hne)

/-- The velocity of the curve of barycentric coordinates vanishes nowhere. -/
theorem deriv_sphereCurve_ne_zero (u : ℝ) : deriv sphereCurve u ≠ 0 := by
  intro h0
  have hΨ := differentiableAt_tilePlanePoint (sphereCurve_pos u)
  have hc : DifferentiableAt ℝ sphereCurve u := contDiff_sphereCurve.differentiable (by simp) u
  have h := fderiv_comp_deriv u hΨ hc
  rw [h0, map_zero] at h
  have e : tilePlanePoint ∘ sphereCurve = fun u => (sphereCircle u : ℂ) :=
    funext tilePlanePoint_sphereCurve
  rw [e] at h
  exact deriv_sphereCircle_ne_zero u h

/-! ### The loop of the sphere with three punctures -/

/-- The loop of the sphere with three punctures, in its face `0`, that is covered by the
circle. -/
noncomputable def sphereLoop (u : ℝ) : IdealRealization sphereSide :=
  IdealRealization.planeFace sphereSide 0 (sphereCurve u)

/-- The points of the loop are points of the face `0` with positive barycentric coordinates. -/
theorem sphereLoop_eq (u : ℝ) :
    sphereLoop u = IdealRealization.mk sphereSide 0
      ⟨planeToTriangle (sphereCurve u), planeToTriangle_mem_of_pos (sphereCurve_pos u)⟩ :=
  IdealRealization.planeFace_of_mem 0 _

/-- The projection of the upper half-plane onto the sphere with three punctures sends the circle
onto the loop. -/
theorem sphereProj_sphereCircle (u : ℝ) : sphereProj (sphereCircle u) = sphereLoop u := by
  have hz := sphereCircle_mem_sphereTile u
  have h1 : (1 : FareySet.Modular.sanov) • sphereCircle u ∈ sphereTile 0 := by
    rw [one_smul]
    exact hz
  have e : sphereProj (sphereCircle u) = sphereProjFun (sphereCircle u) := rfl
  rw [e, sphereProjFun_eq (sphereCircle u) 1 0 h1, tileCoord_congr (one_smul _ _) h1 hz,
    sphereLoop_eq]
  congr 1
  exact Subtype.ext (planeToTriangle_tilePlaneCoord (sphereCircle u)).symm

/-- The loop is a closed curve: it has period `1`. -/
theorem periodic_sphereLoop : Function.Periodic sphereLoop 1 := fun u => by
  rw [sphereLoop, sphereLoop, sphereCurve, sphereCurve, sphereCircle_add_one]

/-- The loop is run once: two parameters with the same point differ by an integer. -/
theorem exists_int_of_sphereLoop_eq {u u' : ℝ} (h : sphereLoop u = sphereLoop u') :
    ∃ k : ℤ, u' = u + k := by
  refine exists_int_of_sphereCircle_eq (UpperHalfPlane.ext ?_)
  rw [← tilePlanePoint_sphereCurve u, ← tilePlanePoint_sphereCurve u']
  rw [sphereLoop_eq, sphereLoop_eq] at h
  rcases (IdealRealization.mk_eq_mk_iff sideLeTwo_sphereSide).1 h with
    ⟨-, hx⟩ | ⟨k, l, -, -, hk, -⟩
  · have hx' := congrArg Subtype.val hx
    have e : sphereCurve u = sphereCurve u' := by
      ext i
      fin_cases i
      · exact congrFun hx' 1
      · exact congrFun hx' 2
    rw [e]
  · exact absurd hk (sphereCurve_pos u (k + 2)).ne'

/-- The plane of barycentric coordinates is a neighbourhood of the points of the curve. -/
theorem planeTriangle_mem_nhds_sphereCurve (u : ℝ) :
    planeToTriangle ⁻¹' idealTriangle ∈ 𝓝 (sphereCurve u) :=
  Filter.mem_of_superset (isOpen_planeToTriangle_pos.mem_nhds (sphereCurve_pos u))
    fun _ hp => planeToTriangle_mem_of_pos hp

/-! ### The knot over the loop -/

/-- The loop is a smooth curve of the sphere with three punctures. -/
theorem contMDiff_sphereLoop : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ sphereLoop := by
  rw [← contMDiffOn_univ]
  exact (IdealRealization.contMDiffOn_planeFace (side := sphereSide) 0).comp
    contDiff_sphereCurve.contMDiff.contMDiffOn
    fun u _ => planeToTriangle_mem_of_pos (sphereCurve_pos u)

/-- The loop is immersed: its velocity vanishes nowhere. -/
theorem mfderiv_sphereLoop_ne_zero (u : ℝ) : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) sphereLoop u ≠ 0 := by
  intro h0
  have hp : planeToTriangle (sphereCurve u) ∈ idealTriangle :=
    planeToTriangle_mem_of_pos (sphereCurve_pos u)
  have hnhds := planeTriangle_mem_nhds_sphereCurve u
  have hg : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (IdealRealization.planeFace sphereSide 0) (sphereCurve u) :=
    ((IdealRealization.contMDiffOn_planeFace (side := sphereSide) 0 _ hp).contMDiffAt
      hnhds).mdifferentiableAt (by simp)
  have hcd : DifferentiableAt ℝ sphereCurve u := contDiff_sphereCurve.differentiable (by simp) u
  have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2)
      (IdealRealization.planeFace sphereSide 0 ∘ sphereCurve) u = 0 := h0
  rw [mfderiv_comp u hg hcd.mdifferentiableAt] at hcomp
  have h1 : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (IdealRealization.planeFace sphereSide 0) (sphereCurve u)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) sphereCurve u (1 : ℝ)) = 0 :=
    DFunLike.congr_fun hcomp (1 : ℝ)
  rw [← mfderivWithin_of_mem_nhds hnhds] at h1
  obtain ⟨b, hb, -⟩ := IdealRealization.exists_basis_mfderivWithin_planeFace
    (side := sphereSide) 0 hp
  have hinj := injective_of_single_eq_basis
    (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
      (IdealRealization.planeFace sphereSide 0)
      (planeToTriangle ⁻¹' idealTriangle) (sphereCurve u) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap b hb
  have h2 := hinj (h1.trans (map_zero _).symm)
  rw [mfderiv_eq_fderiv] at h2
  exact deriv_sphereCurve_ne_zero u h2

/-- The points of the loop are interior points of the sphere with three punctures. -/
theorem isInteriorPoint_sphereLoop (u : ℝ) : (𝓡∂ 2).IsInteriorPoint (sphereLoop u) := by
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  intro h
  have h' : sphereLoop u ∈ (𝓡∂ 2).boundary (IdealRealization sphereSide) := h
  rw [sphereLoop_eq, IdealRealization.mk_mem_boundary_iff] at h'
  obtain ⟨j, hj, -⟩ := h'
  exact (sphereCurve_pos u (j + 2)).ne' hj

/-- The vertical band of half-height `1` over the loop, at the height `0`, is a band family. -/
theorem isBandFamily_sphereLoop :
    Skein.IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun _ : Fin 1 => Skein.verticalBand sphereLoop (fun _ => 0) 1) :=
  Skein.isBandFamily_verticalBand_fin_one one_pos contMDiff_sphereLoop contDiff_const
    periodic_sphereLoop (fun _ => rfl) mfderiv_sphereLoop_ne_zero
    (fun _ _ h => Or.inl (exists_int_of_sphereLoop_eq h)) isInteriorPoint_sphereLoop

/-- The knot with vertical framing over the loop of the sphere with three punctures: the stated
tangle without ends whose points are the points over the loop at the heights between `-1` and
`1`. -/
noncomputable def sphereKnot (L : Type*) :
    Skein.StatedTangle (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization sphereSide)) L :=
  Skein.linkTangle _ L isBandFamily_sphereLoop

/-- The knot over the loop of the sphere with three punctures is a knot with vertical framing
over this loop. -/
theorem isVerticalKnot_sphereKnot (L : Type*) : (sphereKnot L).IsVerticalKnot sphereLoop :=
  ⟨fun _ => 0, 1, Skein.isTangleParam_of_isBandFamily isBandFamily_sphereLoop _, rfl,
    fun _ => rfl⟩

/-! ### The holonomy along the loop -/

/-- Following the direction of the circle once around gives the matrix `-1`: the rotations about
the centre carry the starting point and its direction along the circle, and they end at the
conjugate of the rotation matrix of angle `π`. -/
theorem isTangentLift_sphereCircle : IsTangentLift sphereCircle (-1) := by
  have hg : ∀ t s : ℝ, (trans (1 / 2) * rot (Real.pi * t) * (trans (1 / 2))⁻¹) • sphereCircle s =
      sphereCircle (t + s) := by
    intro t s
    rw [sphereCircle, sphereCircle, mul_smul, mul_smul, inv_smul_smul, mul_add, rot_add,
      mul_smul]
  refine ⟨fun t => trans (1 / 2) * rot (Real.pi * t) * (trans (1 / 2))⁻¹,
    (continuous_const.mul (continuous_rot.comp (continuous_const.mul continuous_id))).mul
      continuous_const, by simp [rot_zero], by simp [rot_pi], fun t _ => ⟨?_, 1, one_pos, ?_⟩⟩
  · rw [hg, add_zero]
  · simp only [hg, Complex.ofReal_one, one_mul]
    exact deriv_comp_const_add (fun s => (sphereCircle s : ℂ)) t 0 |>.trans (by rw [add_zero])

/-- For the complete hyperbolic structure of the sphere with three punctures, the quotient of
the upper half-plane by the level two group, the canonical lift of the holonomy along the loop
is minus the identity matrix. -/
theorem isHolonomyLift_sphereLoop :
    IsHolonomyLift (sphereProj : ℍ → IdealRealization sphereSide) (id : ℍ → ℍ) sphereLoop (-1) :=
  ⟨isDevelopment_sphereProj, periodic_sphereLoop, sphereCircle, continuous_sphereCircle,
    sphereProj_sphereCircle, contDiff_sphereCircle, deriv_sphereCircle_ne_zero,
    isTangentLift_sphereCircle⟩

end Teichmuller

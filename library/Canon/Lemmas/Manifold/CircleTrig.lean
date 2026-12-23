/-
Trigonometric polynomials of degree two on the circle `ℝ / ℤ`: critical points, Hessian and
third derivative.
-/
import Canon.Lemmas.Manifold.CircleFunction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Trigonometric polynomials of degree two on the flat circle

The function `α cos θ + β sin θ + γ cos θ sin θ + δ cos² θ` of `θ = 2 π x` has period one in `x`
and induces a function `Manifold.FlatTorus.circleTrig α β γ δ` on the circle `ℝ / ℤ`.  Its
derivative is a function of the same kind, up to a constant, so that the critical points, the
Hessian in the preferred chart and the third derivative of the induced function are polynomials
in the sine `s` and the cosine `c` of the point:

* the differential is `2 π (β c - α s - 2 δ c s + 2 γ c² - γ)`,
* the Hessian is `4 π² (-α c - β s - 4 γ c s - 4 δ c² + 2 δ)`,
* the third derivative is `8 π³ (-β c + α s + 8 δ c s - 8 γ c² + 4 γ)`.

## Main definitions

* `Manifold.FlatTorus.trigPoly α β γ δ`: the function on the line.
* `Manifold.FlatTorus.sinCoord`, `Manifold.FlatTorus.cosCoord`: the sine and the cosine of a
  point of the circle.
* `Manifold.FlatTorus.circleTrig α β γ δ`: the function on the circle.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

namespace FlatTorus

/-- The trigonometric polynomial `α cos θ + β sin θ + γ cos θ sin θ + δ cos² θ` of degree two in
`θ = 2 π x`, a function of `x` of period one. -/
def trigPoly (α β γ δ x : ℝ) : ℝ :=
  α * Real.cos (2 * Real.pi * x) + β * Real.sin (2 * Real.pi * x) +
    γ * (Real.cos (2 * Real.pi * x) * Real.sin (2 * Real.pi * x)) +
    δ * Real.cos (2 * Real.pi * x) ^ 2

/-- The sine of a point of the circle `ℝ / ℤ`: the sine of `2 π` times its coordinate. -/
def sinCoord (q : FlatTorus 1) : ℝ := Real.sin (2 * Real.pi * coord q)

/-- The cosine of a point of the circle `ℝ / ℤ`: the cosine of `2 π` times its coordinate. -/
def cosCoord (q : FlatTorus 1) : ℝ := Real.cos (2 * Real.pi * coord q)

/-- The function on the circle `ℝ / ℤ` induced by the trigonometric polynomial
`α cos θ + β sin θ + γ cos θ sin θ + δ cos² θ`. -/
def circleTrig (α β γ δ : ℝ) : FlatTorus 1 → ℝ := ofReal (trigPoly α β γ δ)

variable (α β γ δ : ℝ)

/-- The function `cos (2 π x)` has period one. -/
theorem periodic_cos_two_pi_mul :
    Function.Periodic (fun x : ℝ => Real.cos (2 * Real.pi * x)) 1 := by
  intro x
  simp only [mul_add, mul_one, Real.cos_add_two_pi]

/-- The function `sin (2 π x)` has period one. -/
theorem periodic_sin_two_pi_mul :
    Function.Periodic (fun x : ℝ => Real.sin (2 * Real.pi * x)) 1 := by
  intro x
  simp only [mul_add, mul_one, Real.sin_add_two_pi]

/-- The trigonometric polynomial has period one. -/
theorem periodic_trigPoly : Function.Periodic (trigPoly α β γ δ) 1 := by
  intro x
  simp only [trigPoly, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The trigonometric polynomial is smooth. -/
theorem contDiff_trigPoly : ContDiff ℝ ∞ (trigPoly α β γ δ) := by
  unfold trigPoly
  fun_prop

/-- The derivative of a trigonometric polynomial of degree two is a trigonometric polynomial of
degree two minus a constant. -/
theorem hasDerivAt_trigPoly (x : ℝ) :
    HasDerivAt (trigPoly α β γ δ)
      (trigPoly (2 * Real.pi * β) (-(2 * Real.pi * α)) (-(4 * Real.pi * δ)) (4 * Real.pi * γ) x -
        2 * Real.pi * γ) x := by
  have hθ : HasDerivAt (fun x : ℝ => 2 * Real.pi * x) (2 * Real.pi) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
  have hC := hθ.cos
  have hS := hθ.sin
  have h := (((hC.const_mul α).add (hS.const_mul β)).add ((hC.mul hS).const_mul γ)).add
    ((hC.pow 2).const_mul δ)
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  refine h.congr_deriv ?_
  simp only [trigPoly]
  linear_combination (-(2 * Real.pi * γ)) * hsq

/-- The trigonometric polynomial is differentiable. -/
theorem differentiable_trigPoly : Differentiable ℝ (trigPoly α β γ δ) :=
  fun x => (hasDerivAt_trigPoly α β γ δ x).differentiableAt

/-- The derivative of the trigonometric polynomial. -/
theorem deriv_trigPoly :
    deriv (trigPoly α β γ δ) = fun x =>
      trigPoly (2 * Real.pi * β) (-(2 * Real.pi * α)) (-(4 * Real.pi * δ)) (4 * Real.pi * γ) x -
        2 * Real.pi * γ :=
  funext fun x => (hasDerivAt_trigPoly α β γ δ x).deriv

/-- The second derivative of the trigonometric polynomial. -/
theorem deriv_deriv_trigPoly :
    deriv (deriv (trigPoly α β γ δ)) = fun x =>
      trigPoly (-(4 * Real.pi ^ 2 * α)) (-(4 * Real.pi ^ 2 * β)) (-(16 * Real.pi ^ 2 * γ))
        (-(16 * Real.pi ^ 2 * δ)) x + 8 * Real.pi ^ 2 * δ := by
  rw [deriv_trigPoly]
  funext x
  rw [((hasDerivAt_trigPoly _ _ _ _ x).sub_const _).deriv]
  simp only [trigPoly]
  ring

/-- The derivative of the trigonometric polynomial is differentiable. -/
theorem differentiable_deriv_trigPoly : Differentiable ℝ (deriv (trigPoly α β γ δ)) := by
  rw [deriv_trigPoly]
  exact fun x => ((hasDerivAt_trigPoly _ _ _ _ x).sub_const _).differentiableAt

/-- The third derivative of the trigonometric polynomial. -/
theorem iteratedDeriv_three_trigPoly :
    iteratedDeriv 3 (trigPoly α β γ δ) = fun x =>
      trigPoly (-(8 * Real.pi ^ 3 * β)) (8 * Real.pi ^ 3 * α) (64 * Real.pi ^ 3 * δ)
        (-(64 * Real.pi ^ 3 * γ)) x + 32 * Real.pi ^ 3 * γ := by
  have h : iteratedDeriv 3 (trigPoly α β γ δ) = deriv (deriv (deriv (trigPoly α β γ δ))) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  rw [h, deriv_deriv_trigPoly]
  funext x
  rw [((hasDerivAt_trigPoly _ _ _ _ x).add_const _).deriv]
  simp only [trigPoly]
  ring

/-- The second derivative of the trigonometric polynomial, as an iterated derivative. -/
theorem iteratedDeriv_two_trigPoly :
    iteratedDeriv 2 (trigPoly α β γ δ) = deriv (deriv (trigPoly α β γ δ)) := by
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

/-- The squares of the sine and the cosine of a point of the circle add up to one. -/
theorem sinCoord_sq_add_cosCoord_sq (q : FlatTorus 1) : sinCoord q ^ 2 + cosCoord q ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

/-- The sine of the point represented by `x`. -/
theorem sinCoord_point (x : ℝ) : sinCoord (point x) = Real.sin (2 * Real.pi * x) :=
  apply_coord_point periodic_sin_two_pi_mul x

/-- The cosine of the point represented by `x`. -/
theorem cosCoord_point (x : ℝ) : cosCoord (point x) = Real.cos (2 * Real.pi * x) :=
  apply_coord_point periodic_cos_two_pi_mul x

/-- A point of the circle is determined by its sine and its cosine. -/
theorem eq_of_sinCoord_eq_of_cosCoord_eq {q q' : FlatTorus 1} (hs : sinCoord q = sinCoord q')
    (hc : cosCoord q = cosCoord q') : q = q' :=
  eq_of_sin_eq_of_cos_eq hs hc

/-- The sine of a point of the circle is a smooth function. -/
theorem contMDiff_sinCoord : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ sinCoord := by
  have h : sinCoord = ofReal (fun x : ℝ => Real.sin (2 * Real.pi * x)) :=
    funext fun q => (ofReal_eq periodic_sin_two_pi_mul q).symm
  rw [h]
  exact contMDiff_ofReal periodic_sin_two_pi_mul (by fun_prop)

/-- The cosine of a point of the circle is a smooth function. -/
theorem contMDiff_cosCoord : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ cosCoord := by
  have h : cosCoord = ofReal (fun x : ℝ => Real.cos (2 * Real.pi * x)) :=
    funext fun q => (ofReal_eq periodic_cos_two_pi_mul q).symm
  rw [h]
  exact contMDiff_ofReal periodic_cos_two_pi_mul (by fun_prop)

/-- The value of the function on the circle, in terms of the sine and the cosine of the
point. -/
theorem circleTrig_apply (q : FlatTorus 1) :
    circleTrig α β γ δ q =
      α * cosCoord q + β * sinCoord q + γ * (cosCoord q * sinCoord q) + δ * cosCoord q ^ 2 :=
  ofReal_eq (periodic_trigPoly α β γ δ) q

/-- The function on the circle is smooth. -/
theorem contMDiff_circleTrig : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (circleTrig α β γ δ) :=
  contMDiff_ofReal (periodic_trigPoly α β γ δ) (contDiff_trigPoly α β γ δ)

/-- A family of the functions on the circle whose coefficients are smooth functions of the
parameter is smooth on the product of the circle and the line. -/
theorem contMDiff_circleTrig_family {a b c d : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : FlatTorus 1 × ℝ => circleTrig (a p.2) (b p.2) (c p.2) (d p.2) p.1) := by
  have h : (fun p : FlatTorus 1 × ℝ => circleTrig (a p.2) (b p.2) (c p.2) (d p.2) p.1) =
      fun p : FlatTorus 1 × ℝ => a p.2 * cosCoord p.1 + b p.2 * sinCoord p.1 +
        c p.2 * (cosCoord p.1 * sinCoord p.1) + d p.2 * cosCoord p.1 ^ 2 :=
    funext fun p => circleTrig_apply _ _ _ _ p.1
  rw [h]
  have hC : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : FlatTorus 1 × ℝ => cosCoord p.1) :=
    contMDiff_cosCoord.comp contMDiff_fst
  have hS : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : FlatTorus 1 × ℝ => sinCoord p.1) :=
    contMDiff_sinCoord.comp contMDiff_fst
  have hp : ∀ {e : ℝ → ℝ}, ContDiff ℝ ∞ e →
      ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ (fun p : FlatTorus 1 × ℝ => e p.2) :=
    fun he => he.contMDiff.comp contMDiff_snd
  exact ((((hp ha).mul hC).add ((hp hb).mul hS)).add ((hp hc).mul (hC.mul hS))).add
    ((hp hd).mul (hC.pow 2))

/-- The derivative of the trigonometric polynomial at the coordinate of a point, in terms of the
sine and the cosine of the point. -/
theorem deriv_trigPoly_coord (q : FlatTorus 1) :
    deriv (trigPoly α β γ δ) (coord q) =
      2 * Real.pi * (β * cosCoord q - α * sinCoord q - 2 * δ * cosCoord q * sinCoord q +
        2 * γ * cosCoord q ^ 2 - γ) := by
  rw [deriv_trigPoly]
  simp only [trigPoly, sinCoord, cosCoord]
  ring

/-- The differential of the function on the circle, on a vector `v`. -/
theorem mfderiv_circleTrig_apply (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    @Eq ℝ (mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (circleTrig α β γ δ) q v)
      (2 * Real.pi * (β * cosCoord q - α * sinCoord q - 2 * δ * cosCoord q * sinCoord q +
        2 * γ * cosCoord q ^ 2 - γ) * v 0) := by
  rw [circleTrig, mfderiv_ofReal_apply (periodic_trigPoly α β γ δ)
    (differentiable_trigPoly α β γ δ), deriv_trigPoly_coord]

/-- The critical points of the function on the circle. -/
theorem isCriticalPoint_circleTrig_iff (q : FlatTorus 1) :
    IsCriticalPoint (𝓡 1) (circleTrig α β γ δ) q ↔
      β * cosCoord q - α * sinCoord q - 2 * δ * cosCoord q * sinCoord q +
        2 * γ * cosCoord q ^ 2 - γ = 0 := by
  rw [circleTrig, isCriticalPoint_ofReal_iff (periodic_trigPoly α β γ δ)
    (differentiable_trigPoly α β γ δ), deriv_trigPoly_coord, mul_eq_zero]
  exact ⟨fun h' => h'.resolve_left (by positivity), fun h' => Or.inr h'⟩

/-- The second derivative of the trigonometric polynomial at the coordinate of a point, in terms
of the sine and the cosine of the point. -/
theorem deriv_deriv_trigPoly_coord (q : FlatTorus 1) :
    deriv (deriv (trigPoly α β γ δ)) (coord q) =
      4 * Real.pi ^ 2 * (-α * cosCoord q - β * sinCoord q - 4 * γ * cosCoord q * sinCoord q -
        4 * δ * cosCoord q ^ 2 + 2 * δ) := by
  rw [deriv_deriv_trigPoly]
  simp only [trigPoly, sinCoord, cosCoord]
  ring

/-- The Hessian of the function on the circle in the preferred chart. -/
theorem chartHessianB_circleTrig (q : FlatTorus 1) (u v : EuclideanSpace ℝ (Fin 1)) :
    chartHessianB (𝓡 1) (circleTrig α β γ δ) q u v =
      4 * Real.pi ^ 2 * (-α * cosCoord q - β * sinCoord q - 4 * γ * cosCoord q * sinCoord q -
        4 * δ * cosCoord q ^ 2 + 2 * δ) * u 0 * v 0 := by
  rw [circleTrig, chartHessianB_ofReal (periodic_trigPoly α β γ δ)
    (differentiable_trigPoly α β γ δ) q (differentiable_deriv_trigPoly α β γ δ _),
    deriv_deriv_trigPoly_coord]

/-- The non-degenerate critical points of the function on the circle. -/
theorem isNondegenerateCriticalPointB_circleTrig_iff (q : FlatTorus 1) :
    IsNondegenerateCriticalPointB (𝓡 1) (circleTrig α β γ δ) q ↔
      β * cosCoord q - α * sinCoord q - 2 * δ * cosCoord q * sinCoord q +
          2 * γ * cosCoord q ^ 2 - γ = 0 ∧
        -α * cosCoord q - β * sinCoord q - 4 * γ * cosCoord q * sinCoord q -
          4 * δ * cosCoord q ^ 2 + 2 * δ ≠ 0 := by
  have h := isNondegenerateCriticalPointB_ofReal_iff (periodic_trigPoly α β γ δ)
    (differentiable_trigPoly α β γ δ) q (differentiable_deriv_trigPoly α β γ δ _)
  rw [← circleTrig, deriv_trigPoly_coord, deriv_deriv_trigPoly_coord] at h
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hpi2 : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  rw [h]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(mul_eq_zero.1 h1).resolve_left hpi, fun h0 => h2 (by rw [h0, mul_zero])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by rw [h1, mul_zero], mul_ne_zero hpi2 h2⟩

/-- The kernel of the Hessian of the function on the circle, at a point where the Hessian
vanishes, is the whole line, spanned by any non-zero vector. -/
theorem ker_chartHessianB_circleTrig (q : FlatTorus 1)
    (h0 : -α * cosCoord q - β * sinCoord q - 4 * γ * cosCoord q * sinCoord q -
      4 * δ * cosCoord q ^ 2 + 2 * δ = 0) {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0) :
    LinearMap.ker (chartHessianB (𝓡 1) (circleTrig α β γ δ) q :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) =
      Submodule.span ℝ {v} :=
  ker_chartHessianB_ofReal (periodic_trigPoly α β γ δ) (differentiable_trigPoly α β γ δ) q
    (differentiable_deriv_trigPoly α β γ δ _)
    (by rw [deriv_deriv_trigPoly_coord, h0, mul_zero]) hv

/-- If the kernel of the Hessian of the function on the circle contains a non-zero vector, the
Hessian vanishes. -/
theorem hessian_eq_zero_of_mem_ker_circleTrig (q : FlatTorus 1)
    {v : EuclideanSpace ℝ (Fin 1)} (hv : v ≠ 0)
    (hker : v ∈ LinearMap.ker (chartHessianB (𝓡 1) (circleTrig α β γ δ) q :
      EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) :
    -α * cosCoord q - β * sinCoord q - 4 * γ * cosCoord q * sinCoord q -
      4 * δ * cosCoord q ^ 2 + 2 * δ = 0 := by
  have h := deriv_deriv_eq_zero_of_mem_ker (periodic_trigPoly α β γ δ)
    (differentiable_trigPoly α β γ δ) q (differentiable_deriv_trigPoly α β γ δ _) hv hker
  rw [deriv_deriv_trigPoly_coord] at h
  exact (mul_eq_zero.1 h).resolve_left (by positivity)

/-- The third derivative of the function on the circle, in the preferred chart and along the
vector `v`. -/
theorem iteratedDeriv_three_chart_circleTrig (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    iteratedDeriv 3 (fun r : ℝ =>
      circleTrig α β γ δ ((extChartAt (𝓡 1) q).symm (extChartAt (𝓡 1) q q + r • v))) 0 =
      v 0 ^ 3 * (8 * Real.pi ^ 3 * (-β * cosCoord q + α * sinCoord q +
        8 * δ * cosCoord q * sinCoord q - 8 * γ * cosCoord q ^ 2 + 4 * γ)) := by
  rw [circleTrig, iteratedDeriv_chart_ofReal (periodic_trigPoly α β γ δ)
    ((contDiff_trigPoly α β γ δ).of_le (WithTop.coe_le_coe.2 le_top)) q v,
    iteratedDeriv_three_trigPoly]
  simp only [trigPoly, sinCoord, cosCoord]
  ring

/-- The second derivative of the function on the circle, in the preferred chart and along the
vector `v`. -/
theorem iteratedDeriv_two_chart_circleTrig (q : FlatTorus 1) (v : EuclideanSpace ℝ (Fin 1)) :
    iteratedDeriv 2 (fun r : ℝ =>
      circleTrig α β γ δ ((extChartAt (𝓡 1) q).symm (extChartAt (𝓡 1) q q + r • v))) 0 =
      v 0 ^ 2 * (4 * Real.pi ^ 2 * (-α * cosCoord q - β * sinCoord q -
        4 * γ * cosCoord q * sinCoord q - 4 * δ * cosCoord q ^ 2 + 2 * δ)) := by
  rw [circleTrig, iteratedDeriv_chart_ofReal (periodic_trigPoly α β γ δ)
    ((contDiff_trigPoly α β γ δ).of_le (WithTop.coe_le_coe.2 le_top)) q v,
    iteratedDeriv_two_trigPoly, deriv_deriv_trigPoly_coord]

end FlatTorus

end Manifold

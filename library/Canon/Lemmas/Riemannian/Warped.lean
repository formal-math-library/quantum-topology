/-
The warped metrics dr² + f(r)² dμ² + h(r)² dλ² on three-space: derivatives, inverse, and the
closed forms of their Christoffel symbols and curvature.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Tactic

/-!
# Warped metrics on three-space

On `ℝ³` with coordinates `(r, μ, λ)` and for two functions `f`, `h` of `r`, the symmetric bilinear
forms `dr² + f(r)² dμ² + h(r)² dλ²` are the metrics of Purcell, Lemma 13.8. With
`f = h = exp` this is hyperbolic space in horospherical coordinates. This file computes with
them, without reference to any definition of curvature:

* `Riemannian.warpedMetric f h`: the metric, a function from `ℝ³` to bilinear forms;
* `Riemannian.fderiv_warpedMetric_apply`, `Riemannian.inverse_warpedMetric`: its derivative
  and its inverse;
* `Riemannian.inverse_warpedMetric_koszul`: the index-raised Koszul combination of its
  derivatives is `Riemannian.warpedChristoffel`;
* `Riemannian.warpedMetric_curvature_of_eventuallyEq`: the value of the curvature expression
  `g(∂_u Γ(v, w) − ∂_v Γ(u, w) + Γ(u, Γ(v, w)) − Γ(v, Γ(u, w)), t)` for any `Γ` equal to
  `Riemannian.warpedChristoffel` near the point;
* `Riemannian.warpedMetric_gram`, `Riemannian.warpedMetric_gram_pos`: the Gram determinant of
  two vectors.

The last sections concern smooth Riemannian metrics of Mathlib on a manifold, again without
reference to the definitions of this library:

* `Riemannian.tendsto_riemannianEDist_of_tendsto`, `Riemannian.tendsto_of_tendsto_riemannianEDist`:
  convergence for the Riemannian distance and convergence in the topology of the manifold;
* `Riemannian.riemannianEDist_eq_sqrt`: the Riemannian distance is computed with the norms
  `√(g(v, v))`;
* `Riemannian.flatMetric`, `Riemannian.expMetric`, `Riemannian.hyperbolicMetric`: the inner
  product of an inner product space, the metric `e^{-2x} dx²` on the line and the metric
  `dr² + e^{2r} (dμ² + dλ²)` on three-space as smooth Riemannian metrics;
* `Riemannian.cauchy_natCast_expMetric`: the integers form a Cauchy sequence for `e^{-2x} dx²`.
-/

open scoped Topology

namespace Riemannian

/-- Euclidean 3-space, the coordinate space of the examples. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The `i`-th coordinate as a continuous linear form on `ℝ³`. -/
noncomputable def coord (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-- The `i`-th coordinate form evaluates a vector to its `i`-th coordinate. -/
@[simp] theorem coord_apply (i : Fin 3) (u : E3) : coord i u = u i := rfl

/-- The bilinear form `(u, v) ↦ u i * v j` on `ℝ³`. -/
noncomputable def coordForm (i j : Fin 3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  (coord i).smulRight (coord j)

/-- The value of the bilinear form `coordForm i j` on two vectors. -/
@[simp] theorem coordForm_apply (i j : Fin 3) (u v : E3) : coordForm i j u v = u i * v j := by
  simp [coordForm]

/-- The warped metric `dr² + f(r)² dμ² + h(r)² dλ²` on `ℝ³` in the coordinates `(r, μ, λ)`. -/
noncomputable def warpedMetric (f h : ℝ → ℝ) (y : E3) : E3 →L[ℝ] E3 →L[ℝ] ℝ :=
  coordForm 0 0 + f (y 0) ^ 2 • coordForm 1 1 + h (y 0) ^ 2 • coordForm 2 2

/-- The warped metric in coordinates: `u₀ v₀ + f(r)² u₁ v₁ + h(r)² u₂ v₂`. -/
theorem warpedMetric_apply (f h : ℝ → ℝ) (y u v : E3) :
    warpedMetric f h y u v = u 0 * v 0 + f (y 0) ^ 2 * (u 1 * v 1) + h (y 0) ^ 2 * (u 2 * v 2) := by
  simp [warpedMetric]

/-- The derivative of `z ↦ c z • B` for a fixed vector `B`. -/
theorem hasFDerivAt_smul_const' {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : E3 → ℝ} {c' : E3 →L[ℝ] ℝ} {y : E3} (hc : HasFDerivAt c c' y) (B : G) :
    HasFDerivAt (fun z => c z • B) (c'.smulRight B) y :=
  hc.smul_const B

/-- The derivative of the warped metric as a function of the point: only the `r`-direction
contributes, with `2 f f'` and `2 h h'` on the two warped coordinates. -/
theorem hasFDerivAt_warpedMetric {f h : ℝ → ℝ} {f' h' : ℝ} {y : E3}
    (hf : HasDerivAt f f' (y 0)) (hh : HasDerivAt h h' (y 0)) :
    HasFDerivAt (warpedMetric f h)
      ((coord 0).smulRight
        ((2 * f (y 0) * f') • coordForm 1 1 + (2 * h (y 0) * h') • coordForm 2 2)) y := by
  have hp : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have h1 : HasFDerivAt (fun z : E3 => f (z 0) ^ 2) ((2 * f (y 0) * f') • coord 0) y := by
    refine ((hf.pow 2).comp_hasFDerivAt y hp).congr_fderiv ?_
    ext u
    simp
  have h2 : HasFDerivAt (fun z : E3 => h (z 0) ^ 2) ((2 * h (y 0) * h') • coord 0) y := by
    refine ((hh.pow 2).comp_hasFDerivAt y hp).congr_fderiv ?_
    ext u
    simp
  refine (((hasFDerivAt_const (coordForm 0 0) y).add
    (hasFDerivAt_smul_const' h1 (coordForm 1 1))).add
    (hasFDerivAt_smul_const' h2 (coordForm 2 2))).congr_fderiv ?_
  ext u v w
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, coordForm_apply,
    coord_apply, smul_eq_mul, zero_add]
  ring

/-- The derivative of the warped metric in the direction `w`, evaluated on two vectors. -/
theorem fderiv_warpedMetric_apply {f h : ℝ → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0)) (w u v : E3) :
    fderiv ℝ (warpedMetric f h) y w u v =
      w 0 * (2 * f (y 0) * deriv f (y 0) * (u 1 * v 1)
        + 2 * h (y 0) * deriv h (y 0) * (u 2 * v 2)) := by
  rw [(hasFDerivAt_warpedMetric hf.hasDerivAt hh.hasDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, coordForm_apply,
    coord_apply, smul_eq_mul]

/-- The vector of `ℝ³` with the given coordinates. -/
theorem e3_eq (v : E3) :
    v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + v 1 • EuclideanSpace.single 1 1
      + v 2 • EuclideanSpace.single 2 1 := by
  ext i
  fin_cases i <;> simp

/-- The inverse of the warped metric at a point where `f` and `h` do not vanish: the linear form
`φ` goes to the vector `(φ e₀, φ e₁ / f², φ e₂ / h²)`. -/
noncomputable def warpedInverse (f h : ℝ → ℝ) (y : E3) : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    + (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).smulRight
      ((f (y 0) ^ 2)⁻¹ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    + (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).smulRight
      ((h (y 0) ^ 2)⁻¹ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The inverse of the warped metric sends a linear form to the vector whose coordinates are
its values on the basis vectors divided by `1`, `f(r)²` and `h(r)²`. -/
theorem warpedInverse_apply (f h : ℝ → ℝ) (y : E3) (φ : E3 →L[ℝ] ℝ) :
    warpedInverse f h y φ = !₂[φ (EuclideanSpace.single 0 1),
      φ (EuclideanSpace.single 1 1) / f (y 0) ^ 2,
      φ (EuclideanSpace.single 2 1) / h (y 0) ^ 2] := by
  ext i
  fin_cases i <;> simp [warpedInverse, div_eq_mul_inv]

/-- Where `f` and `h` do not vanish, the inverse of the warped metric, as a map from vectors to
linear forms, is `warpedInverse`. -/
theorem inverse_warpedMetric {f h : ℝ → ℝ} {y : E3} (hf : f (y 0) ≠ 0) (hh : h (y 0) ≠ 0) :
    ContinuousLinearMap.inverse (warpedMetric f h y) = warpedInverse f h y := by
  apply ContinuousLinearMap.inverse_eq
  · refine ContinuousLinearMap.ext fun φ => ContinuousLinearMap.ext fun v => ?_
    have hv := congrArg φ (e3_eq v)
    simp only [map_add, map_smul, smul_eq_mul] at hv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, warpedMetric_apply,
      warpedInverse_apply]
    rw [hv]
    simp
    field_simp
  · refine ContinuousLinearMap.ext fun u => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, warpedInverse_apply,
      warpedMetric_apply]
    ext i
    fin_cases i <;> simp <;> field_simp

/-- The Christoffel symbols of the warped metric `dr² + f(r)² dμ² + h(r)² dλ²`, in closed form. -/
noncomputable def warpedChristoffel (f h : ℝ → ℝ) (y u v : E3) : E3 :=
  !₂[-(f (y 0) * deriv f (y 0) * (u 1 * v 1) + h (y 0) * deriv h (y 0) * (u 2 * v 2)),
    deriv f (y 0) / f (y 0) * (u 0 * v 1 + u 1 * v 0),
    deriv h (y 0) / h (y 0) * (u 0 * v 2 + u 2 * v 0)]

/-- Raising the index of the Koszul combination of derivatives of the warped metric, with an
arbitrary coefficient `c` in the place of `1 / 2`. -/
theorem inverse_warpedMetric_koszul {f h : ℝ → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (c : ℝ) (u v : E3) :
    ContinuousLinearMap.inverse (warpedMetric f h y)
      (c • (fderiv ℝ (warpedMetric f h) y u v + fderiv ℝ (warpedMetric f h) y v u
        - ((fderiv ℝ (warpedMetric f h) y).flip u).flip v)) =
      (2 * c) • warpedChristoffel f h y u v := by
  rw [inverse_warpedMetric hf0 hh0, warpedInverse_apply]
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.flip_apply,
    fderiv_warpedMetric_apply hf hh, warpedChristoffel]
  ext i
  fin_cases i <;> simp <;> field_simp

/-- The derivative of the Christoffel symbols of the warped metric, in closed form. -/
noncomputable def warpedChristoffelDeriv (f h : ℝ → ℝ) (y v w : E3) : E3 :=
  !₂[-((deriv f (y 0) ^ 2 + f (y 0) * deriv (deriv f) (y 0)) * (v 1 * w 1)
      + (deriv h (y 0) ^ 2 + h (y 0) * deriv (deriv h) (y 0)) * (v 2 * w 2)),
    (deriv (deriv f) (y 0) * f (y 0) - deriv f (y 0) ^ 2) / f (y 0) ^ 2 * (v 0 * w 1 + v 1 * w 0),
    (deriv (deriv h) (y 0) * h (y 0) - deriv h (y 0) ^ 2) / h (y 0) ^ 2 * (v 0 * w 2 + v 2 * w 0)]

/-- The derivative of the Christoffel symbols of the warped metric as a function of the point:
only the `r`-direction contributes. -/
theorem hasFDerivAt_warpedChristoffel {f h : ℝ → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf2 : DifferentiableAt ℝ (deriv f) (y 0)) (hh2 : DifferentiableAt ℝ (deriv h) (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (v w : E3) :
    HasFDerivAt (fun z => warpedChristoffel f h z v w)
      ((coord 0).smulRight (warpedChristoffelDeriv f h y v w)) y := by
  have hp : HasFDerivAt (fun z : E3 => z 0) (coord 0) y := (coord 0).hasFDerivAt
  have ha : ∀ {k : ℝ → ℝ}, DifferentiableAt ℝ k (y 0) → DifferentiableAt ℝ (deriv k) (y 0) →
      HasDerivAt (fun r => k r * deriv k r)
        (deriv k (y 0) ^ 2 + k (y 0) * deriv (deriv k) (y 0)) (y 0) := by
    intro k hk hk2
    refine (hk.hasDerivAt.mul hk2.hasDerivAt).congr_deriv ?_
    ring
  have hb : ∀ {k : ℝ → ℝ}, DifferentiableAt ℝ k (y 0) → DifferentiableAt ℝ (deriv k) (y 0) →
      k (y 0) ≠ 0 → HasDerivAt (fun r => deriv k r / k r)
        ((deriv (deriv k) (y 0) * k (y 0) - deriv k (y 0) ^ 2) / k (y 0) ^ 2) (y 0) := by
    intro k hk hk2 hk0
    refine (hk2.hasDerivAt.div hk.hasDerivAt hk0).congr_deriv ?_
    ring
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · have h0 := ((((ha hf hf2).mul_const (v 1 * w 1)).add
      ((ha hh hh2).mul_const (v 2 * w 2))).neg).comp_hasFDerivAt y hp
    refine (h0.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · ext t
      simp [warpedChristoffelDeriv]
      ring
    · simp [warpedChristoffel]
  · have h0 := ((hb hf hf2 hf0).mul_const (v 0 * w 1 + v 1 * w 0)).comp_hasFDerivAt y hp
    refine (h0.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · ext t
      simp [warpedChristoffelDeriv]
      ring
    · simp [warpedChristoffel]
  · have h0 := ((hb hh hh2 hh0).mul_const (v 0 * w 2 + v 2 * w 0)).comp_hasFDerivAt y hp
    refine (h0.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    · ext t
      simp [warpedChristoffelDeriv]
      ring
    · simp [warpedChristoffel]

/-- The derivative of any field of symbols `Γ` that agrees near `y` with the closed form
`warpedChristoffel`. -/
theorem fderiv_of_eventuallyEq_warpedChristoffel {f h : ℝ → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf2 : DifferentiableAt ℝ (deriv f) (y 0)) (hh2 : DifferentiableAt ℝ (deriv h) (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) {Γ : E3 → E3 → E3 → E3}
    (hΓ : ∀ᶠ z in 𝓝 y, ∀ v w, Γ z v w = warpedChristoffel f h z v w) (a b : E3) :
    fderiv ℝ (fun z => Γ z a b) y = (coord 0).smulRight (warpedChristoffelDeriv f h y a b) :=
  (Filter.EventuallyEq.fderiv_eq (hΓ.mono fun _ hz => hz a b)).trans
    (hasFDerivAt_warpedChristoffel hf hh hf2 hh2 hf0 hh0 a b).fderiv

/-- The curvature tensor of the warped metric, for any field of symbols `Γ` that agrees near `y`
with the closed form `warpedChristoffel`: the number
`g(∂_u Γ(v, w) − ∂_v Γ(u, w) + Γ(u, Γ(v, w)) − Γ(v, Γ(u, w)), t)`. -/
theorem warpedMetric_curvature_of_eventuallyEq {f h : ℝ → ℝ} {y : E3}
    (hf : DifferentiableAt ℝ f (y 0)) (hh : DifferentiableAt ℝ h (y 0))
    (hf2 : DifferentiableAt ℝ (deriv f) (y 0)) (hh2 : DifferentiableAt ℝ (deriv h) (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) {Γ : E3 → E3 → E3 → E3}
    (hΓ : ∀ᶠ z in 𝓝 y, ∀ v w, Γ z v w = warpedChristoffel f h z v w) (u v w t : E3) :
    warpedMetric f h y
        (fderiv ℝ (fun z => Γ z v w) y u - fderiv ℝ (fun z => Γ z u w) y v
          + Γ y u (Γ y v w) - Γ y v (Γ y u w)) t =
      -(deriv (deriv f) (y 0) * f (y 0) * ((u 0 * v 1 - u 1 * v 0) * (t 0 * w 1 - t 1 * w 0))
        + deriv (deriv h) (y 0) * h (y 0) * ((u 0 * v 2 - u 2 * v 0) * (t 0 * w 2 - t 2 * w 0))
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0)
          * ((u 1 * v 2 - u 2 * v 1) * (t 1 * w 2 - t 2 * w 1))) := by
  have e := fderiv_of_eventuallyEq_warpedChristoffel hf hh hf2 hh2 hf0 hh0 hΓ
  have e0 : ∀ a b : E3, Γ y a b = warpedChristoffel f h y a b := hΓ.self_of_nhds
  rw [e, e, e0, e0, e0, e0, warpedMetric_apply]
  simp [warpedChristoffel, warpedChristoffelDeriv]
  field_simp
  ring

/-- The Gram determinant of two vectors for the warped metric, as a sum of three squares of
`2 × 2` minors with the weights `f²`, `h²` and `f² h²`. -/
theorem warpedMetric_gram (f h : ℝ → ℝ) (y u v : E3) :
    warpedMetric f h y u u * warpedMetric f h y v v - warpedMetric f h y u v ^ 2 =
      f (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 + h (y 0) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2
        + f (y 0) ^ 2 * h (y 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2 := by
  simp only [warpedMetric_apply]
  ring

/-- Two linearly independent vectors of `ℝ³` have a nonzero `2 × 2` minor. -/
theorem exists_minor_ne_zero {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    u 0 * v 1 - u 1 * v 0 ≠ 0 ∨ u 0 * v 2 - u 2 * v 0 ≠ 0 ∨ u 1 * v 2 - u 2 * v 1 ≠ 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hA, hB, hC⟩ := hcon
  rw [LinearIndependent.pair_iff] at huv
  have h1 : ∀ i : Fin 3, v i = 0 := by
    intro i
    refine (huv (v i) (-(u i)) ?_).1
    ext j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have h2 := (huv 0 1 (by ext j; simp [h1 j])).2
  exact one_ne_zero h2

/-- The Gram determinant of two linearly independent vectors for the warped metric is positive
where `f` and `h` do not vanish. -/
theorem warpedMetric_gram_pos {f h : ℝ → ℝ} {y : E3} (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0)
    {u v : E3} (huv : LinearIndependent ℝ ![u, v]) :
    0 < f (y 0) ^ 2 * (u 0 * v 1 - u 1 * v 0) ^ 2 + h (y 0) ^ 2 * (u 0 * v 2 - u 2 * v 0) ^ 2
        + f (y 0) ^ 2 * h (y 0) ^ 2 * (u 1 * v 2 - u 2 * v 1) ^ 2 := by
  have hF : 0 < f (y 0) ^ 2 := by positivity
  have hH : 0 < h (y 0) ^ 2 := by positivity
  have hA := sq_nonneg (u 0 * v 1 - u 1 * v 0)
  have hB := sq_nonneg (u 0 * v 2 - u 2 * v 0)
  have hC := sq_nonneg (u 1 * v 2 - u 2 * v 1)
  rcases exists_minor_ne_zero huv with h0 | h0 | h0
  · have := mul_pos hF (lt_of_le_of_ne hA (Ne.symm (pow_ne_zero 2 h0)))
    have := mul_nonneg hH.le hB
    have := mul_nonneg (mul_pos hF hH).le hC
    linarith
  · have := mul_pos hH (lt_of_le_of_ne hB (Ne.symm (pow_ne_zero 2 h0)))
    have := mul_nonneg hF.le hA
    have := mul_nonneg (mul_pos hF hH).le hC
    linarith
  · have := mul_pos (mul_pos hF hH) (lt_of_le_of_ne hC (Ne.symm (pow_ne_zero 2 h0)))
    have := mul_nonneg hF.le hA
    have := mul_nonneg hH.le hB
    linarith

/-- Near a point where `f` and `h` are twice continuously differentiable and do not vanish, they
are differentiable and do not vanish. -/
theorem eventually_differentiableAt_and_ne {f h : ℝ → ℝ} {y : E3}
    (hf : ContDiffAt ℝ 2 f (y 0)) (hh : ContDiffAt ℝ 2 h (y 0))
    (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) :
    ∀ᶠ z : E3 in 𝓝 y, DifferentiableAt ℝ f (z 0) ∧ DifferentiableAt ℝ h (z 0) ∧
      f (z 0) ≠ 0 ∧ h (z 0) ≠ 0 := by
  have hc : ContinuousAt (fun z : E3 => z 0) y := (coord 0).continuous.continuousAt
  have h1 : ∀ᶠ r in 𝓝 (y 0), DifferentiableAt ℝ f r ∧ DifferentiableAt ℝ h r ∧
      f r ≠ 0 ∧ h r ≠ 0 := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp),
      hf.continuousAt.eventually_ne hf0, hh.continuousAt.eventually_ne hh0] with r a b c d
    exact ⟨a.differentiableAt (by simp), b.differentiableAt (by simp), c, d⟩
  exact hc.eventually h1

/-- The derivative of a function that is twice continuously differentiable at a point is
differentiable at that point. -/
theorem differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    DifferentiableAt ℝ (deriv f) r :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)

/-! ### Smooth Riemannian metrics and their distance -/

section Distance

open scoped Manifold ENNReal ContDiff
open Bundle Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A monotone property of extended reals holds at all positive ones when it holds at the
positive reals. -/
theorem forall_ofReal_iff {P : ℝ≥0∞ → Prop} (hP : ∀ a b, a ≤ b → P a → P b) :
    (∀ ε : ℝ, 0 < ε → P (ENNReal.ofReal ε)) ↔ ∀ r : ℝ≥0∞, 0 < r → P r := by
  constructor
  · intro h r hr
    rcases eq_or_ne r ⊤ with rfl | hr'
    · exact hP _ _ le_top (h 1 one_pos)
    · have := h r.toReal (ENNReal.toReal_pos hr.ne' hr')
      rwa [ENNReal.ofReal_toReal hr'] at this
  · intro h ε hε
    exact h _ (ENNReal.ofReal_pos.2 hε)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))

/-- A smooth Riemannian metric is determined by its inner products. -/
theorem ContMDiffRiemannianMetric.ext_inner
    {g g' : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)}
    (h : ∀ x v w, g.inner x v w = g'.inner x v w) : g = g' := by
  cases g with
  | mk i s p b c =>
    cases g' with
    | mk i' s' p' b' c' =>
      have : i = i' := by
        funext x
        ext v w
        exact h x v w
      subst this
      rfl

/-- The inner products of a smooth Riemannian metric depend continuously on the point. -/
theorem isContinuousRiemannianBundle :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  exact ⟨⟨g.inner, g.contMDiff.continuous, fun b v w => rfl⟩⟩

/-- A sequence that converges in the topology of the manifold converges for the Riemannian
distance. -/
theorem tendsto_riemannianEDist_of_tendsto {u : ℕ → M} {x : M} (hx : Tendsto u atTop (𝓝 x)) :
    letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N,
      Manifold.riemannianEDist 𝓘(ℝ, E) (u m) x < ENNReal.ofReal ε := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  intro ε hε
  have h1 := hx.eventually
    (eventually_riemannianEDist_lt 𝓘(ℝ, E) x (ENNReal.ofReal_pos.2 hε))
  obtain ⟨N, hN⟩ := eventually_atTop.1 h1
  exact ⟨N, fun m hm => by rw [Manifold.riemannianEDist_comm]; exact hN m hm⟩

/-- On a regular manifold a sequence that converges for the Riemannian distance converges in
the topology of the manifold. -/
theorem tendsto_of_tendsto_riemannianEDist [RegularSpace M] {u : ℕ → M} {x : M}
    (hx : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N,
        Manifold.riemannianEDist 𝓘(ℝ, E) (u m) x < ENNReal.ofReal ε) :
    Tendsto u atTop (𝓝 x) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  intro s hs
  obtain ⟨c, hc, hcs⟩ := setOfPred_riemannianEDist_lt_subset_nhds' 𝓘(ℝ, E) hs
  obtain ⟨N, hN⟩ := (forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N,
    Manifold.riemannianEDist 𝓘(ℝ, E) (u m) x < r)
    (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm => (hN m hm).trans_le hab⟩)).1 hx c hc
  refine mem_map.2 (mem_atTop_sets.2 ⟨N, fun m hm => hcs ?_⟩)
  change Manifold.riemannianEDist 𝓘(ℝ, E) x (u m) < c
  rw [Manifold.riemannianEDist_comm]
  exact hN m hm

/-- On a compact Hausdorff manifold every sequence that is a Cauchy sequence for the Riemannian
distance converges. -/
theorem exists_tendsto_of_compactSpace [T2Space M] [CompactSpace M] {u : ℕ → M}
    (hu : letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
        Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < ENNReal.ofReal ε) :
    ∃ x, Tendsto u atTop (𝓝 x) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
    isContinuousRiemannianBundle g
  let _ : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric 𝓘(ℝ, E) M
  have hu' := (forall_ofReal_iff (P := fun r => ∃ N, ∀ m ≥ N, ∀ k ≥ N,
    Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < r)
    (fun a b hab ⟨N, hN⟩ => ⟨N, fun m hm k hk => (hN m hm k hk).trans_le hab⟩)).1 hu
  exact cauchySeq_tendsto_of_complete (EMetric.cauchySeq_iff.2 hu')

/-- The Riemannian distance of a smooth Riemannian metric `g` is computed with the extended
norms `√(g(v, v))` on the tangent spaces. -/
theorem riemannianEDist_eq_sqrt (x y : M) :
    (letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) :=
        ⟨g.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) x y) =
    (letI : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
        fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g.inner x v v))⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) x y) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hinst : (fun x : M => (inferInstance : ENorm (TangentSpace 𝓘(ℝ, E) x))) =
      fun x : M => (⟨fun v => ENNReal.ofReal (Real.sqrt (g.inner x v v))⟩ :
        ENorm (TangentSpace 𝓘(ℝ, E) x)) := by
    funext x
    have : ∀ a b : ENorm (TangentSpace 𝓘(ℝ, E) x), a.enorm = b.enorm → a = b := by
      rintro ⟨a⟩ ⟨b⟩ h
      cases h
      rfl
    refine this _ _ (funext fun v => ?_)
    change ‖v‖ₑ = _
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  change @Manifold.riemannianEDist _ _ _ _ _ 𝓘(ℝ, E) M _ _
    (fun x : M => (inferInstance : ENorm (TangentSpace 𝓘(ℝ, E) x))) x y = _
  rw [hinst]

section Custom

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  (g : (x : M) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)

/-- The extended norms `‖v‖ = √(g(v, v))` on the tangent spaces are homogeneous. -/
theorem enormSMulClass_sqrt (x : M) :
    letI : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
      fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩
    ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := by
  let _ : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
    fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩
  refine ⟨fun c v => ?_⟩
  change ENNReal.ofReal (Real.sqrt (g x (c • v) (c • v))) =
    ‖c‖ₑ * ENNReal.ofReal (Real.sqrt (g x v v))
  have h1 : g x (c • v) (c • v) = c ^ 2 * g x v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [h1, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ENNReal.ofReal_mul (abs_nonneg c),
    Real.enorm_eq_ofReal_abs]

/-- The Riemannian distance of the end points of a `C¹` path is at most its length. -/
theorem riemannianEDist_le_lintegral {γ : ℝ → M} {a b : ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 γ (Set.Icc a b)) (hab : a ≤ b) :
    letI : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
      fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩
    Manifold.riemannianEDist 𝓘(ℝ, E) (γ a) (γ b) ≤
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (Real.sqrt
        (g (γ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t 1))) := by
  let _ : ∀ x : M, ENorm (TangentSpace 𝓘(ℝ, E) x) :=
    fun x => ⟨fun v => ENNReal.ofReal (Real.sqrt (g x v v))⟩
  have : ∀ x : M, ENormSMulClass ℝ (TangentSpace 𝓘(ℝ, E) x) := enormSMulClass_sqrt g
  refine (Manifold.riemannianEDist_le_pathELength hγ rfl rfl hab).trans_eq ?_
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  rfl

end Custom

end Distance

/-! ### Examples of smooth Riemannian metrics -/

section Metrics

open scoped Manifold ENNReal ContDiff
open Bundle Filter

/-- The inner product of an inner product space as a smooth Riemannian metric on it. -/
noncomputable def flatMetric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F (fun x : F => TangentSpace 𝓘(ℝ, F) x) where
  inner := (riemannianMetricVectorSpace F).inner
  symm := (riemannianMetricVectorSpace F).symm
  pos := (riemannianMetricVectorSpace F).pos
  isVonNBounded := (riemannianMetricVectorSpace F).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top

/-- A smooth function times a constant vector is smooth. -/
theorem contDiff_smul_const {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {c : V → ℝ} (hc : ContDiff ℝ ∞ c) (B : G) :
    ContDiff ℝ ∞ fun z => c z • B :=
  hc.smul contDiff_const

/-- The form `e^{-2x} dx²` on the line is smooth in `x`. -/
theorem contDiff_exp_smul_mul :
    ContDiff ℝ ∞ fun x : ℝ => Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ :=
  contDiff_smul_const ((contDiff_const.mul contDiff_id).exp) _

set_option backward.isDefEq.respectTransparency false in
/-- The metric `e^{-2x} dx²` on the line as a smooth Riemannian metric. -/
noncomputable def expMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) where
  inner x := Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ
  symm x v w := by
    have h : ∀ a b : ℝ, (Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ) a b =
        (Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ) b a := fun a b => by
      simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
      ring
    exact h v w
  pos x v hv := by
    have h : ∀ a : ℝ, a ≠ 0 → 0 < (Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ) a a :=
      fun a ha => by
        simp only [smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul]
        exact mul_pos (Real.exp_pos _) (mul_self_pos.2 ha)
    exact h v hv
  isVonNBounded x := by
    have h : Bornology.IsVonNBounded ℝ
        {a : ℝ | (Real.exp (-2 * x) • ContinuousLinearMap.mul ℝ ℝ) a a < 1} := by
      refine (NormedSpace.isVonNBounded_ball ℝ ℝ (Real.exp x)).subset fun a ha => ?_
      rw [Set.mem_ofPred_eq] at ha
      simp only [smul_apply, ContinuousLinearMap.mul_apply',
        smul_eq_mul] at ha
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      have h1 : a * a < Real.exp x * Real.exp x := by
        have h2 : Real.exp (-2 * x) * (Real.exp x * Real.exp x) = 1 := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
          exact Real.exp_zero
        by_contra hcon
        push Not at hcon
        have := mul_le_mul_of_nonneg_left hcon (Real.exp_pos (-2 * x)).le
        rw [h2] at this
        linarith
      exact abs_lt.2 (abs_lt_of_sq_lt_sq' (by rw [sq, sq]; exact h1) (Real.exp_pos x).le)
    exact h
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contDiff_exp_smul_mul.contDiffAt.contMDiffAt (x := x)
    ext
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- For the metric `e^{-2x} dx²` two points `a ≤ b` of the line are at distance at most
`e^{1-a}`: the segment between them has length `e^{-a} - e^{-b}`. -/
theorem riemannianEDist_expMetric_le {a b : ℝ} (hab : a ≤ b) :
    (letI : RiemannianBundle (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
        ⟨expMetric.toRiemannianMetric⟩
    Manifold.riemannianEDist 𝓘(ℝ, ℝ) a b) ≤ ENNReal.ofReal (Real.exp (1 - a)) := by
  rw [riemannianEDist_eq_sqrt expMetric a b]
  have hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) 1 (fun t : ℝ => t) (Set.Icc a b) := contMDiffOn_id
  refine (riemannianEDist_le_lintegral (M := ℝ) expMetric.inner hγ hab).trans ?_
  have h1 : ∀ t : ℝ, ENNReal.ofReal (Real.sqrt (expMetric.inner t
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) t 1)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) t 1))) =
      ENNReal.ofReal (Real.exp (-t)) := by
    intro t
    have : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t) t 1 = (1 : ℝ) := by
      rw [show (fun t : ℝ => t) = id from rfl, mfderiv_id]
      rfl
    rw [this]
    have : expMetric.inner t (1 : ℝ) (1 : ℝ) = Real.exp (-t) ^ 2 := by
      change (Real.exp (-2 * t) • ContinuousLinearMap.mul ℝ ℝ) 1 1 = _
      simp only [smul_apply, ContinuousLinearMap.mul_apply', mul_one, smul_eq_mul]
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [this, Real.sqrt_sq (Real.exp_pos _).le]
  refine (le_of_eq (MeasureTheory.lintegral_congr fun t => h1 t)).trans ?_
  calc ∫⁻ t in Set.Icc a b, ENNReal.ofReal (Real.exp (-t))
      ≤ ∫⁻ t in Set.Ioi (a - 1), ENNReal.ofReal (Real.exp (-t)) :=
        MeasureTheory.lintegral_mono_set fun t ht => lt_of_lt_of_le (by linarith) ht.1
    _ = ENNReal.ofReal (∫ t in Set.Ioi (a - 1), Real.exp (-t)) :=
        (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi _)
          (Filter.Eventually.of_forall fun t => (Real.exp_pos _).le)).symm
    _ = ENNReal.ofReal (Real.exp (1 - a)) := by
        rw [integral_exp_neg_Ioi]
        ring_nf

/-- The sequence `0, 1, 2, …` is a Cauchy sequence for the Riemannian distance of the metric
`e^{-2x} dx²` on the line. -/
theorem cauchy_natCast_expMetric :
    letI : RiemannianBundle (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
      ⟨expMetric.toRiemannianMetric⟩
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      Manifold.riemannianEDist 𝓘(ℝ, ℝ) ((m : ℕ) : ℝ) ((k : ℕ) : ℝ) < ENNReal.ofReal ε := by
  let _ : RiemannianBundle (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
    ⟨expMetric.toRiemannianMetric⟩
  intro ε hε
  have hlim : Filter.Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (1 - (n : ℝ))))
      Filter.atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_const_nhds.add_atBot
      (Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  have hmono : ∀ m : ℕ, N ≤ m →
      ENNReal.ofReal (Real.exp (1 - (m : ℝ))) ≤ ENNReal.ofReal (Real.exp (1 - (N : ℝ))) := by
    intro m hm
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have : (N : ℝ) ≤ m := Nat.cast_le.2 hm
    linarith
  refine ⟨N, fun m hm k hk => ?_⟩
  rcases le_total m k with hmk | hkm
  · exact ((riemannianEDist_expMetric_le (Nat.cast_le.2 hmk)).trans (hmono m hm)).trans_lt hN
  · rw [Manifold.riemannianEDist_comm]
    exact ((riemannianEDist_expMetric_le (Nat.cast_le.2 hkm)).trans (hmono k hk)).trans_lt hN

end Metrics

section Hyperbolic

open scoped Manifold ContDiff
open Bundle

/-- The form `dr² + e^{2r} (dμ² + dλ²)` is positive definite. -/
theorem warpedMetric_exp_pos (y v : E3) (hv : v ≠ 0) :
    0 < warpedMetric Real.exp Real.exp y v v := by
  rw [warpedMetric_apply]
  have h : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hv ?_
    ext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2.1
    · exact hcon.2.2
  have he : 0 < Real.exp (y 0) ^ 2 := by positivity
  have h0 := mul_self_nonneg (v 0)
  have h1 := mul_nonneg he.le (mul_self_nonneg (v 1))
  have h2 := mul_nonneg he.le (mul_self_nonneg (v 2))
  rcases h with h | h | h
  · have := mul_self_pos.mpr h
    linarith
  · have := mul_pos he (mul_self_pos.mpr h)
    linarith
  · have := mul_pos he (mul_self_pos.mpr h)
    linarith

/-- The unit ball of the form `dr² + e^{2r} (dμ² + dλ²)` at a point is bounded. -/
theorem isVonNBounded_warpedMetric_exp (y : E3) :
    Bornology.IsVonNBounded ℝ {v : E3 | warpedMetric Real.exp Real.exp y v v < 1} := by
  refine (NormedSpace.isVonNBounded_ball ℝ E3 (Real.sqrt (1 + (Real.exp (y 0) ^ 2)⁻¹))).subset ?_
  intro v hv
  rw [Set.mem_ofPred_eq, warpedMetric_apply] at hv
  rw [Metric.mem_ball, dist_zero_right]
  have he : 0 < Real.exp (y 0) ^ 2 := by positivity
  have hn : ‖v‖ ^ 2 = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [hn]
  have h1 : v 1 * v 1 + v 2 * v 2 =
      (Real.exp (y 0) ^ 2)⁻¹ *
        (Real.exp (y 0) ^ 2 * (v 1 * v 1) + Real.exp (y 0) ^ 2 * (v 2 * v 2)) := by
    field_simp
  have hi : 0 < (Real.exp (y 0) ^ 2)⁻¹ := inv_pos.mpr he
  have h00 := mul_self_nonneg (v 0)
  have h11 := mul_nonneg he.le (mul_self_nonneg (v 1))
  have h22 := mul_nonneg he.le (mul_self_nonneg (v 2))
  rw [add_assoc, h1]
  nlinarith [mul_nonneg hi.le h00, mul_nonneg hi.le (add_nonneg h11 h22)]

/-- The warped metric with both warping functions equal to the exponential is smooth. -/
theorem contDiff_warpedMetric_exp : ContDiff ℝ ∞ (warpedMetric Real.exp Real.exp) := by
  have hc : ContDiff ℝ ∞ fun z : E3 => Real.exp (z 0) ^ 2 :=
    ((coord 0).contDiff.exp).pow 2
  exact (contDiff_const.add (contDiff_smul_const hc (coordForm 1 1))).add
    (contDiff_smul_const hc (coordForm 2 2))

set_option backward.isDefEq.respectTransparency false in
/-- Hyperbolic three-space: the metric `dr² + e^{2r} (dμ² + dλ²)` on `ℝ³` as a smooth Riemannian
metric. -/
noncomputable def hyperbolicMetric :
    ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) => TangentSpace (𝓡 3) x) where
  inner := warpedMetric Real.exp Real.exp
  symm y v w := by
    have h : ∀ a b : E3, warpedMetric Real.exp Real.exp y a b =
        warpedMetric Real.exp Real.exp y b a := fun a b => by
      rw [warpedMetric_apply, warpedMetric_apply]
      ring
    exact h v w
  pos := warpedMetric_exp_pos
  isVonNBounded := isVonNBounded_warpedMetric_exp
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    convert! contDiff_warpedMetric_exp.contDiffAt.contMDiffAt (x := x)
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

end Hyperbolic

end Riemannian

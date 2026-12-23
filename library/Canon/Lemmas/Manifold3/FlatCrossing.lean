/-
The flat model of a crossing: the first two coordinate axes of Euclidean 3-space, closed up to
circles, and the rigidity of the sign of the crossing.
-/
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.EuclideanLinear
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Canon.Lemmas.Manifold3.FlatCrossing.Basic

/-!
# The flat model of a crossing

In `ℝ³` the plane `z = 0` separates the lower half space from the upper half space, and the
first two coordinate axes cross at the origin. Each axis is the image of a circle minus one
point under `u ↦ im u / (1 + re u)`, the tangent of half the angle of `u`.

## Main definitions and results

* `Manifold3.axisCurve j`: the `j`-th coordinate axis as a curve on the circle.
* `Manifold3.axisCurve_exp_two_arctan`: the point with angle `2 arctan x` is sent to `x` on the
  axis.
* `Manifold.Orientation.euclidean_preservesAt_iff_det_pos`: a map of `ℝⁿ` preserves the standard
  orientation at a point exactly when its derivative there has positive determinant.
* `Manifold3.flat_sign_rigidity`: a differentiable map of `ℝ³` with positive determinant at the
  origin, which keeps the third coordinate axis on its side of the plane `z = 0` and maps the
  first two coordinate axes into themselves, reverses both or neither of them.
-/

open scoped Manifold Real ContDiff
open Module

namespace Manifold

/-- A map of Euclidean space reverses the standard orientation at a point when the images of the
standard basis vectors under its derivative there have negative determinant. -/
theorem Orientation.euclidean_preservesAt_neg_of_det_neg {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (h : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det
      (fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ))) < 0) :
    (Orientation.euclidean n).PreservesAt (-Orientation.euclidean n) f x := by
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have ho : ∀ y : EuclideanSpace ℝ (Fin n), (Orientation.euclidean n).toFun y =
      (((EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex (finCongr hn.symm)).orientation :=
    fun y => (Basis.orientation_reindex _ _).symm
  have hb : ∀ j, (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j = EuclideanSpace.single j (1 : ℝ) :=
    fun j => by simp
  refine Orientation.preservesAt_neg_of_basis_det_neg hn hn
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (ho x) (ho (f x)) ?_
  have h2 : (fun i => mfderiv (𝓡 n) (𝓡 n) f x ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) :
      Fin n → EuclideanSpace ℝ (Fin n)) =
      fun j => fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
    funext j
    rw [mfderiv_eq_fderiv]
    exact congrArg (fderiv ℝ f x) (hb j)
  exact (congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin n) =>
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v < 0) h2).mpr h

end Manifold

namespace Manifold3

/-- The `j`-th coordinate axis of `ℝ³` as a curve on the circle: the point `u` of the circle is
sent to the point of the axis with coordinate `im u / (1 + re u)`, the tangent of half the angle
of `u`; the point `-1` is sent to the origin. -/
noncomputable def axisCurve (j : Fin 3) (u : Circle) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single j ((u : ℂ).im / (1 + (u : ℂ).re))

/-- The axis curve in terms of the angle. -/
theorem axisCurve_exp (j : Fin 3) (θ : ℝ) :
    axisCurve j (Circle.exp θ) = EuclideanSpace.single j (Real.sin θ / (1 + Real.cos θ)) := by
  rw [axisCurve, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The base point of the circle is sent to the origin. -/
theorem axisCurve_one (j : Fin 3) : axisCurve j 1 = 0 := by
  simp [axisCurve]

/-- The point of the circle with angle `2 arctan x` is sent to the point `x` of the axis. -/
theorem axisCurve_exp_two_arctan (j : Fin 3) (x : ℝ) :
    axisCurve j (Circle.exp (2 * Real.arctan x)) = EuclideanSpace.single j x := by
  rw [axisCurve_exp]
  congr 1
  have hc : Real.cos (Real.arctan x) ≠ 0 := (Real.cos_arctan_pos x).ne'
  rw [Real.sin_two_mul, Real.cos_two_mul]
  have hx : x = Real.sin (Real.arctan x) / Real.cos (Real.arctan x) := by
    rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
  have h1 : 1 + (2 * Real.cos (Real.arctan x) ^ 2 - 1) = 2 * Real.cos (Real.arctan x) ^ 2 := by
    ring
  rw [h1]
  conv_rhs => rw [hx]
  field_simp

/-- The angle `2 arctan x` lies strictly between `-π` and `π`. -/
theorem abs_two_arctan_lt_pi (x : ℝ) : |2 * Real.arctan x| < π := by
  rw [abs_lt]
  constructor
  · linarith [Real.neg_pi_div_two_lt_arctan x]
  · linarith [Real.arctan_lt_pi_div_two x]

/-- The angle `2 arctan x` has the sign of `x`. -/
theorem mul_two_arctan_nonneg (x : ℝ) : 0 ≤ x * (2 * Real.arctan x) := by
  rcases le_total 0 x with hx | hx
  · exact mul_nonneg hx (mul_nonneg zero_le_two (Real.arctan_nonneg.2 hx))
  · exact mul_nonneg_of_nonpos_of_nonpos hx
      (mul_nonpos_of_nonneg_of_nonpos zero_le_two
        (Real.arctan_zero ▸ Real.arctan_strictMono.monotone hx))

/-- For an angle strictly between `-π` and `π`, the quotient `sin θ / (1 + cos θ)` is the tangent
of the half angle. -/
theorem sin_div_one_add_cos {θ : ℝ} (hθ : |θ| < π) :
    Real.sin θ / (1 + Real.cos θ) = Real.tan (θ / 2) := by
  rw [abs_lt] at hθ
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have h1 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have h2 : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr 1
      ring
    rw [this]
    ring
  rw [h1, h2, Real.tan_eq_sin_div_cos]
  field_simp

/-- For an angle strictly between `-π` and `π`, the coordinate of the axis curve has the sign of
the angle. -/
theorem mul_sin_div_nonneg {θ : ℝ} (hθ : |θ| < π) : 0 ≤ θ * (Real.sin θ / (1 + Real.cos θ)) := by
  rw [sin_div_one_add_cos hθ]
  rw [abs_lt] at hθ
  rcases le_total 0 θ with h | h
  · exact mul_nonneg h (Real.tan_nonneg_of_nonneg_of_le_pi_div_two (by linarith)
      (by linarith [hθ.2]))
  · exact mul_nonneg_of_nonpos_of_nonpos h
      (Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le (by linarith) (by linarith [hθ.1]))

/-- For an angle strictly between `0` and `π`, the coordinate of the axis curve is positive. -/
theorem sin_div_pos {θ : ℝ} (h0 : 0 < θ) (hπ : θ < π) :
    0 < Real.sin θ / (1 + Real.cos θ) := by
  rw [sin_div_one_add_cos (by rw [abs_lt]; constructor <;> linarith)]
  exact Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)

/-- If `x` has the sign of an angle `θ` strictly between `-π` and `π`, then `x` has the sign of
the coordinate of the axis curve at `θ`. -/
theorem mul_sin_div_nonneg_of_mul_nonneg {x θ : ℝ} (hθ : |θ| < π) (h : 0 ≤ x * θ) :
    0 ≤ x * (Real.sin θ / (1 + Real.cos θ)) := by
  by_cases h0 : θ = 0
  · simp [h0]
  · have hT := mul_sin_div_nonneg hθ
    have he : x * (Real.sin θ / (1 + Real.cos θ)) =
        x * θ * (θ * (Real.sin θ / (1 + Real.cos θ))) / θ ^ 2 := by
      field_simp
    rw [he]
    exact div_nonneg (mul_nonneg h hT) (sq_nonneg θ)

/-- The point `(x, 0, 0)` as a multiple of the first basis vector. -/
theorem vec_eq_single_zero (x : ℝ) :
    (!₂[x, 0, 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 0 x := by
  ext i
  fin_cases i <;> simp

/-- The point `(0, y, 0)` as a multiple of the second basis vector. -/
theorem vec_eq_single_one (y : ℝ) :
    (!₂[0, y, 0] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 1 y := by
  ext i
  fin_cases i <;> simp

/-- The point `(0, 0, z)` as a multiple of the third basis vector. -/
theorem vec_eq_single_two (z : ℝ) :
    (!₂[0, 0, z] : EuclideanSpace ℝ (Fin 3)) = EuclideanSpace.single 2 z := by
  ext i
  fin_cases i <;> simp

/-- The first axis curve in coordinates. -/
theorem axisCurve_zero_eq_vec :
    axisCurve 0 = fun u : Circle => !₂[(u : ℂ).im / (1 + (u : ℂ).re), 0, 0] :=
  funext fun _ => (vec_eq_single_zero _).symm

/-- The second axis curve in coordinates. -/
theorem axisCurve_one_eq_vec :
    axisCurve 1 = fun u : Circle => !₂[0, (u : ℂ).im / (1 + (u : ℂ).re), 0] :=
  funext fun _ => (vec_eq_single_one _).symm

/-- The diagonal matrix with entries `p`, `q`, `1`. -/
def axisScaleMatrix (p q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![p, 0, 0; 0, q, 0; 0, 0, 1]

/-- For `p, q = ±1` the diagonal matrix with entries `p`, `q`, `1` squares to the identity. -/
theorem axisScaleMatrix_mul_self {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1) :
    axisScaleMatrix p q * axisScaleMatrix p q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [axisScaleMatrix, Matrix.mul_apply, Fin.sum_univ_three, hp, hq]

/-- The linear automorphism `(x, y, z) ↦ (p x, q y, z)` of `ℝ³`, for `p, q = ±1`. -/
noncomputable def axisScale {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofInvolutive (Matrix.toEuclideanLin (axisScaleMatrix p q)) (fun v => by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, axisScaleMatrix_mul_self hp hq]
    simp)).toContinuousLinearEquiv

/-- The automorphism sends `(x, y, z)` to `(p x, q y, z)`. -/
theorem axisScale_apply {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1)
    (v : EuclideanSpace ℝ (Fin 3)) : axisScale hp hq v = !₂[p * v 0, q * v 1, v 2] := by
  ext i
  fin_cases i <;>
    simp [axisScale, axisScaleMatrix, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

/-- The determinant of the derivative of `(x, y, z) ↦ (p x, q y, z)` is `p q`. -/
theorem axisScale_det {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      (fun j => fderiv ℝ (axisScale hp hq) x (EuclideanSpace.single j (1 : ℝ))) = p * q := by
  rw [Basis.det_apply, Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, ContinuousLinearEquiv.fderiv, axisScale_apply]

/-- The automorphism `(x, y, z) ↦ (p x, q y, z)` preserves the standard orientation when
`p q > 0`. -/
theorem axisScale_preservesAt {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1) (hpq : 0 < p * q)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (axisScale hp hq) x :=
  Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 (by rwa [axisScale_det])

/-- The automorphism `(x, y, z) ↦ (p x, q y, z)` reverses the standard orientation when
`p q < 0`. -/
theorem axisScale_preservesAt_neg {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1) (hpq : p * q < 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (-Manifold.Orientation.euclidean 3)
      (axisScale hp hq) x :=
  Manifold.Orientation.euclidean_preservesAt_neg_of_det_neg (by rwa [axisScale_det])

/-- The automorphism `(x, y, z) ↦ (p x, q y, z)` is smooth. -/
theorem contMDiff_axisScale {p q : ℝ} (hp : p * p = 1) (hq : q * q = 1) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (axisScale hp hq) :=
  ContinuousLinearMap.contMDiff
    (axisScale hp hq : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))

/-- If `c * x * h x ≥ 0` for all `x` and `h` vanishes at `0`, then `c * h' ≥ 0` for the
derivative `h'` of `h` at `0`. -/
theorem mul_deriv_nonneg_of_forall_mul_nonneg {h : ℝ → ℝ} {h' c : ℝ} (hd : HasDerivAt h h' 0)
    (h0 : h 0 = 0) (hs : ∀ x, 0 ≤ c * x * h x) : 0 ≤ c * h' := by
  have ht := (hasDerivAt_iff_tendsto_slope.1 hd).const_mul c
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [slope_def_field, h0, sub_zero, sub_zero]
  have : c * (h x / x) = c * x * h x / x ^ 2 := by
    field_simp
  rw [this]
  exact div_nonneg (hs x) (sq_nonneg x)

/-- **Rigidity of the sign at a flat crossing.** Let `ψ` be a map of `ℝ³` fixing the origin,
differentiable there with positive determinant, such that the third coordinate of the image of a
point of the third axis has the sign of the point. If `ψ` maps the first axis into itself, in the
direction `c₁`, and the second axis into itself, in the direction `c₂`, then `c₁ c₂ ≥ 0`. -/
theorem flat_sign_rigidity {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hψ : DifferentiableAt ℝ ψ 0) (h0 : ψ 0 = 0)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ ψ 0 (EuclideanSpace.single j (1 : ℝ)))
    {c₁ c₂ : ℝ}
    (hx : ∀ x : ℝ, 0 ≤ c₁ * x * ψ (EuclideanSpace.single 0 x) 0 ∧
      ψ (EuclideanSpace.single 0 x) 1 = 0 ∧ ψ (EuclideanSpace.single 0 x) 2 = 0)
    (hy : ∀ y : ℝ, 0 ≤ c₂ * y * ψ (EuclideanSpace.single 1 y) 1 ∧
      ψ (EuclideanSpace.single 1 y) 0 = 0 ∧ ψ (EuclideanSpace.single 1 y) 2 = 0)
    (hz : ∀ z : ℝ, 0 ≤ z * ψ (EuclideanSpace.single 2 z) 2) :
    0 ≤ c₁ * c₂ := by
  have hs0 : ∀ j : Fin 3, (EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = 0 :=
    fun j => by
      ext k
      simp
  -- the derivative of a coordinate of `ψ` along a coordinate axis
  have hcurve : ∀ i j : Fin 3, HasDerivAt (fun t : ℝ => ψ (EuclideanSpace.single j t) i)
      (fderiv ℝ ψ 0 (EuclideanSpace.single j (1 : ℝ)) i) 0 := by
    intro i j
    have hlin : HasDerivAt (fun t : ℝ => (EuclideanSpace.single j t : EuclideanSpace ℝ (Fin 3)))
        (EuclideanSpace.single j (1 : ℝ)) 0 := by
      have h := (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3))).hasFDerivAt
          (x := 0)).hasDerivAt
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
        one_smul] at h
      refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      ext k
      simp
    have hψ' : HasFDerivAt ψ (fderiv ℝ ψ 0)
        ((EuclideanSpace.single j (0 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
      rw [hs0]
      exact hψ.hasFDerivAt
    have hcomp := hψ'.comp_hasDerivAt (0 : ℝ) hlin
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
    exact hproj
  have hzero : ∀ j : Fin 3, ψ (EuclideanSpace.single j (0 : ℝ)) = 0 := fun j => by
    rw [hs0, h0]
  -- the entries of the matrix of the derivative
  have e01 : fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 1 = 0 :=
    (hcurve 1 0).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hx t).2.1))
  have e02 : fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 2 = 0 :=
    (hcurve 2 0).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hx t).2.2))
  have e10 : fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 0 = 0 :=
    (hcurve 0 1).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hy t).2.1))
  have e12 : fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 2 = 0 :=
    (hcurve 2 1).unique ((hasDerivAt_const 0 (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hy t).2.2))
  have p00 : 0 ≤ c₁ * fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 0 :=
    mul_deriv_nonneg_of_forall_mul_nonneg (hcurve 0 0) (by rw [hzero]; rfl) fun x => (hx x).1
  have p11 : 0 ≤ c₂ * fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 1 :=
    mul_deriv_nonneg_of_forall_mul_nonneg (hcurve 1 1) (by rw [hzero]; rfl) fun y => (hy y).1
  have p22 : 0 ≤ 1 * fderiv ℝ ψ 0 (EuclideanSpace.single 2 (1 : ℝ)) 2 :=
    mul_deriv_nonneg_of_forall_mul_nonneg (hcurve 2 2) (by rw [hzero]; rfl)
      fun z => by simpa using hz z
  rw [Basis.det_apply, Matrix.det_fin_three] at hdet
  simp only [Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, e01, e02, e10, e12] at hdet
  set A := fderiv ℝ ψ 0 (EuclideanSpace.single 0 (1 : ℝ)) 0
  set B := fderiv ℝ ψ 0 (EuclideanSpace.single 1 (1 : ℝ)) 1
  set r := fderiv ℝ ψ 0 (EuclideanSpace.single 2 (1 : ℝ)) 2
  have hABr : 0 < A * B * r := by
    nlinarith [hdet]
  rw [one_mul] at p22
  have hr : 0 < r := by
    rcases p22.lt_or_eq with h | h
    · exact h
    · rw [← h] at hABr
      simp at hABr
  have hAB : 0 < A * B := by
    by_contra hneg
    have hneg' := not_lt.1 hneg
    nlinarith
  by_contra hneg
  have hneg' := not_le.1 hneg
  nlinarith [mul_nonneg p00 p11]

end Manifold3

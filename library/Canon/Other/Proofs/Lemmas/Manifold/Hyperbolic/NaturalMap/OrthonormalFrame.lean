import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.NaturalMap.IdealSphere

/-!
# Orthonormal frames of forms at a point

The forms orthogonal to the form of a point have a basis of three forms of square `-1` orthogonal to
each other. With the form of the point it is an orthonormal basis of all forms, and a linear map of
forms that keeps the points has the determinant of its matrix in such frames, up to sign.

## Main definitions

* `Canon.UpperHalfSpace3.IsFrame`

## Main results

* `Canon.UpperHalfSpace3.exists_isFrame`
* `Canon.UpperHalfSpace3.abs_det_eq_of_frames`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- Three forms of square `-1`, orthogonal to the form of a point and to each other. -/
structure IsFrame (p : UpperHalfSpace3) (u : Fin 3 → Fin 4 → ℝ) : Prop where
  orthogonal : ∀ i, formInner (lorentzPoint p) (u i) = 0
  gram : ∀ i j, formInner (u i) (u j) = if i = j then -1 else 0
  expand : ∀ x, x = formInner (lorentzPoint p) x • lorentzPoint p - ∑ i, formInner (u i) x • u i

/-- Every point has a frame. -/
theorem exists_isFrame (p : UpperHalfSpace3) : ∃ u, IsFrame p u := by
  obtain ⟨g, hg⟩ := exists_smul_eq_default p
  set e := toIsometryEquiv g with he
  have hep : e⁻¹ default = p := by
    rw [← hg, ← toIsometryEquiv_apply, IsometryEquiv.inv_apply_self]
  set b : Fin 3 → Fin 4 → ℝ := ![![1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] with hb
  have h0 : lorentzPoint (default : UpperHalfSpace3) = ![1, 1, 0, 0] := by
    simp [lorentzPoint_eq, default_eq, axisPoint]
  have key : ∀ z x, formInner (formAction e⁻¹ z) x = formInner z (formAction e x) := fun z x => by
    conv_lhs => rw [← formAction_inv_apply e x, formInner_formAction]
  refine ⟨fun i => formAction e⁻¹ (b i), fun i => ?_, fun i j => ?_, fun x => ?_⟩
  · rw [← hep, ← formAction_lorentzPoint, formInner_formAction, h0]
    fin_cases i <;> simp [b, formInner]
  · rw [formInner_formAction]
    fin_cases i <;> fin_cases j <;> simp [b, formInner]
  · have e1 : formAction e x = formInner (lorentzPoint default) (formAction e x) •
        lorentzPoint default - ∑ i, formInner (b i) (formAction e x) • b i := by
      set z := formAction e x
      rw [h0]
      funext k
      fin_cases k <;> simp [b, Fin.sum_univ_three, formInner] <;> ring
    have := congrArg (formAction e⁻¹) e1
    rw [formAction_inv_apply, map_sub, _root_.map_smul, map_sum, formAction_lorentzPoint,
      hep] at this
    simp only [_root_.map_smul] at this
    simp only [key]
    rwa [← hep, ← formAction_lorentzPoint, key, formAction_lorentzPoint, hep]

namespace IsFrame

variable {p : UpperHalfSpace3} {u : Fin 3 → Fin 4 → ℝ}

/-- The product in a frame. -/
theorem parseval (hu : IsFrame p u) (x y : Fin 4 → ℝ) :
    formInner x y = formInner (lorentzPoint p) x * formInner (lorentzPoint p) y -
      ∑ i, formInner (u i) x * formInner (u i) y := by
  conv_lhs => rw [← formBilin_apply, hu.expand x]
  simp [map_sum]

/-- The square of a combination of the frame. -/
theorem formInner_sum_self (hu : IsFrame p u) (a : Fin 3 → ℝ) :
    formInner (∑ i, a i • u i) (∑ i, a i • u i) = -(a ⬝ᵥ a) := by
  simp only [← formBilin_apply, map_sum, _root_.map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  simp [hu.gram, dotProduct]

/-- A combination of the frame is orthogonal to the point. -/
theorem formInner_sum (hu : IsFrame p u) (a : Fin 3 → ℝ) :
    formInner (lorentzPoint p) (∑ i, a i • u i) = 0 := by
  rw [← formBilin_apply, map_sum]
  simp [hu.orthogonal]

end IsFrame

/-- All frames span the same squared volume. -/
theorem exists_det_frame :
    ∃ c : ℝ, ∀ p u, IsFrame p u →
      (Matrix.of (Fin.cons (lorentzPoint p) u) : Matrix (Fin 4) (Fin 4) ℝ).det ^ 2 * c = -1 := by
  set Q : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1/2, 0, 0; 1/2, 0, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1]
  refine ⟨Q.det, fun p u hu => ?_⟩
  set P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (Fin.cons (lorentzPoint p) u)
  have hQ : ∀ i j, (P * Q * Pᵀ) i j = formInner (P i) (P j) := fun i j => by
    simp [Matrix.mul_apply, Q, formInner, Fin.sum_univ_four]
    ring
  have h : P * Q * Pᵀ = Matrix.diagonal ![1, -1, -1, -1] := by
    ext i j
    rw [hQ]
    have h1 : formInner (lorentzPoint p) (lorentzPoint p) = 1 := by
      rw [formInner_lorentzPoint, dist_self, Real.cosh_zero]
    have hc := fun k => (formInner_comm (u k) (lorentzPoint p)).trans (hu.orthogonal k)
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    all_goals simp only [show P 0 = lorentzPoint p from rfl, 
      show ∀ k, P (Fin.succ k) = u k from fun _ => rfl,
      h1, hu.gram, hu.orthogonal, hc]
    · simp
    · simp [Matrix.diagonal, (Fin.succ_ne_zero j).symm]
    · simp [Matrix.diagonal]
    · fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
  have := congrArg Matrix.det h
  rw [det_mul, det_mul, det_transpose, det_diagonal] at this
  simp [Fin.prod_univ_four] at this
  linear_combination this

/-- The determinant of a linear map of forms read in frames. -/
theorem abs_det_eq_of_frames {p q : UpperHalfSpace3} {u v : Fin 3 → Fin 4 → ℝ} (hu : IsFrame p u)
    (hv : IsFrame q v) {L : (Fin 4 → ℝ) →L[ℝ] Fin 4 → ℝ} (hX : L (lorentzPoint p) = lorentzPoint q)
    {D : Matrix (Fin 3) (Fin 3) ℝ} (hL : ∀ j, L (u j) = ∑ i, D i j • v i) :
    |L.det| = |D.det| := by
  set P : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (Fin.cons (lorentzPoint p) u)
  set R : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (Fin.cons (lorentzPoint q) v)
  set B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (Fin.cons (Fin.cons 1 0) fun j => Fin.cons 0 fun i => D i j) with hB
  have hb : B.det = D.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [hB, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, mul_one, one_mul]
    rw [← det_transpose D]
    rfl
  have e : P * (LinearMap.toMatrix' (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ))ᵀ = B * R := by
    ext i k
    have h1 : (P * (LinearMap.toMatrix' (L : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ))ᵀ) i k =
        L (P i) k := by
      rw [← ContinuousLinearMap.coe_coe L, ← LinearMap.toMatrix'_mulVec, Matrix.mul_apply]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [h1, Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases with
    | zero =>
      rw [show P 0 = lorentzPoint p from rfl, hX]
      simp [R, B]
    | succ i =>
      rw [show P i.succ = u i from rfl, hL]
      simp [R, B, Finset.sum_apply]
  have h := congrArg Matrix.det e
  rw [det_mul, det_mul, det_transpose, LinearMap.det_toMatrix', hb] at h
  obtain ⟨c, hc⟩ := exists_det_frame
  have hP := hc p u hu
  have hR := hc q v hv
  have hne : P.det ^ 2 ≠ 0 := left_ne_zero_of_mul (hP ▸ (by norm_num : (-1 : ℝ) ≠ 0))
  have hPR : P.det ^ 2 = R.det ^ 2 :=
    mul_right_cancel₀ (right_ne_zero_of_mul (hP ▸ (by norm_num : (-1 : ℝ) ≠ 0))) (hP.trans hR.symm)
  refine (sq_eq_sq_iff_abs_eq_abs _ _).1 (mul_left_cancel₀ hne ?_)
  rw [ContinuousLinearMap.det, ← mul_pow, h, mul_pow, ← hPR, mul_comm]

end Canon.UpperHalfSpace3

end

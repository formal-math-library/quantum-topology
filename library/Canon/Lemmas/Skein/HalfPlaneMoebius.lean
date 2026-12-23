/-
A Möbius map from the closed half-plane onto the closed unit disc without one boundary point.
-/
import Canon.Lemmas.Skein.HalfPlaneBall
import Canon.Lemmas.Surface.DiscTriangle
import Canon.Lemmas.Surface.HalfPlanesGluing
import Canon.Manifold.Orientation.Euclidean

/-!
# A Möbius map from the half-plane to the disc

The Möbius map `z ↦ ((21 + 34 i) z - (340 - 134 i)) / ((21 - 34 i) z + (340 + 134 i))` of the
complex line carries the closed right half-plane `Re z ≥ 0` into the closed unit disc: the open
half-plane to the open disc and the boundary line to the unit circle.  It sends the boundary
points `-10 i`, `9 i` and `-8 i` to the points `(1, 0)`, `(-3/5, 4/5)` and `(-3/5, -4/5)` of the
circle.  This file writes the map in the two real coordinates of the plane and proves what an
embedding of surfaces needs: it is smooth, injective and orientation preserving on the closed
half-plane.

## Main definitions and statements

* `Skein.HalfPlaneMoebius.moebiusPlane`: the map, in real coordinates.
* `Skein.HalfPlaneMoebius.norm_moebiusPlane_le`,
  `Skein.HalfPlaneMoebius.norm_moebiusPlane_eq_one_iff`: the image of the closed half-plane lies
  in the closed disc, and exactly the boundary line goes to the circle.
* `Skein.HalfPlaneMoebius.injective_moebiusPlane_val`,
  `Skein.HalfPlaneMoebius.contMDiff_moebiusPlane_val`,
  `Skein.HalfPlaneMoebius.preserves_moebiusPlane_val`: the map is injective, smooth and
  orientation preserving on the closed half-plane.
* `Skein.HalfPlaneMoebius.moebiusPlane_pt_neg_ten`, `Skein.HalfPlaneMoebius.moebiusPlane_pt_nine`,
  `Skein.HalfPlaneMoebius.moebiusPlane_pt_neg_eight`: the images of three boundary points.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.HalfPlaneMoebius

open HalfPlaneBand

/-! ### The numerators and the denominator -/

/-- The numerator of the first coordinate of the Möbius map. -/
def numX (a b : ℝ) : ℝ := -715 * (a ^ 2 + b ^ 2) - 17492 * b - 97644

/-- The numerator of the second coordinate of the Möbius map. -/
def numY (a b : ℝ) : ℝ := 1428 * (a ^ 2 + b ^ 2) + 23392 * b + 91120

/-- The denominator of the Möbius map. -/
def den (a b : ℝ) : ℝ := 1597 * (a ^ 2 + b ^ 2) + 5168 * a + 28748 * b + 133556

/-- The denominator is a sum of two squares. -/
theorem den_eq (a b : ℝ) :
    den a b = (21 * a + 34 * b + 340) ^ 2 + (-34 * a + 21 * b + 134) ^ 2 := by
  unfold den
  ring

/-- The denominator is positive on the closed half-plane. -/
theorem den_pos {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : 0 < den a b := by
  have h : 1597 * den a b = (1597 * a + 2584) ^ 2 + (1597 * b + 14374) ^ 2 := by
    unfold den
    ring
  have h0 : 0 < 1597 * a + 2584 := by linarith
  have h1 := pow_pos h0 2
  have h2 := sq_nonneg (1597 * b + 14374)
  linarith

/-- The sum of the squares of the numerators. -/
theorem numX_sq_add_numY_sq (a b : ℝ) :
    numX a b ^ 2 + numY a b ^ 2 = den a b * (den a b - 10336 * a) := by
  unfold numX numY den
  ring

/-- The first linear form of the denominator in terms of the numerators. -/
theorem den_sub_num (a b : ℝ) :
    21 * den a b - 21 * numX a b - 34 * numY a b = 5168 * (21 * a + 34 * b + 340) := by
  unfold numX numY den
  ring

/-- The second linear form of the denominator in terms of the numerators. -/
theorem den_add_num (a b : ℝ) :
    34 * den a b + 34 * numX a b - 21 * numY a b = -5168 * (-34 * a + 21 * b + 134) := by
  unfold numX numY den
  ring

/-- The Möbius map is injective where its denominator does not vanish. -/
theorem eq_of_div_eq {a b a' b' : ℝ} (h : den a b ≠ 0) (h' : den a' b' ≠ 0)
    (hx : numX a b / den a b = numX a' b' / den a' b')
    (hy : numY a b / den a b = numY a' b' / den a' b') : a = a' ∧ b = b' := by
  have e1 : (21 * a + 34 * b + 340) / den a b = (21 * a' + 34 * b' + 340) / den a' b' := by
    have k : ∀ a b : ℝ, den a b ≠ 0 → (21 * a + 34 * b + 340) / den a b =
        (21 - 21 * (numX a b / den a b) - 34 * (numY a b / den a b)) / 5168 := by
      intro a b hd
      have := den_sub_num a b
      field_simp
      linarith
    rw [k a b h, k a' b' h', hx, hy]
  have e2 : (-34 * a + 21 * b + 134) / den a b = (-34 * a' + 21 * b' + 134) / den a' b' := by
    have k : ∀ a b : ℝ, den a b ≠ 0 → (-34 * a + 21 * b + 134) / den a b =
        -(34 + 34 * (numX a b / den a b) - 21 * (numY a b / den a b)) / 5168 := by
      intro a b hd
      have := den_add_num a b
      field_simp
      linarith
    rw [k a b h, k a' b' h', hx, hy]
  have e3 : (den a b)⁻¹ = (den a' b')⁻¹ := by
    have k : ∀ a b : ℝ, den a b ≠ 0 → (den a b)⁻¹ =
        ((21 * a + 34 * b + 340) / den a b) ^ 2 + ((-34 * a + 21 * b + 134) / den a b) ^ 2 := by
      intro a b hd
      have := den_eq a b
      field_simp
      linarith
    rw [k a b h, k a' b' h', e1, e2]
  have e4 : den a b = den a' b' := inv_injective e3
  rw [e4] at e1 e2
  have f1 : 21 * a + 34 * b + 340 = 21 * a' + 34 * b' + 340 := by
    field_simp at e1
    linarith
  have f2 : -34 * a + 21 * b + 134 = -34 * a' + 21 * b' + 134 := by
    field_simp at e2
    linarith
  constructor <;> linarith

/-! ### The map in the coordinates of the plane -/

/-- The Möbius map `z ↦ ((21 + 34 i) z - (340 - 134 i)) / ((21 - 34 i) z + (340 + 134 i))`, in
the two real coordinates of the plane. -/
def moebiusPlane (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[numX (z 0) (z 1) / den (z 0) (z 1), numY (z 0) (z 1) / den (z 0) (z 1)]

/-- The first coordinate of the Möbius map. -/
theorem moebiusPlane_apply_zero (z : EuclideanSpace ℝ (Fin 2)) :
    moebiusPlane z 0 = numX (z 0) (z 1) / den (z 0) (z 1) := rfl

/-- The second coordinate of the Möbius map. -/
theorem moebiusPlane_apply_one (z : EuclideanSpace ℝ (Fin 2)) :
    moebiusPlane z 1 = numY (z 0) (z 1) / den (z 0) (z 1) := rfl

/-- The Möbius map sends the point `(a, b)` to the point `(c, d)` if its numerators at `(a, b)`
are `c` and `d` times its denominator there, and the denominator does not vanish. -/
theorem moebiusPlane_eq_of {a b c d : ℝ} (h : den a b ≠ 0) (hx : numX a b = c * den a b)
    (hy : numY a b = d * den a b) : moebiusPlane !₂[a, b] = !₂[c, d] := by
  ext i
  fin_cases i
  · exact (div_eq_iff h).2 hx
  · exact (div_eq_iff h).2 hy

/-- The square of the norm of the image of a point of the closed half-plane. -/
theorem norm_moebiusPlane_sq {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ‖moebiusPlane z‖ ^ 2 = 1 - 10336 * z 0 / den (z 0) (z 1) := by
  have hd := (den_pos hz (z 1)).ne'
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, moebiusPlane_apply_zero,
    moebiusPlane_apply_one, div_pow, div_pow, ← add_div, numX_sq_add_numY_sq]
  field_simp

/-- The Möbius map sends the closed half-plane into the closed unit disc. -/
theorem norm_moebiusPlane_le {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ‖moebiusPlane z‖ ≤ 1 := by
  have h := norm_moebiusPlane_sq hz
  have h1 : 0 ≤ 10336 * z 0 / den (z 0) (z 1) :=
    div_nonneg (mul_nonneg (by norm_num) hz) (den_pos hz (z 1)).le
  have h2 := norm_nonneg (moebiusPlane z)
  nlinarith

/-- The Möbius map sends exactly the boundary line of the half-plane to the unit circle. -/
theorem norm_moebiusPlane_eq_one_iff {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ‖moebiusPlane z‖ = 1 ↔ z 0 = 0 := by
  have h := norm_moebiusPlane_sq hz
  have hd := den_pos hz (z 1)
  constructor
  · intro h1
    rw [h1] at h
    have h2 : 10336 * z 0 / den (z 0) (z 1) = 0 := by linarith
    rcases div_eq_zero_iff.1 h2 with h3 | h3
    · linarith
    · exact absurd h3 hd.ne'
  · intro h1
    rw [h1, mul_zero, zero_div, sub_zero] at h
    have h2 := norm_nonneg (moebiusPlane z)
    nlinarith

/-! ### Smoothness and the derivative -/

/-- The Möbius map is smooth at every point of the closed half-plane. -/
theorem contDiffAt_moebiusPlane {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ContDiffAt ℝ ∞ moebiusPlane z := by
  have hd := (den_pos hz (z 1)).ne'
  have hW : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) => den (q 0) (q 1)) z := by
    unfold den
    fun_prop
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · change ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      numX (q 0) (q 1) / den (q 0) (q 1)) z
    refine ContDiffAt.div ?_ hW hd
    unfold numX
    fun_prop
  · change ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) =>
      numY (q 0) (q 1) / den (q 0) (q 1)) z
    refine ContDiffAt.div ?_ hW hd
    unfold numY
    fun_prop

/-- The derivative of a quotient of two real functions. -/
theorem hasFDerivAt_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N W : E → ℝ}
    {N' W' : E →L[ℝ] ℝ} {p : E} (hN : HasFDerivAt N N' p) (hW : HasFDerivAt W W' p)
    (h : W p ≠ 0) :
    HasFDerivAt (fun q => N q / W q) ((W p)⁻¹ • N' - (N p / W p ^ 2) • W') p := by
  have h2 : HasFDerivAt (fun q => (W q)⁻¹) ((-(W p ^ 2)⁻¹) • W') p :=
    (hasDerivAt_inv h).comp_hasFDerivAt p hW
  have h3 := hN.mul h2
  refine (h3.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q => ?_)
  · ext v
    simp only [add_apply, smul_apply, smul_eq_mul, sub_apply]
    field_simp
    ring
  · simp [div_eq_mul_inv]

/-- The first numerator is differentiable; its partial derivatives. -/
theorem exists_hasFDerivAt_numX (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => numX (q 0) (q 1)) D z ∧
      D (EuclideanSpace.single 0 1) = -1430 * z 0 ∧
      D (EuclideanSpace.single 1 1) = -1430 * z 1 - 17492 := by
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord z 0
  have h1 := Surface.DiscTriangle.hasFDerivAt_coord z 1
  have h := ((((h0.pow 2).add (h1.pow 2)).const_mul (-715)).sub (h1.const_mul 17492)).sub_const
    97644
  refine ⟨_, h, ?_, ?_⟩
  · simp
    ring
  · simp
    ring

/-- The second numerator is differentiable; its partial derivatives. -/
theorem exists_hasFDerivAt_numY (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => numY (q 0) (q 1)) D z ∧
      D (EuclideanSpace.single 0 1) = 2856 * z 0 ∧
      D (EuclideanSpace.single 1 1) = 2856 * z 1 + 23392 := by
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord z 0
  have h1 := Surface.DiscTriangle.hasFDerivAt_coord z 1
  have h := ((((h0.pow 2).add (h1.pow 2)).const_mul 1428).add (h1.const_mul 23392)).add_const
    91120
  refine ⟨_, h, ?_, ?_⟩
  · simp
    ring
  · simp
    ring

/-- The denominator is differentiable; its partial derivatives. -/
theorem exists_hasFDerivAt_den (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) => den (q 0) (q 1)) D z ∧
      D (EuclideanSpace.single 0 1) = 3194 * z 0 + 5168 ∧
      D (EuclideanSpace.single 1 1) = 3194 * z 1 + 28748 := by
  have h0 := Surface.DiscTriangle.hasFDerivAt_coord z 0
  have h1 := Surface.DiscTriangle.hasFDerivAt_coord z 1
  have h := (((((h0.pow 2).add (h1.pow 2)).const_mul 1597).add (h0.const_mul 5168)).add
    (h1.const_mul 28748)).add_const 133556
  refine ⟨_, h, ?_, ?_⟩
  · simp
    ring
  · simp
    ring


/-- The Jacobian determinant of the Möbius map, in terms of the numerators, the denominator and
their partial derivatives. -/
theorem jacobian_formula (a b : ℝ) (hW : den a b ≠ 0) :
    ((den a b)⁻¹ * (-1430 * a) - numX a b / den a b ^ 2 * (3194 * a + 5168)) *
        ((den a b)⁻¹ * (2856 * b + 23392) - numY a b / den a b ^ 2 * (3194 * b + 28748)) -
      ((den a b)⁻¹ * (-1430 * b - 17492) - numX a b / den a b ^ 2 * (3194 * b + 28748)) *
        ((den a b)⁻¹ * (2856 * a) - numY a b / den a b ^ 2 * (3194 * a + 5168)) =
      (5168 / den a b) ^ 2 := by
  have h : (-1430 * a * den a b - numX a b * (3194 * a + 5168)) *
        ((2856 * b + 23392) * den a b - numY a b * (3194 * b + 28748)) -
      ((-1430 * b - 17492) * den a b - numX a b * (3194 * b + 28748)) *
        (2856 * a * den a b - numY a b * (3194 * a + 5168)) = 5168 ^ 2 * den a b ^ 2 := by
    unfold numX numY den
    ring
  field_simp
  linear_combination h

/-- The determinant of the linear map of the plane with the two coordinate forms `x'` and
`y'`. -/
theorem det_planeMap (x' y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :
    LinearMap.det ((planeMap x' y' : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      x' (EuclideanSpace.single 0 1) * y' (EuclideanSpace.single 1 1) -
        x' (EuclideanSpace.single 1 1) * y' (EuclideanSpace.single 0 1) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeMap_apply_zero, planeMap_apply_one]

/-- The Möbius map is differentiable at every point of the closed half-plane, and its
derivative has positive determinant. -/
theorem exists_hasFDerivAt_moebiusPlane {z : EuclideanSpace ℝ (Fin 2)} (hz : 0 ≤ z 0) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      HasFDerivAt moebiusPlane D z ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hd := (den_pos hz (z 1)).ne'
  obtain ⟨X', hX, hX0, hX1⟩ := exists_hasFDerivAt_numX z
  obtain ⟨Y', hY, hY0, hY1⟩ := exists_hasFDerivAt_numY z
  obtain ⟨W', hW, hW0, hW1⟩ := exists_hasFDerivAt_den z
  have hDX := hasFDerivAt_div hX hW hd
  have hDY := hasFDerivAt_div hY hW hd
  refine ⟨planeMap ((den (z 0) (z 1))⁻¹ • X' - (numX (z 0) (z 1) / den (z 0) (z 1) ^ 2) • W')
    ((den (z 0) (z 1))⁻¹ • Y' - (numY (z 0) (z 1) / den (z 0) (z 1) ^ 2) • W'), ?_, ?_⟩
  · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i
    fin_cases i
    · exact hDX.hasFDerivWithinAt
    · exact hDY.hasFDerivWithinAt
  · rw [det_planeMap]
    simp only [sub_apply, smul_apply, smul_eq_mul, hX0, hX1, hY0, hY1, hW0, hW1]
    rw [jacobian_formula _ _ hd]
    positivity


/-- The Möbius map is injective on the closed half-plane. -/
theorem injective_moebiusPlane_val :
    Function.Injective fun x : EuclideanHalfSpace 2 => moebiusPlane x.val := by
  intro x y h
  have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
  have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h
  obtain ⟨e0, e1⟩ := eq_of_div_eq (den_pos x.2 _).ne' (den_pos y.2 _).ne' h0 h1
  apply EuclideanHalfSpace.ext
  ext i
  fin_cases i
  · exact e0
  · exact e1

/-- The Möbius map, from the closed half-plane to the plane, is smooth. -/
theorem contMDiff_moebiusPlane_val :
    ContMDiff (𝓡∂ 2) (𝓡 2) ∞ fun x : EuclideanHalfSpace 2 => moebiusPlane x.val := by
  intro x
  have h1 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ moebiusPlane (Surface.HalfPlanes.incl 2 x) :=
    (contDiffAt_moebiusPlane x.2).contMDiffAt
  exact h1.comp x (Surface.HalfPlanes.contMDiff_incl 2 x)

/-- The Möbius map, from the closed half-plane to the plane, preserves the standard
orientations. -/
theorem preserves_moebiusPlane_val :
    halfPlaneOrientation.Preserves (Manifold.Orientation.euclidean 2)
      fun x : EuclideanHalfSpace 2 => moebiusPlane x.val := by
  intro x
  obtain ⟨D, hD, hdet⟩ := exists_hasFDerivAt_moebiusPlane x.2
  have h1 : HasMFDerivAt (𝓡∂ 2) (𝓡 2) (moebiusPlane ∘ Surface.HalfPlanes.incl 2) x
      (D.comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    HasMFDerivAt.comp x hD.hasMFDerivAt (Surface.HalfPlanes.hasMFDerivAt_incl 2 x)
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
    (h1.mfderiv.trans (ContinuousLinearMap.comp_id D)) hdet

/-- The image of the boundary point `(0, 9)` is the point `(-3/5, 4/5)`. -/
theorem moebiusPlane_pt_nine : moebiusPlane (pt 0 9).val = !₂[-(3 / 5), 4 / 5] := by
  ext i
  fin_cases i
  · change moebiusPlane (pt 0 9).val 0 = -(3 / 5)
    rw [moebiusPlane_apply_zero, pt_val_zero, pt_val_one]
    norm_num [numX, den]
  · change moebiusPlane (pt 0 9).val 1 = 4 / 5
    rw [moebiusPlane_apply_one, pt_val_zero, pt_val_one]
    norm_num [numY, den]

/-- The image of the boundary point `(0, -8)` is the point `(-3/5, -4/5)`. -/
theorem moebiusPlane_pt_neg_eight : moebiusPlane (pt 0 (-8)).val = !₂[-(3 / 5), -(4 / 5)] := by
  ext i
  fin_cases i
  · change moebiusPlane (pt 0 (-8)).val 0 = -(3 / 5)
    rw [moebiusPlane_apply_zero, pt_val_zero, pt_val_one]
    norm_num [numX, den]
  · change moebiusPlane (pt 0 (-8)).val 1 = -(4 / 5)
    rw [moebiusPlane_apply_one, pt_val_zero, pt_val_one]
    norm_num [numY, den]

/-- The image of the boundary point `(0, -10)` is the point `(1, 0)`. -/
theorem moebiusPlane_pt_neg_ten : moebiusPlane (pt 0 (-10)).val = !₂[1, 0] := by
  ext i
  fin_cases i
  · change moebiusPlane (pt 0 (-10)).val 0 = 1
    rw [moebiusPlane_apply_zero, pt_val_zero, pt_val_one]
    norm_num [numX, den]
  · change moebiusPlane (pt 0 (-10)).val 1 = 0
    rw [moebiusPlane_apply_one, pt_val_zero, pt_val_one]
    norm_num [numY, den]

end Skein.HalfPlaneMoebius

/-
Complex coordinates at the corners of the ideal triangle.
-/
import Canon.Lemmas.Surface.IdealRealization.Smooth
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Corner coordinates of the ideal triangle

The charts of `Surface.IdealRealization side` around the edges unfold the second triangle by a
half-turn in one fixed affine coordinate, so the smooth structure of the glued space is the one
in which every triangle is equilateral.  In the equilateral picture the corner of the triangle at
the vertex `i` is the sector of angle `π / 3` of the complex plane, and the point `x` of the
triangle has the complex coordinate `x (i + 1) + x (i + 2) * e^{iπ/3}` there.  Going across a side
to the next corner around the vertex multiplies this coordinate by `e^{-iπ/3}`.

## Main definitions

* `Surface.cornerUnit`: the number `e^{iπ/3}`.
* `Surface.cornerCoord i x`: the complex coordinate of the point `x` in the corner at the
  vertex `i`.
* `Surface.cornerPoint i u`: the point of the plane of the triangle with corner coordinate `u`.
* `Surface.cornerAffine`: the corner coordinate in terms of the coordinates adapted to a side.

## Main statements

* `Surface.arg_cornerCoord_nonneg`, `Surface.arg_cornerCoord_le`: the corner coordinate of a
  point of the ideal triangle has its argument between `0` and `π / 3`, with equality on the two
  sides of the corner.
* `Surface.lt_of_norm_cornerCoord_lt`, `Surface.lt_norm_cornerCoord_of_lt`: a point with a small
  corner coordinate at `i` has `1 / 2 < x i`, and then its other corner coordinates are large.
* `Surface.cornerCoord_add_one_sidePoint_edgeFlip`: across a side the corner coordinate is
  multiplied by `Surface.cornerUnit`.
* `Surface.exists_cornerCoord_eq`: every small complex number of the sector is a corner
  coordinate.
-/

open Complex

noncomputable section

namespace Surface

/-! ### The sixth root of unity -/

/-- The complex number `e^{iπ/3} = 1/2 + i √3/2`: the direction of the second side of the corner
of an equilateral triangle whose first side is the positive real axis. -/
def cornerUnit : ℂ := ⟨1 / 2, √3 / 2⟩

/-- The real part of `Surface.cornerUnit` is `1 / 2`. -/
@[simp] theorem cornerUnit_re : cornerUnit.re = 1 / 2 := rfl

/-- The imaginary part of `Surface.cornerUnit` is `√3 / 2`. -/
@[simp] theorem cornerUnit_im : cornerUnit.im = √3 / 2 := rfl

/-- The square of `√3` is `3`. -/
theorem sqrt_three_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The number `√3` is positive. -/
theorem sqrt_three_pos : 0 < √3 := Real.sqrt_pos.2 (by norm_num)

/-- The number `Surface.cornerUnit` is `e^{iπ/3}`. -/
theorem cornerUnit_eq_exp : cornerUnit = exp ((Real.pi / 3 : ℝ) * I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;> simp

/-- The number `Surface.cornerUnit` has norm `1`. -/
theorem norm_cornerUnit : ‖cornerUnit‖ = 1 := by
  rw [cornerUnit_eq_exp, norm_exp_ofReal_mul_I]

/-- The number `Surface.cornerUnit` is not zero. -/
theorem cornerUnit_ne_zero : cornerUnit ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_cornerUnit]
  exact one_ne_zero

/-- The argument of `Surface.cornerUnit` is `π / 3`. -/
theorem arg_cornerUnit : arg cornerUnit = Real.pi / 3 := by
  rw [cornerUnit_eq_exp, Complex.exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The number `Surface.cornerUnit` is a root of `X ^ 2 - X + 1`. -/
theorem cornerUnit_mul_self : cornerUnit * cornerUnit = cornerUnit - 1 := by
  apply Complex.ext
  · simp only [mul_re, cornerUnit_re, cornerUnit_im, sub_re, one_re]
    nlinarith [sqrt_three_mul_self]
  · simp only [mul_im, cornerUnit_re, cornerUnit_im, sub_im, one_im]
    ring

/-! ### The corner coordinates -/

/-- The complex coordinate of the point `x` of the triangle in the corner at the vertex `i`: the
vertex `i` is at `0`, the side from the vertex `i` to the vertex `i + 1` along the positive real
axis and the side from `i` to `i + 2` along the half-line of `e^{iπ/3}`. -/
def cornerCoord (i : Fin 3) (x : Fin 3 → ℝ) : ℂ :=
  x (i + 1) + x (i + 2) * cornerUnit

/-- The real part of the corner coordinate at the vertex `i` is `x (i + 1) + x (i + 2) / 2`. -/
@[simp] theorem cornerCoord_re (i : Fin 3) (x : Fin 3 → ℝ) :
    (cornerCoord i x).re = x (i + 1) + x (i + 2) / 2 := by
  simp [cornerCoord]
  ring

/-- The imaginary part of the corner coordinate at the vertex `i` is `x (i + 2) * (√3 / 2)`. -/
@[simp] theorem cornerCoord_im (i : Fin 3) (x : Fin 3 → ℝ) :
    (cornerCoord i x).im = x (i + 2) * (√3 / 2) := by
  simp [cornerCoord]

/-- The square of the modulus of a corner coordinate. -/
theorem normSq_cornerCoord (i : Fin 3) (x : Fin 3 → ℝ) :
    normSq (cornerCoord i x) = x (i + 1) ^ 2 + x (i + 1) * x (i + 2) + x (i + 2) ^ 2 := by
  rw [normSq_apply, cornerCoord_re, cornerCoord_im]
  nlinarith [sqrt_three_mul_self]

/-- The squared norm of the corner coordinate at the vertex `i` is `x (i + 1) ^ 2 + x (i + 1) * x (i
+ 2) + x (i + 2) ^ 2`. -/
theorem sq_norm_cornerCoord (i : Fin 3) (x : Fin 3 → ℝ) :
    ‖cornerCoord i x‖ ^ 2 = x (i + 1) ^ 2 + x (i + 1) * x (i + 2) + x (i + 2) ^ 2 := by
  rw [Complex.sq_norm, normSq_cornerCoord]

/-- The corner coordinates depend continuously on the point. -/
theorem continuous_cornerCoord (i : Fin 3) : Continuous (cornerCoord i) := by
  unfold cornerCoord
  fun_prop

/-- In `Fin 3`, `i + 1 + 2 = i`. -/
theorem add_one_add_two (i : Fin 3) : i + 1 + 2 = i := by fin_cases i <;> rfl

/-- In `Fin 3`, `i + 1 + 1 = i + 2`. -/
theorem add_one_add_one (i : Fin 3) : i + 1 + 1 = i + 2 := by fin_cases i <;> rfl

/-- In `Fin 3`, `i + 2 + 1 = i`. -/
theorem add_two_add_one (i : Fin 3) : i + 2 + 1 = i := by fin_cases i <;> rfl

/-- In `Fin 3`, `i + 2 + 2 = i + 1`. -/
theorem add_two_add_two (i : Fin 3) : i + 2 + 2 = i + 1 := by fin_cases i <;> rfl

/-- Every element of `Fin 3` is `i`, `i + 1` or `i + 2`. -/
theorem eq_or_eq_add_one_or_eq_add_two (i j : Fin 3) : j = i ∨ j = i + 1 ∨ j = i + 2 := by
  fin_cases i <;> fin_cases j <;> simp

section Triangle

variable {x : Fin 3 → ℝ} (hx : x ∈ idealTriangle) (i : Fin 3)

include hx

/-- The two coordinates of a point of the ideal triangle at the vertices other than `i` are not
both zero. -/
theorem idealTriangle_add_pos : 0 < x (i + 1) + x (i + 2) := by
  have hs := idealTriangle_sum hx i
  have h1 := idealTriangle_lt_one hx i
  linarith

/-- The corner coordinate of a point of the ideal triangle has positive real part. -/
theorem cornerCoord_re_pos : 0 < (cornerCoord i x).re := by
  rw [cornerCoord_re]
  have h := idealTriangle_add_pos hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  rcases h2.eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    linarith
  · linarith

/-- The corner coordinate of a point of the ideal triangle has non-negative imaginary part. -/
theorem cornerCoord_im_nonneg : 0 ≤ (cornerCoord i x).im := by
  rw [cornerCoord_im]
  exact mul_nonneg (idealTriangle_nonneg hx (i + 2)) (by positivity)

/-- The corner coordinate of a point of the ideal triangle is not zero: the vertex is not a point
of the ideal triangle. -/
theorem cornerCoord_ne_zero : cornerCoord i x ≠ 0 := fun h => by
  have := cornerCoord_re_pos hx i
  rw [h] at this
  simp at this

/-- The argument of the corner coordinate of a point of the ideal triangle is non-negative. -/
theorem arg_cornerCoord_nonneg : 0 ≤ arg (cornerCoord i x) :=
  arg_nonneg_iff.2 (cornerCoord_im_nonneg hx i)

/-- The argument of the corner coordinate vanishes exactly on the side from the vertex `i` to the
vertex `i + 1`. -/
theorem arg_cornerCoord_eq_zero_iff : arg (cornerCoord i x) = 0 ↔ x (i + 2) = 0 := by
  rw [arg_eq_zero_iff, cornerCoord_im]
  constructor
  · rintro ⟨-, h⟩
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · have := sqrt_three_pos
      linarith
  · intro h
    exact ⟨(cornerCoord_re_pos hx i).le, by rw [h, zero_mul]⟩

omit hx in
/-- The corner coordinate of a point of the triangle is `Surface.cornerUnit` times a number of
the lower right quadrant. -/
theorem cornerCoord_eq_cornerUnit_mul :
    cornerCoord i x =
      cornerUnit * (⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ : ℂ) := by
  apply Complex.ext
  · rw [cornerCoord_re, mul_re, cornerUnit_re, cornerUnit_im]
    linear_combination (-(1 / 4) * x (i + 1)) * sqrt_three_mul_self
  · rw [cornerCoord_im, mul_im, cornerUnit_re, cornerUnit_im]
    ring

/-- A complex number whose product with `Surface.cornerUnit` is a corner coordinate of a point of
the ideal triangle has positive real part. -/
theorem re_pos_of_cornerUnit_mul_eq {u : ℂ} (h : cornerUnit * u = cornerCoord i x) :
    0 < u.re := by
  rw [cornerCoord_eq_cornerUnit_mul i] at h
  rw [mul_left_cancel₀ cornerUnit_ne_zero h]
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  have h3 := idealTriangle_add_pos hx i
  change 0 < x (i + 2) + x (i + 1) / 2
  rcases h1.eq_or_lt with h0 | h0
  · rw [← h0] at h3 ⊢
    linarith
  · linarith

/-- The argument of the corner coordinate of a point of the ideal triangle, in terms of the
argument of its quotient by `Surface.cornerUnit`. -/
theorem arg_cornerCoord_eq :
    arg (cornerCoord i x) = Real.pi / 3 +
      arg (⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ : ℂ) := by
  set w : ℂ := ⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ with hw
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  have h := idealTriangle_add_pos hx i
  have hre : 0 < w.re := by
    change 0 < x (i + 2) + x (i + 1) / 2
    rcases h1.eq_or_lt with h0 | h0
    · rw [← h0] at h ⊢
      linarith
    · linarith
  have hw0 : w ≠ 0 := fun h0 => by rw [h0] at hre; simp at hre
  have habs : |arg w| < Real.pi / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
  rw [cornerCoord_eq_cornerUnit_mul i, ← arg_cornerUnit]
  refine (arg_mul_eq_add_arg_iff cornerUnit_ne_zero hw0).2 ?_
  rw [arg_cornerUnit]
  have := abs_lt.1 habs
  constructor <;> linarith [Real.pi_pos]

/-- The argument of the corner coordinate of a point of the ideal triangle is at most `π / 3`. -/
theorem arg_cornerCoord_le : arg (cornerCoord i x) ≤ Real.pi / 3 := by
  rw [arg_cornerCoord_eq hx i]
  have h1 := idealTriangle_nonneg hx (i + 1)
  have : arg (⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ : ℂ) ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have : 0 ≤ -(x (i + 1) * (√3 / 2)) := arg_nonneg_iff.1 hcon.le
    have h3 := sqrt_three_pos
    have h4 : x (i + 1) * (√3 / 2) ≤ 0 := by linarith
    have h5 : x (i + 1) = 0 := by
      by_contra h6
      have : 0 < x (i + 1) * (√3 / 2) := mul_pos (lt_of_le_of_ne h1 (Ne.symm h6)) (by positivity)
      linarith
    have h6 : (⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ : ℂ) = (x (i + 2) : ℝ) := by
      apply Complex.ext <;> simp [h5]
    rw [h6, arg_ofReal_of_nonneg (idealTriangle_nonneg hx (i + 2))] at hcon
    exact lt_irrefl _ hcon
  linarith

/-- The argument of the corner coordinate is `π / 3` exactly on the side from the vertex `i` to
the vertex `i + 2`. -/
theorem arg_cornerCoord_eq_iff : arg (cornerCoord i x) = Real.pi / 3 ↔ x (i + 1) = 0 := by
  rw [arg_cornerCoord_eq hx i]
  have h3 := sqrt_three_pos
  constructor
  · intro h
    have h0 : arg (⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ : ℂ) = 0 := by
      linarith
    have : -(x (i + 1) * (√3 / 2)) = 0 := (arg_eq_zero_iff.1 h0).2
    have h4 : x (i + 1) * (√3 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h | h
    · exact h
    · linarith
  · intro h
    have h6 : (⟨x (i + 2) + x (i + 1) / 2, -(x (i + 1) * (√3 / 2))⟩ : ℂ) = (x (i + 2) : ℝ) := by
      apply Complex.ext <;> simp [h]
    rw [h6, arg_ofReal_of_nonneg (idealTriangle_nonneg hx (i + 2)), add_zero]

/-- The modulus of the corner coordinate at `i` is at most `1 - x i`. -/
theorem norm_cornerCoord_le : ‖cornerCoord i x‖ ≤ 1 - x i := by
  have hs := idealTriangle_sum hx i
  have h0 := idealTriangle_lt_one hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  rw [← sq_le_sq₀ (norm_nonneg _) (by linarith), sq_norm_cornerCoord]
  nlinarith [mul_nonneg h1 h2]

/-- A point of the ideal triangle whose corner coordinate at `i` has modulus less than `1 / 4`
has its barycentric coordinate at `i` larger than `1 / 2`. -/
theorem lt_of_norm_cornerCoord_lt (h : ‖cornerCoord i x‖ < 1 / 4) : 1 / 2 < x i := by
  have hs := idealTriangle_sum hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  have h3 : ‖cornerCoord i x‖ ^ 2 < (1 / 4) ^ 2 :=
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).2 h
  rw [sq_norm_cornerCoord] at h3
  by_contra hcon
  push Not at hcon
  nlinarith [sq_nonneg (x (i + 1) - x (i + 2))]

/-- A point of the ideal triangle with `1 / 2 < x i` has its corner coordinates at the two other
vertices of modulus larger than `1 / 2`. -/
theorem lt_norm_cornerCoord_of_lt (h : 1 / 2 < x i) {j : Fin 3} (hj : j ≠ i) :
    1 / 2 < ‖cornerCoord j x‖ := by
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  rw [← sq_lt_sq₀ (by norm_num) (norm_nonneg _), sq_norm_cornerCoord]
  rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
  · exact absurd rfl hj
  · rw [add_one_add_one, add_one_add_two]
    nlinarith [mul_nonneg h2 (le_trans (by norm_num) h.le : (0 : ℝ) ≤ x i)]
  · rw [add_two_add_one, add_two_add_two]
    nlinarith [mul_nonneg h1 (le_trans (by norm_num) h.le : (0 : ℝ) ≤ x i)]

/-- A point of the ideal triangle has at most one barycentric coordinate larger than `1 / 2`. -/
theorem eq_of_half_lt {j : Fin 3} (hi : 1 / 2 < x i) (hj : 1 / 2 < x j) : i = j := by
  have hs := idealTriangle_sum hx i
  have h1 := idealTriangle_nonneg hx (i + 1)
  have h2 := idealTriangle_nonneg hx (i + 2)
  rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
  · rfl
  · linarith
  · linarith

end Triangle

/-- Two points of the plane of the triangle with the same corner coordinate at `i` are equal. -/
theorem eq_of_cornerCoord_eq {x y : Fin 3 → ℝ} (i : Fin 3)
    (hx : x i + x (i + 1) + x (i + 2) = 1) (hy : y i + y (i + 1) + y (i + 2) = 1)
    (h : cornerCoord i x = cornerCoord i y) : x = y := by
  have h3 := sqrt_three_pos
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  rw [cornerCoord_im, cornerCoord_im] at him
  rw [cornerCoord_re, cornerCoord_re] at hre
  have e2 : x (i + 2) = y (i + 2) := mul_right_cancel₀ (by positivity) him
  have e1 : x (i + 1) = y (i + 1) := by linarith
  have e0 : x i = y i := by linarith
  funext j
  rcases eq_or_eq_add_one_or_eq_add_two i j with rfl | rfl | rfl
  · exact e0
  · exact e1
  · exact e2

/-! ### Corner coordinates on a side -/

/-- On the side `k`, the corner coordinate at the vertex `k` is the real number `x (k + 1)`. -/
theorem cornerCoord_of_side {x : Fin 3 → ℝ} {k : Fin 3} (h : x (k + 2) = 0) :
    cornerCoord k x = x (k + 1) := by
  simp [cornerCoord, h]

/-- On the side `k`, the corner coordinate at the vertex `k + 1` is `x k` times
`Surface.cornerUnit`. -/
theorem cornerCoord_add_one_of_side {x : Fin 3 → ℝ} {k : Fin 3} (h : x (k + 2) = 0) :
    cornerCoord (k + 1) x = x k * cornerUnit := by
  simp [cornerCoord, add_one_add_one, add_one_add_two, h]

/-! ### Corner coordinates in the coordinates adapted to a side -/

/-- The barycentric coordinates of `Surface.sidePoint k w` add up to one. -/
theorem sidePoint_sum_cyclic (k : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) (i : Fin 3) :
    sidePoint k w i + sidePoint k w (i + 1) + sidePoint k w (i + 2) = 1 := by
  rcases eq_or_eq_add_one_or_eq_add_two k i with rfl | rfl | rfl
  · rw [sidePoint_self, sidePoint_add_one, sidePoint_add_two]
    ring
  · rw [add_one_add_one, add_one_add_two, sidePoint_self, sidePoint_add_one, sidePoint_add_two]
    ring
  · rw [add_two_add_one, add_two_add_two, sidePoint_self, sidePoint_add_one, sidePoint_add_two]
    ring

/-- The corner coordinate at the vertex `k` in the coordinates adapted to the side `k`. -/
theorem cornerCoord_sidePoint (k : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    cornerCoord k (sidePoint k w) = (-w 1 : ℝ) + (w 0 : ℝ) * cornerUnit := by
  rw [cornerCoord, sidePoint_add_one, sidePoint_add_two]

/-- The corner coordinate at the vertex `k + 1` in the coordinates adapted to the side `k`. -/
theorem cornerCoord_add_one_sidePoint (k : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    cornerCoord (k + 1) (sidePoint k w) = (w 0 : ℝ) + (1 - w 0 + w 1 : ℝ) * cornerUnit := by
  rw [cornerCoord, add_one_add_one, add_one_add_two, sidePoint_add_two, sidePoint_self]

/-- **Across a side the corner coordinate turns by `π / 3`.**  The point with adapted coordinates
`w` on one side of an edge and the point with the coordinates `edgeFlip w` on the other side are
the two continuations of one point of the unfolded picture; the corner coordinate of the second at
the vertex `l + 1` is `Surface.cornerUnit` times the corner coordinate of the first at the vertex
`k`. -/
theorem cornerCoord_add_one_sidePoint_edgeFlip (k l : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    cornerCoord (l + 1) (sidePoint l (edgeFlip w)) =
      cornerUnit * cornerCoord k (sidePoint k w) := by
  rw [cornerCoord_add_one_sidePoint, cornerCoord_sidePoint, edgeFlip_zero, edgeFlip_one, mul_add,
    ← mul_assoc, mul_comm cornerUnit (w 0 : ℂ), mul_assoc, cornerUnit_mul_self]
  push_cast
  ring

/-- The corner coordinate at the vertex `k + 1` on one side of an edge is `Surface.cornerUnit`
times the corner coordinate at the vertex `l` of the corresponding point on the other side. -/
theorem cornerCoord_add_one_sidePoint_eq (k l : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    cornerCoord (k + 1) (sidePoint k w) =
      cornerUnit * cornerCoord l (sidePoint l (edgeFlip w)) := by
  have h := cornerCoord_add_one_sidePoint_edgeFlip l k (edgeFlip w)
  rwa [edgeFlip_edgeFlip] at h

/-- The corner coordinate at the vertex `i`, read in the Euclidean plane, as a function of the
coordinates adapted to the side `i + 1`. -/
def cornerAffine (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[1 - v 0 + v 1 / 2, -(√3 / 2) * v 1]

/-- The map `Surface.cornerAffine` is affine with linear part of positive determinant. -/
theorem isPosAffine_cornerAffine : IsPosAffine cornerAffine := by
  refine ⟨!![-1, 1 / 2; 0, -(√3 / 2)], !₂[1, 0], ?_, fun u => ?_⟩
  · simp only [Matrix.det_fin_two_of]
    have := sqrt_three_pos
    nlinarith
  · ext i
    fin_cases i
    · simp [cornerAffine, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
      ring
    · simp [cornerAffine, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]

/-- The corner coordinate at the vertex `i`, read in the Euclidean plane, is
`Surface.cornerAffine` of the coordinates adapted to the side `i + 1`. -/
theorem repr_cornerCoord (i : Fin 3) {x : Fin 3 → ℝ} (hx : x i + x (i + 1) + x (i + 2) = 1) :
    Complex.orthonormalBasisOneI.repr (cornerCoord i x) = cornerAffine (sideCoord (i + 1) x) := by
  ext j
  fin_cases j
  · simp [cornerAffine, add_one_add_two, add_one_add_one]
    linarith
  · simp [cornerAffine, add_one_add_two, add_one_add_one]
    ring

/-- The corner coordinate at a vertex of a point given by coordinates adapted to a side is, read
in the Euclidean plane, an affine function of these coordinates with linear part of positive
determinant. -/
theorem isPosAffine_repr_cornerCoord_sidePoint (i k : Fin 3) :
    IsPosAffine fun w => Complex.orthonormalBasisOneI.repr (cornerCoord i (sidePoint k w)) := by
  have h : (fun w => Complex.orthonormalBasisOneI.repr (cornerCoord i (sidePoint k w))) =
      fun w => cornerAffine (sideCoord (i + 1) (sidePoint k w)) :=
    funext fun w => repr_cornerCoord i (sidePoint_sum_cyclic k w i)
  rw [h]
  exact isPosAffine_cornerAffine.comp (isPosAffine_sideCoord_sidePoint (i + 1) k)

/-! ### The point with a given corner coordinate -/

/-- The point of the plane of the triangle whose corner coordinate at the vertex `i` is `u`. -/
def cornerPoint (i : Fin 3) (u : ℂ) : Fin 3 → ℝ :=
  fun j => if j = i + 1 then u.re - u.im / √3 else if j = i + 2 then 2 * u.im / √3
    else 1 - u.re - u.im / √3

/-- The coordinate number `i + 1` of the point with corner coordinate `u` at the vertex `i` is `u.re
- u.im / √3`. -/
@[simp] theorem cornerPoint_add_one (i : Fin 3) (u : ℂ) :
    cornerPoint i u (i + 1) = u.re - u.im / √3 := by
  simp [cornerPoint]

/-- The coordinate number `i + 2` of the point with corner coordinate `u` at the vertex `i` is `2 *
u.im / √3`. -/
@[simp] theorem cornerPoint_add_two (i : Fin 3) (u : ℂ) :
    cornerPoint i u (i + 2) = 2 * u.im / √3 := by
  have : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  simp [cornerPoint, this]

/-- The coordinate number `i` of the point with corner coordinate `u` at the vertex `i` is `1 - u.re
- u.im / √3`. -/
@[simp] theorem cornerPoint_self (i : Fin 3) (u : ℂ) :
    cornerPoint i u i = 1 - u.re - u.im / √3 := by
  have h1 : i ≠ i + 1 := by fin_cases i <;> decide
  have h2 : i ≠ i + 2 := by fin_cases i <;> decide
  simp [cornerPoint, h1, h2]

/-- The corner coordinate of `Surface.cornerPoint i u` at the vertex `i` is `u`. -/
@[simp] theorem cornerCoord_cornerPoint (i : Fin 3) (u : ℂ) :
    cornerCoord i (cornerPoint i u) = u := by
  have h3 := sqrt_three_pos
  apply Complex.ext
  · rw [cornerCoord_re, cornerPoint_add_one, cornerPoint_add_two]
    ring
  · rw [cornerCoord_im, cornerPoint_add_two]
    field_simp

/-- A non-zero complex number of modulus less than `1 / 4` whose argument is between `0` and
`π / 3` is the corner coordinate at the vertex `i` of a point of the ideal triangle. -/
theorem cornerPoint_mem_idealTriangle (i : Fin 3) {u : ℂ} (hu : u ≠ 0) (h0 : 0 ≤ arg u)
    (h1 : arg u ≤ Real.pi / 3) (hn : ‖u‖ < 1 / 4) : cornerPoint i u ∈ idealTriangle := by
  have h3 := sqrt_three_pos
  have h3' := sqrt_three_mul_self
  have him : 0 ≤ u.im := arg_nonneg_iff.1 h0
  -- the quotient of `u` by `cornerUnit` has non-positive imaginary part
  have hq : u.im ≤ √3 * u.re := by
    have hc : (starRingEnd ℂ) cornerUnit ≠ 0 := (map_ne_zero _).2 cornerUnit_ne_zero
    have harg : arg ((starRingEnd ℂ) cornerUnit) = -(Real.pi / 3) := by
      rw [arg_conj, arg_cornerUnit, if_neg (by linarith [Real.pi_pos])]
    have hmul : arg ((starRingEnd ℂ) cornerUnit * u) = -(Real.pi / 3) + arg u := by
      rw [← harg]
      refine (arg_mul_eq_add_arg_iff hc hu).2 ?_
      rw [harg]
      constructor <;> linarith [Real.pi_pos]
    have hle : arg ((starRingEnd ℂ) cornerUnit * u) ≤ 0 := by rw [hmul]; linarith
    have hnot : ¬ 0 < ((starRingEnd ℂ) cornerUnit * u).im := by
      intro hpos
      have h5 : ((starRingEnd ℂ) cornerUnit * u).im = 0 := by
        have h6 : arg ((starRingEnd ℂ) cornerUnit * u) = 0 :=
          le_antisymm hle (arg_nonneg_iff.2 hpos.le)
        exact (arg_eq_zero_iff.1 h6).2
      linarith
    simp only [mul_im, conj_re, conj_im, cornerUnit_re, cornerUnit_im] at hnot
    nlinarith
  have hre : u.re ≤ ‖u‖ := re_le_norm u
  have him' : u.im ≤ ‖u‖ := im_le_norm u
  have hre0 : 0 ≤ u.re := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hdiv : u.im / √3 ≤ u.re := by
    rw [div_le_iff₀ h3]
    linarith
  have hdiv0 : 0 ≤ u.im / √3 := div_nonneg him h3.le
  have hdiv1 : u.im / √3 ≤ u.im := by
    rw [div_le_iff₀ h3]
    have : (1 : ℝ) ≤ √3 := by
      rw [show (1 : ℝ) = √1 by simp]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hpos : 0 < u.re + u.im / √3 := by
    rcases hre0.eq_or_lt with h | h
    · have : u.im = 0 := by
        have h7 : u.im / √3 = 0 := le_antisymm (by linarith) hdiv0
        rcases div_eq_zero_iff.1 h7 with h8 | h8
        · exact h8
        · linarith
      exact absurd (Complex.ext h.symm this) hu
    · linarith
  have key : ∀ j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := eq_or_eq_add_one_or_eq_add_two i
  have e2 : 2 * u.im / √3 = 2 * (u.im / √3) := by ring
  refine ⟨⟨fun j => ?_, ?_⟩, fun j => ?_⟩
  · rcases key j with rfl | rfl | rfl
    · rw [cornerPoint_self]; linarith
    · rw [cornerPoint_add_one]; linarith
    · rw [cornerPoint_add_two, e2]; linarith
  · have : ∑ j, cornerPoint i u j
        = cornerPoint i u i + cornerPoint i u (i + 1) + cornerPoint i u (i + 2) := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> simp <;> ring
    rw [this, cornerPoint_self, cornerPoint_add_one, cornerPoint_add_two]
    ring
  · rcases key j with rfl | rfl | rfl
    · rw [cornerPoint_self]; intro h; linarith
    · rw [cornerPoint_add_one]; intro h; linarith
    · rw [cornerPoint_add_two, e2]; intro h; linarith

/-- Every non-zero complex number of modulus less than `1 / 4` with argument between `0` and
`π / 3` is the corner coordinate at the vertex `i` of a point of the ideal triangle. -/
theorem exists_cornerCoord_eq (i : Fin 3) {u : ℂ} (hu : u ≠ 0) (h0 : 0 ≤ arg u)
    (h1 : arg u ≤ Real.pi / 3) (hn : ‖u‖ < 1 / 4) :
    ∃ x : idealTriangle, cornerCoord i x = u :=
  ⟨⟨cornerPoint i u, cornerPoint_mem_idealTriangle i hu h0 h1 hn⟩, cornerCoord_cornerPoint i u⟩

end Surface

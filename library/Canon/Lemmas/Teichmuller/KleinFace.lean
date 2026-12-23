/-
Ideal triangles of the upper half-plane parametrised through positive definite quadratic forms:
the Klein model of the hyperbolic plane.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Canon.Lemmas.Teichmuller.ShearTriangle

/-!
# Klein parametrisations of ideal triangles

A positive definite quadratic form `A u² + 2 B u v + C v²` has one root of `C z² - 2 B z + A` in
the upper half-plane, the point `z = (B + i √(A C - B²)) / C`; proportional forms give the same
point, and this identifies the upper half-plane with the positive definite forms up to scale:
the Klein model, in which the geodesics are segments.  A form of rank one, the square of the
linear form given by a vector `(p, q)`, corresponds to the point `p / q` of the real line, or to
`∞` when `q = 0`.  The group `SL(2, ℝ)` acts on the forms by `M ↦ g M gᵀ`, and the
correspondence carries this action to the action by Möbius transformations.

Three vectors `P 0, P 1, P 2` of the plane, no two of them proportional, give three points at
infinity, and the forms `∑ y i (P i)²` with barycentric coordinates `y` fill the ideal triangle
with these vertices: the side of the triangle from the vertex `k` to the vertex `k + 1` is the
geodesic between the corresponding points at infinity, and its parametrisation depends only on
the two vectors `P k` and `P (k + 1)`, up to sign.

## Main definitions and statements

* `Teichmuller.kleinPoint A B C`: the point of the form with coefficients `A, B, C`;
  `Teichmuller.eq_kleinPoint_iff`: it is the point `z` with `C re z = B` and `C |z|² = A`.
* `Teichmuller.sl2_smul_re_mul`, `Teichmuller.sl2_smul_normSq_mul`: the real part and the squared
  modulus of the image of a point under a Möbius transformation.
* `Teichmuller.kleinTri U V W a b c`: the point with weights `a, b, c` of the ideal triangle given
  by the vectors `U, V, W`; `Teichmuller.smul_kleinTri`: a Möbius transformation carries it to
  the point with the same weights of the triangle given by the transformed vectors.
* `Teichmuller.stdTri a b c`, `Teichmuller.stdFace w hw k`: the triangle of the vectors `(0, 1)`,
  `(1, 0)`, `(-1, 1)`, with vertices `0, ∞, -1`, and its parametrisation by the ideal triangle of
  barycentric coordinates, for positive weights `w` of the vertices, which puts the vertex `k` at
  `0`, the vertex `k + 1` at `∞` and the vertex `k + 2` at `-1`.
* `Teichmuller.stdFace_sideFn`, `Teichmuller.stdFace_injective`, `Teichmuller.range_stdFace`,
  `Teichmuller.tendsto_stdFace_zero`,
  `Teichmuller.tendsto_stdFace_im_atTop`, `Teichmuller.tendsto_stdFace_neg_one`: this
  parametrisation is a continuous bijection onto the closed ideal triangle with vertices
  `-1, 0, ∞`, with the three expected limits at the missing vertices.
* `Teichmuller.triNorm U V W h`, `Teichmuller.triNorm_smul_kleinTri`: the matrix of `SL(2, ℝ)`
  that moves the triangle of three vectors to the standard triangle, and the weights that it
  gives to the vertices.
* `Teichmuller.triNorm_smul_eq_neg_div`: two triangles of forms with a common side differ, in
  their normal positions, by the transformation `z ↦ - x / z`, where `x` is a cross-ratio of
  determinants.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-! ### Points of the upper half-plane as quadratic forms -/

/-- The point `(B + i √(A C - B²)) / C` of the upper half-plane that corresponds to the positive
definite quadratic form with coefficients `A, B, C`. -/
noncomputable def kleinPoint (A B C : ℝ) : ℂ :=
  ⟨B / C, Real.sqrt (A * C - B ^ 2) / C⟩

/-- The point of a quadratic form with `C > 0` and `A C - B² > 0` lies in the upper half-plane. -/
theorem kleinPoint_im_pos {A B C : ℝ} (hC : 0 < C) (hΔ : 0 < A * C - B ^ 2) :
    0 < (kleinPoint A B C).im :=
  div_pos (Real.sqrt_pos.2 hΔ) hC

/-- A point `z` of the upper half-plane is the point of the form with coefficients `A, B, C`
exactly when `C re z = B` and `C |z|² = A`. -/
theorem eq_kleinPoint_iff {A B C : ℝ} (hC : 0 < C) (z : ℍ) :
    (z : ℂ) = kleinPoint A B C ↔ C * (z : ℂ).re = B ∧ C * Complex.normSq (z : ℂ) = A := by
  have him : 0 < (z : ℂ).im := z.coe_im_pos
  constructor
  · intro h
    have hre : (z : ℂ).re = B / C := by rw [h]; rfl
    have him' : (z : ℂ).im = Real.sqrt (A * C - B ^ 2) / C := by rw [h]; rfl
    have hs : 0 < Real.sqrt (A * C - B ^ 2) := by
      rw [him'] at him
      have := mul_pos him hC
      rwa [div_mul_cancel₀ _ hC.ne'] at this
    have hΔ : 0 < A * C - B ^ 2 := Real.sqrt_pos.1 hs
    refine ⟨by rw [hre]; field_simp, ?_⟩
    rw [Complex.normSq_apply, hre, him']
    have hsq := Real.sq_sqrt hΔ.le
    generalize Real.sqrt (A * C - B ^ 2) = s at hsq
    field_simp
    linarith
  · rintro ⟨h1, h2⟩
    have hre : (z : ℂ).re = B / C := by rw [← h1]; field_simp
    have hn : Complex.normSq (z : ℂ) = A / C := by rw [← h2]; field_simp
    rw [Complex.normSq_apply, hre] at hn
    have him2 : ((z : ℂ).im * C) ^ 2 = A * C - B ^ 2 := by
      have : (z : ℂ).im * (z : ℂ).im = A / C - B / C * (B / C) := by linarith
      have e : ((z : ℂ).im * C) ^ 2 = (z : ℂ).im * (z : ℂ).im * C ^ 2 := by ring
      rw [e, this]
      field_simp
    have him' : (z : ℂ).im = Real.sqrt (A * C - B ^ 2) / C := by
      rw [← him2, Real.sqrt_sq (mul_pos him hC).le, mul_div_assoc, div_self hC.ne', mul_one]
    exact Complex.ext hre him'

/-- The denominator of a Möbius transformation at a point of the upper half-plane, squared in
modulus, in terms of the real part and the squared modulus of the point. -/
theorem sl2_denom_normSq (g : SL(2, ℝ)) (z : ℍ) :
    Complex.normSq (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) =
      g 1 0 ^ 2 * Complex.normSq (z : ℂ) + 2 * g 1 0 * g 1 1 * (z : ℂ).re + g 1 1 ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  ring

/-- The real part of the image of a point under a Möbius transformation. -/
theorem sl2_smul_re_mul (g : SL(2, ℝ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ).re *
        (g 1 0 ^ 2 * Complex.normSq (z : ℂ) + 2 * g 1 0 * g 1 1 * (z : ℂ).re + g 1 1 ^ 2) =
      g 0 0 * g 1 0 * Complex.normSq (z : ℂ) + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * (z : ℂ).re +
        g 0 1 * g 1 1 := by
  have hd := sl2_denom_ne_zero g z
  have hn : Complex.normSq (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) ≠ 0 :=
    fun h => hd (Complex.normSq_eq_zero.1 h)
  rw [← sl2_denom_normSq, sl2_smul_coe, Complex.div_re, ← add_div, div_mul_cancel₀ _ hn]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  ring

/-- The squared modulus of the image of a point under a Möbius transformation. -/
theorem sl2_smul_normSq_mul (g : SL(2, ℝ)) (z : ℍ) :
    Complex.normSq ((g • z : ℍ) : ℂ) *
        (g 1 0 ^ 2 * Complex.normSq (z : ℂ) + 2 * g 1 0 * g 1 1 * (z : ℂ).re + g 1 1 ^ 2) =
      g 0 0 ^ 2 * Complex.normSq (z : ℂ) + 2 * g 0 0 * g 0 1 * (z : ℂ).re + g 0 1 ^ 2 := by
  have hd := sl2_denom_ne_zero g z
  have hn : Complex.normSq (((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ)) ≠ 0 :=
    fun h => hd (Complex.normSq_eq_zero.1 h)
  rw [← sl2_denom_normSq, sl2_smul_coe, map_div₀, div_mul_cancel₀ _ hn]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
  ring

/-! ### Triangles of forms -/

/-- The determinant of two vectors of the plane. -/
def vecDet (U V : ℝ × ℝ) : ℝ :=
  U.1 * V.2 - U.2 * V.1

/-- The image of a vector of the plane under a matrix of `SL(2, ℝ)`. -/
def mobVec (g : SL(2, ℝ)) (V : ℝ × ℝ) : ℝ × ℝ :=
  (g 0 0 * V.1 + g 0 1 * V.2, g 1 0 * V.1 + g 1 1 * V.2)

/-- A matrix of `SL(2, ℝ)` preserves the determinant of two vectors. -/
theorem vecDet_mobVec (g : SL(2, ℝ)) (U V : ℝ × ℝ) :
    vecDet (mobVec g U) (mobVec g V) = vecDet U V := by
  have h := sl2_det g
  simp only [vecDet, mobVec]
  linear_combination (U.1 * V.2 - U.2 * V.1) * h

/-- The point of the upper half-plane given by the quadratic form
`a (U)² + b (V)² + c (W)²`, where `(U)²` is the square of the linear form of the vector `U`: the
point with weights `a, b, c` of the ideal triangle whose vertices are the points at infinity of
the vectors `U, V, W`. -/
noncomputable def kleinTri (U V W : ℝ × ℝ) (a b c : ℝ) : ℂ :=
  kleinPoint (a * U.1 ^ 2 + b * V.1 ^ 2 + c * W.1 ^ 2)
    (a * (U.1 * U.2) + b * (V.1 * V.2) + c * (W.1 * W.2))
    (a * U.2 ^ 2 + b * V.2 ^ 2 + c * W.2 ^ 2)

/-- The discriminant of the form of a point of a triangle. -/
theorem kleinTri_disc (U V W : ℝ × ℝ) (a b c : ℝ) :
    (a * U.1 ^ 2 + b * V.1 ^ 2 + c * W.1 ^ 2) * (a * U.2 ^ 2 + b * V.2 ^ 2 + c * W.2 ^ 2) -
        (a * (U.1 * U.2) + b * (V.1 * V.2) + c * (W.1 * W.2)) ^ 2 =
      a * b * vecDet U V ^ 2 + b * c * vecDet V W ^ 2 + c * a * vecDet W U ^ 2 := by
  simp only [vecDet]
  ring

/-- The discriminant is positive when the weights are non-negative, two of them at least being
positive, and no two of the vectors are proportional. -/
theorem kleinTri_disc_pos {U V W : ℝ × ℝ} {a b c : ℝ} (hUV : vecDet U V ≠ 0)
    (hVW : vecDet V W ≠ 0) (hWU : vecDet W U ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hbc : 0 < b + c) (hca : 0 < c + a) :
    0 < a * b * vecDet U V ^ 2 + b * c * vecDet V W ^ 2 + c * a * vecDet W U ^ 2 := by
  have h1 : 0 < vecDet U V ^ 2 := by positivity
  have h2 : 0 < vecDet V W ^ 2 := by positivity
  have h3 : 0 < vecDet W U ^ 2 := by positivity
  rcases ha.lt_or_eq with ha' | ha'
  · rcases hb.lt_or_eq with hb' | hb'
    · have : 0 < a * b * vecDet U V ^ 2 := by positivity
      have : 0 ≤ b * c * vecDet V W ^ 2 := by positivity
      have : 0 ≤ c * a * vecDet W U ^ 2 := by positivity
      linarith
    · have hc' : 0 < c := by linarith
      have : 0 ≤ a * b * vecDet U V ^ 2 := by positivity
      have : 0 ≤ b * c * vecDet V W ^ 2 := by positivity
      have : 0 < c * a * vecDet W U ^ 2 := by positivity
      linarith
  · have hb' : 0 < b := by linarith
    have hc' : 0 < c := by linarith
    have : 0 ≤ a * b * vecDet U V ^ 2 := by positivity
    have : 0 < b * c * vecDet V W ^ 2 := by positivity
    have : 0 ≤ c * a * vecDet W U ^ 2 := by positivity
    linarith

/-- The last coefficient of the form of a point of a triangle is positive. -/
theorem kleinTri_last_pos {U V W : ℝ × ℝ} {a b c : ℝ} (hUV : vecDet U V ≠ 0)
    (hVW : vecDet V W ≠ 0) (hWU : vecDet W U ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hbc : 0 < b + c) (hca : 0 < c + a) :
    0 < a * U.2 ^ 2 + b * V.2 ^ 2 + c * W.2 ^ 2 := by
  have hΔ := kleinTri_disc_pos hUV hVW hWU ha hb hc hab hbc hca
  rw [← kleinTri_disc] at hΔ
  have h0 : 0 ≤ a * U.2 ^ 2 + b * V.2 ^ 2 + c * W.2 ^ 2 := by positivity
  rcases h0.lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero, zero_sub] at hΔ
    nlinarith [sq_nonneg (a * (U.1 * U.2) + b * (V.1 * V.2) + c * (W.1 * W.2))]

/-- The points of a triangle of forms lie in the upper half-plane. -/
theorem kleinTri_im_pos {U V W : ℝ × ℝ} {a b c : ℝ} (hUV : vecDet U V ≠ 0)
    (hVW : vecDet V W ≠ 0) (hWU : vecDet W U ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hbc : 0 < b + c) (hca : 0 < c + a) :
    0 < (kleinTri U V W a b c).im := by
  refine kleinPoint_im_pos (kleinTri_last_pos hUV hVW hWU ha hb hc hab hbc hca) ?_
  rw [kleinTri_disc]
  exact kleinTri_disc_pos hUV hVW hWU ha hb hc hab hbc hca

/-- The vertices of a triangle of forms can be permuted cyclically. -/
theorem kleinTri_rotate (U V W : ℝ × ℝ) (a b c : ℝ) :
    kleinTri U V W a b c = kleinTri V W U b c a := by
  unfold kleinTri
  congr 1 <;> ring

/-- On the side where the third weight vanishes, the point of a triangle of forms depends only on
the first two vectors, and these can be exchanged. -/
theorem kleinTri_side (U V W R : ℝ × ℝ) (a b : ℝ) :
    kleinTri U V W a b 0 = kleinTri V U R b a 0 := by
  unfold kleinTri
  congr 1 <;> ring

/-- Multiplying the vectors of a triangle of forms by numbers multiplies the weights by their
squares. -/
theorem kleinTri_smul (U V W : ℝ × ℝ) (a b c l m n : ℝ) :
    kleinTri (l * U.1, l * U.2) (m * V.1, m * V.2) (n * W.1, n * W.2) a b c =
      kleinTri U V W (l ^ 2 * a) (m ^ 2 * b) (n ^ 2 * c) := by
  unfold kleinTri
  congr 1 <;> ring

/-- A Möbius transformation carries a point of a triangle of forms to the point with the same
weights of the triangle of the transformed vectors. -/
theorem smul_kleinTri (g : SL(2, ℝ)) {U V W : ℝ × ℝ} {a b c : ℝ} (hUV : vecDet U V ≠ 0)
    (hVW : vecDet V W ≠ 0) (hWU : vecDet W U ≠ 0) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : 0 < a + b) (hbc : 0 < b + c) (hca : 0 < c + a) {z : ℍ}
    (hz : (z : ℂ) = kleinTri U V W a b c) :
    ((g • z : ℍ) : ℂ) = kleinTri (mobVec g U) (mobVec g V) (mobVec g W) a b c := by
  have hC := kleinTri_last_pos hUV hVW hWU ha hb hc hab hbc hca
  have hC' := kleinTri_last_pos (U := mobVec g U) (V := mobVec g V) (W := mobVec g W)
    (by rwa [vecDet_mobVec]) (by rwa [vecDet_mobVec]) (by rwa [vecDet_mobVec]) ha hb hc hab hbc hca
  obtain ⟨h1, h2⟩ := (eq_kleinPoint_iff hC z).1 hz
  have hre := sl2_smul_re_mul g z
  have hn := sl2_smul_normSq_mul g z
  set C := a * U.2 ^ 2 + b * V.2 ^ 2 + c * W.2 ^ 2 with hCdef
  set A := a * U.1 ^ 2 + b * V.1 ^ 2 + c * W.1 ^ 2 with hAdef
  set B := a * (U.1 * U.2) + b * (V.1 * V.2) + c * (W.1 * W.2) with hBdef
  set N := g 1 0 ^ 2 * Complex.normSq (z : ℂ) + 2 * g 1 0 * g 1 1 * (z : ℂ).re + g 1 1 ^ 2
    with hNdef
  have hCN : C * N = a * (mobVec g U).2 ^ 2 + b * (mobVec g V).2 ^ 2 + c * (mobVec g W).2 ^ 2 := by
    simp only [mobVec, hNdef, hCdef]
    have e1 : C * Complex.normSq (z : ℂ) = A := h2
    have e2 : C * (z : ℂ).re = B := h1
    simp only [hCdef, hAdef, hBdef] at e1 e2
    linear_combination g 1 0 ^ 2 * e1 + 2 * g 1 0 * g 1 1 * e2
  have hN : N ≠ 0 := by
    intro h
    rw [h, mul_zero] at hCN
    exact hC'.ne' hCN.symm
  refine (eq_kleinPoint_iff hC' (g • z)).2 ⟨?_, ?_⟩
  · rw [← hCN]
    have e : C * N * ((g • z : ℍ) : ℂ).re = C * (((g • z : ℍ) : ℂ).re * N) := by ring
    rw [e, hre]
    simp only [mobVec]
    have e1 : C * Complex.normSq (z : ℂ) = A := h2
    have e2 : C * (z : ℂ).re = B := h1
    simp only [hCdef, hAdef, hBdef] at e1 e2 ⊢
    linear_combination g 0 0 * g 1 0 * e1 + (g 0 0 * g 1 1 + g 0 1 * g 1 0) * e2
  · rw [← hCN]
    have e : C * N * Complex.normSq ((g • z : ℍ) : ℂ) =
        C * (Complex.normSq ((g • z : ℍ) : ℂ) * N) := by ring
    rw [e, hn]
    simp only [mobVec]
    have e1 : C * Complex.normSq (z : ℂ) = A := h2
    have e2 : C * (z : ℂ).re = B := h1
    simp only [hCdef, hAdef, hBdef] at e1 e2 ⊢
    linear_combination g 0 0 ^ 2 * e1 + 2 * g 0 0 * g 0 1 * e2

/-! ### The standard triangle with weights -/

/-- The point with weights `a, b, c` of the ideal triangle with vertices `0, ∞, -1`, for the
vectors `(0, 1)`, `(1, 0)` and `(-1, 1)`. -/
noncomputable def stdTri (a b c : ℝ) : ℂ :=
  kleinTri (0, 1) (1, 0) (-1, 1) a b c

/-- The point with weights `a, b, c` of the standard triangle is the point of the quadratic form
with coefficients `b + c`, `-c`, `a + c`. -/
theorem stdTri_eq (a b c : ℝ) : stdTri a b c = kleinPoint (b + c) (-c) (a + c) := by
  unfold stdTri kleinTri
  congr 1 <;> simp

/-- The point with weights `a, b, c` of the standard triangle lies in the upper half-plane, when
the weights are nonnegative and no two of them vanish together. -/
theorem stdTri_im_pos {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : 0 < a + b)
    (hbc : 0 < b + c) (hca : 0 < c + a) : 0 < (stdTri a b c).im :=
  kleinTri_im_pos (by norm_num [vecDet]) (by norm_num [vecDet]) (by norm_num [vecDet])
    ha hb hc hab hbc hca

/-- The point of a form does not change when the form is multiplied by a positive number. -/
theorem kleinPoint_smul {t : ℝ} (ht : 0 < t) (A B C : ℝ) :
    kleinPoint (t * A) (t * B) (t * C) = kleinPoint A B C := by
  unfold kleinPoint
  have e : t * A * (t * C) - (t * B) ^ 2 = t ^ 2 * (A * C - B ^ 2) := by ring
  rw [e, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  congr 1
  · rw [mul_div_mul_left _ _ ht.ne']
  · rw [mul_div_mul_left _ _ ht.ne']

/-- The point of the standard triangle does not change when the three weights are multiplied by a
positive number. -/
theorem stdTri_smul {t : ℝ} (ht : 0 < t) (a b c : ℝ) :
    stdTri (t * a) (t * b) (t * c) = stdTri a b c := by
  rw [stdTri_eq, stdTri_eq, ← kleinPoint_smul ht (b + c) (-c) (a + c)]
  congr 1 <;> ring

/-- The weights of a point of the standard triangle, up to a positive factor, are the values at
the point of the three functions `Teichmuller.sideFn`, which vanish on the three sides. -/
theorem stdTri_sideFn {a b c : ℝ} (hac : 0 < a + c) {z : ℍ} (hz : (z : ℂ) = stdTri a b c) :
    (a + c) * sideFn 0 z = a ∧ (a + c) * sideFn 1 z = b ∧ (a + c) * sideFn 2 z = c := by
  rw [stdTri_eq] at hz
  obtain ⟨h1, h2⟩ := (eq_kleinPoint_iff hac z).1 hz
  refine ⟨?_, ?_, ?_⟩
  · change (a + c) * ((z : ℂ).re + 1) = a
    linarith
  · change (a + c) * (Complex.normSq (z : ℂ) + (z : ℂ).re) = b
    linarith
  · change (a + c) * (-(z : ℂ).re) = c
    linarith

/-- Every point of the upper half-plane is the point of the standard triangle of forms whose
weights are the values of the three functions `Teichmuller.sideFn`. -/
theorem eq_stdTri_sideFn (z : ℍ) :
    (z : ℂ) = stdTri (sideFn 0 z) (sideFn 1 z) (sideFn 2 z) := by
  rw [stdTri_eq]
  have h1 : sideFn 0 (z : ℂ) + sideFn 2 (z : ℂ) = 1 := by
    change (z : ℂ).re + 1 + -(z : ℂ).re = 1
    ring
  rw [h1]
  refine (eq_kleinPoint_iff one_pos z).2 ⟨?_, ?_⟩
  · change 1 * (z : ℂ).re = - -(z : ℂ).re
    ring
  · change 1 * Complex.normSq (z : ℂ) = Complex.normSq (z : ℂ) + (z : ℂ).re + -(z : ℂ).re
    ring

/-- A combination of two non-negative numbers with positive weights is positive when the two
numbers do not vanish together. -/
theorem weighted_add_pos {u v s t : ℝ} (hu : 0 < u) (hv : 0 < v) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : 0 < s + t) : 0 < u * s + v * t := by
  rcases hs.lt_or_eq with hs' | hs'
  · have : 0 ≤ v * t := by positivity
    have : 0 < u * s := by positivity
    linarith
  · have ht' : 0 < t := by linarith
    have : 0 ≤ u * s := by positivity
    have : 0 < v * t := by positivity
    linarith

/-- The point with barycentric coordinates `y` of the standard ideal triangle, for the weights
`w` of the three vertices, in the position where the vertex `k` is at `0`, the vertex `k + 1` at
`∞` and the vertex `k + 2` at `-1`. -/
noncomputable def stdFacePoint (w : Fin 3 → ℝ) (k : Fin 3) (y : Fin 3 → ℝ) : ℂ :=
  stdTri (w k * y k) (w (k + 1) * y (k + 1)) (w (k + 2) * y (k + 2))

variable {w : Fin 3 → ℝ}

/-- The standard parametrisation with positive weights sends the ideal triangle of barycentric
coordinates into the upper half-plane. -/
theorem stdFacePoint_im_pos (hw : ∀ i, 0 < w i) (k : Fin 3) {y : Fin 3 → ℝ}
    (hy : y ∈ Surface.idealTriangle) : 0 < (stdFacePoint w k y).im := by
  have hs := Surface.idealTriangle_sum hy k
  have l0 := Surface.idealTriangle_lt_one hy k
  have l1 := Surface.idealTriangle_lt_one hy (k + 1)
  have l2 := Surface.idealTriangle_lt_one hy (k + 2)
  have n0 := Surface.idealTriangle_nonneg hy k
  have n1 := Surface.idealTriangle_nonneg hy (k + 1)
  have n2 := Surface.idealTriangle_nonneg hy (k + 2)
  exact stdTri_im_pos (mul_nonneg (hw _).le n0) (mul_nonneg (hw _).le n1)
    (mul_nonneg (hw _).le n2) (weighted_add_pos (hw _) (hw _) n0 n1 (by linarith))
    (weighted_add_pos (hw _) (hw _) n1 n2 (by linarith))
    (weighted_add_pos (hw _) (hw _) n2 n0 (by linarith))

/-- The parametrisation of the standard ideal triangle by the ideal triangle of barycentric
coordinates, for the weights `w`, with the vertex `k` at `0`, the vertex `k + 1` at `∞` and the
vertex `k + 2` at `-1`. -/
noncomputable def stdFace (w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (k : Fin 3)
    (y : Surface.idealTriangle) : ℍ :=
  ⟨stdFacePoint w k y, stdFacePoint_im_pos hw k y.2⟩

/-- The standard parametrisation, as a complex number. -/
@[simp] theorem coe_stdFace (hw : ∀ i, 0 < w i) (k : Fin 3) (y : Surface.idealTriangle) :
    (stdFace w hw k y : ℂ) = stdFacePoint w k y :=
  rfl

/-- The values of the three side functions at a point of the standard parametrisation. -/
theorem stdFace_sideFn (hw : ∀ i, 0 < w i) (k : Fin 3) (y : Surface.idealTriangle) :
    0 < w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2) ∧
    (w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2)) *
        sideFn 0 (stdFace w hw k y) = w k * (y : Fin 3 → ℝ) k ∧
      (w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2)) *
        sideFn 1 (stdFace w hw k y) = w (k + 1) * (y : Fin 3 → ℝ) (k + 1) ∧
      (w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2)) *
        sideFn 2 (stdFace w hw k y) = w (k + 2) * (y : Fin 3 → ℝ) (k + 2) := by
  have hs := Surface.idealTriangle_sum y.2 k
  have l1 := Surface.idealTriangle_lt_one y.2 (k + 1)
  have n0 := Surface.idealTriangle_nonneg y.2 k
  have n2 := Surface.idealTriangle_nonneg y.2 (k + 2)
  have hac : 0 < w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2) :=
    weighted_add_pos (hw _) (hw _) n0 n2 (by linarith)
  exact ⟨hac, stdTri_sideFn hac (z := stdFace w hw k y) rfl⟩

/-- The standard parametrisation is injective. -/
theorem stdFace_injective (hw : ∀ i, 0 < w i) (k : Fin 3) :
    Function.Injective (stdFace w hw k) := by
  intro y y' h
  obtain ⟨hC, h0, h1, h2⟩ := stdFace_sideFn hw k y
  obtain ⟨hC', h0', h1', h2'⟩ := stdFace_sideFn hw k y'
  rw [← h] at h0' h1' h2'
  have hs := Surface.idealTriangle_sum y.2 k
  have hs' := Surface.idealTriangle_sum y'.2 k
  set C := w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2) with hCdef
  set C' := w k * (y' : Fin 3 → ℝ) k + w (k + 2) * (y' : Fin 3 → ℝ) (k + 2) with hCdef'
  -- the coordinates are proportional
  have e0 : C' * (y : Fin 3 → ℝ) k = C * (y' : Fin 3 → ℝ) k := by
    have : w k * (C' * (y : Fin 3 → ℝ) k - C * (y' : Fin 3 → ℝ) k) = 0 := by
      linear_combination C' * h0.symm - C * h0'.symm
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hw k).ne'
    · linarith
  have e1 : C' * (y : Fin 3 → ℝ) (k + 1) = C * (y' : Fin 3 → ℝ) (k + 1) := by
    have : w (k + 1) * (C' * (y : Fin 3 → ℝ) (k + 1) - C * (y' : Fin 3 → ℝ) (k + 1)) = 0 := by
      linear_combination C' * h1.symm - C * h1'.symm
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hw (k + 1)).ne'
    · linarith
  have e2 : C' * (y : Fin 3 → ℝ) (k + 2) = C * (y' : Fin 3 → ℝ) (k + 2) := by
    have : w (k + 2) * (C' * (y : Fin 3 → ℝ) (k + 2) - C * (y' : Fin 3 → ℝ) (k + 2)) = 0 := by
      linear_combination C' * h2.symm - C * h2'.symm
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' (hw (k + 2)).ne'
    · linarith
  have hCC : C' = C := by linear_combination e0 + e1 + e2 - C' * hs + C * hs'
  rw [hCC] at e0 e1 e2
  exact Subtype.ext (Surface.fin3_ext_cyclic k (mul_left_cancel₀ hC.ne' e0)
    (mul_left_cancel₀ hC.ne' e1) (mul_left_cancel₀ hC.ne' e2))

/-- The function on `Fin 3` with the values `a, b, c` at `k, k + 1, k + 2`. -/
def cycVec (k : Fin 3) (a b c : ℝ) : Fin 3 → ℝ :=
  fun i => if i = k then a else if i = k + 1 then b else c

/-- The value at `k`. -/
@[simp] theorem cycVec_self (k : Fin 3) (a b c : ℝ) : cycVec k a b c k = a := by
  simp [cycVec]

/-- The value at `k + 1`. -/
@[simp] theorem cycVec_add_one (k : Fin 3) (a b c : ℝ) : cycVec k a b c (k + 1) = b := by
  fin_cases k <;> simp [cycVec]

/-- The value at `k + 2`. -/
@[simp] theorem cycVec_add_two (k : Fin 3) (a b c : ℝ) : cycVec k a b c (k + 2) = c := by
  fin_cases k <;> simp [cycVec]

/-- The standard parametrisation fills the closed ideal triangle with vertices `-1, 0, ∞`. -/
theorem range_stdFace (hw : ∀ i, 0 < w i) (k : Fin 3) :
    Set.range (stdFace w hw k) =
      {z : ℍ | -1 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ Complex.normSq (z : ℂ) + z.re} := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨hC, h0, h1, h2⟩ := stdFace_sideFn hw k y
    have n0 := Surface.idealTriangle_nonneg y.2 k
    have n1 := Surface.idealTriangle_nonneg y.2 (k + 1)
    have n2 := Surface.idealTriangle_nonneg y.2 (k + 2)
    have p0 : 0 ≤ sideFn 0 (stdFace w hw k y) := by
      have : 0 ≤ w k * (y : Fin 3 → ℝ) k := mul_nonneg (hw _).le n0
      by_contra hneg
      push Not at hneg
      nlinarith
    have p1 : 0 ≤ sideFn 1 (stdFace w hw k y) := by
      have : 0 ≤ w (k + 1) * (y : Fin 3 → ℝ) (k + 1) := mul_nonneg (hw _).le n1
      by_contra hneg
      push Not at hneg
      nlinarith
    have p2 : 0 ≤ sideFn 2 (stdFace w hw k y) := by
      have : 0 ≤ w (k + 2) * (y : Fin 3 → ℝ) (k + 2) := mul_nonneg (hw _).le n2
      by_contra hneg
      push Not at hneg
      nlinarith
    refine ⟨?_, ?_, p1⟩
    · have : 0 ≤ (stdFace w hw k y : ℂ).re + 1 := p0
      change -1 ≤ (stdFace w hw k y : ℂ).re
      linarith
    · have : 0 ≤ -(stdFace w hw k y : ℂ).re := p2
      change (stdFace w hw k y : ℂ).re ≤ 0
      linarith
  · rintro ⟨hz0, hz2, hz1⟩
    have p0 : 0 ≤ sideFn 0 (z : ℂ) := by
      change 0 ≤ (z : ℂ).re + 1
      have : -1 ≤ (z : ℂ).re := hz0
      linarith
    have p1 : 0 ≤ sideFn 1 (z : ℂ) := hz1
    have p2 : 0 ≤ sideFn 2 (z : ℂ) := by
      change 0 ≤ -(z : ℂ).re
      have : (z : ℂ).re ≤ 0 := hz2
      linarith
    -- at most one of the three side functions vanishes
    have q01 : 0 < sideFn 0 (z : ℂ) + sideFn 1 (z : ℂ) := by
      rcases p0.lt_or_eq with h | h
      · linarith
      · have := sideFn_pos_of_sideFn_nonpos (j := 0) (k := 1) (by decide) z h.symm.le
        linarith
    have q12 : 0 < sideFn 1 (z : ℂ) + sideFn 2 (z : ℂ) := by
      rcases p1.lt_or_eq with h | h
      · linarith
      · have := sideFn_pos_of_sideFn_nonpos (j := 1) (k := 2) (by decide) z h.symm.le
        linarith
    have q20 : 0 < sideFn 2 (z : ℂ) + sideFn 0 (z : ℂ) := by
      rcases p2.lt_or_eq with h | h
      · linarith
      · have := sideFn_pos_of_sideFn_nonpos (j := 2) (k := 0) (by decide) z h.symm.le
        linarith
    set a := sideFn 0 (z : ℂ) / w k with ha
    set b := sideFn 1 (z : ℂ) / w (k + 1) with hb
    set c := sideFn 2 (z : ℂ) / w (k + 2) with hc
    have a0 : 0 ≤ a := div_nonneg p0 (hw _).le
    have b0 : 0 ≤ b := div_nonneg p1 (hw _).le
    have c0 : 0 ≤ c := div_nonneg p2 (hw _).le
    have wa : w k * a = sideFn 0 (z : ℂ) := by rw [ha]; field_simp [(hw k).ne']
    have wb : w (k + 1) * b = sideFn 1 (z : ℂ) := by rw [hb]; field_simp [(hw (k + 1)).ne']
    have wc : w (k + 2) * c = sideFn 2 (z : ℂ) := by rw [hc]; field_simp [(hw (k + 2)).ne']
    have ab : 0 < a + b := by
      by_contra hneg
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, mul_zero] at wa
      rw [hb0, mul_zero] at wb
      linarith
    have bc : 0 < b + c := by
      by_contra hneg
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      rw [hb0, mul_zero] at wb
      rw [hc0, mul_zero] at wc
      linarith
    have ca : 0 < c + a := by
      by_contra hneg
      have hc0 : c = 0 := by linarith
      have ha0 : a = 0 := by linarith
      rw [hc0, mul_zero] at wc
      rw [ha0, mul_zero] at wa
      linarith
    have hS : 0 < a + b + c := by linarith
    have hy : cycVec k (a / (a + b + c)) (b / (a + b + c)) (c / (a + b + c)) ∈
        Surface.idealTriangle := by
      rw [Surface.mem_idealTriangle_iff]
      have hk : ∀ i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by
        intro i
        fin_cases i <;> fin_cases k <;> simp
      have hsum3 : ∀ f : Fin 3 → ℝ, f 0 + f 1 + f 2 = f k + f (k + 1) + f (k + 2) := by
        intro f
        fin_cases k <;> simp <;> ring
      refine ⟨fun i => ?_, ?_, fun i => ?_⟩
      · rcases hk i with rfl | rfl | rfl
        · rw [cycVec_self]; positivity
        · rw [cycVec_add_one]; positivity
        · rw [cycVec_add_two]; positivity
      · rw [hsum3, cycVec_self, cycVec_add_one, cycVec_add_two]
        field_simp
      · rcases hk i with rfl | rfl | rfl
        · rw [cycVec_self, Ne, div_eq_one_iff_eq hS.ne']
          intro h
          linarith
        · rw [cycVec_add_one, Ne, div_eq_one_iff_eq hS.ne']
          intro h
          linarith
        · rw [cycVec_add_two, Ne, div_eq_one_iff_eq hS.ne']
          intro h
          linarith
    refine ⟨⟨_, hy⟩, UpperHalfPlane.ext ?_⟩
    rw [coe_stdFace, stdFacePoint, eq_stdTri_sideFn z]
    simp only [cycVec_self, cycVec_add_one, cycVec_add_two]
    rw [← wa, ← wb, ← wc, ← stdTri_smul (inv_pos.2 hS) (w k * a) (w (k + 1) * b) (w (k + 2) * c)]
    congr 1 <;> field_simp

/-- The point of a form depends continuously on the coefficients, where the last one does not
vanish. -/
theorem continuousAt_kleinPoint {X : Type*} [TopologicalSpace X] {A B C : X → ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) (hC : ContinuousAt C x) (h : C x ≠ 0) :
    ContinuousAt (fun t => kleinPoint (A t) (B t) (C t)) x := by
  have e : (fun t => kleinPoint (A t) (B t) (C t)) = fun t =>
      ((B t / C t : ℝ) : ℂ) + ((Real.sqrt (A t * C t - B t ^ 2) / C t : ℝ) : ℂ) * Complex.I := by
    funext t
    rw [← Complex.mk_eq_add_mul_I]
    rfl
  rw [e]
  refine ContinuousAt.add (Complex.continuous_ofReal.continuousAt.comp (hB.div hC h))
    ((Complex.continuous_ofReal.continuousAt.comp ?_).mul continuousAt_const)
  exact (Real.continuous_sqrt.continuousAt.comp ((hA.mul hC).sub (hB.pow 2))).div hC h

/-- The standard parametrisation, as a function of three real coordinates, is continuous at the
points where its last coefficient does not vanish. -/
theorem continuousAt_stdFacePoint (w : Fin 3 → ℝ) (k : Fin 3) {y : Fin 3 → ℝ}
    (h : w k * y k + w (k + 2) * y (k + 2) ≠ 0) : ContinuousAt (stdFacePoint w k) y := by
  have e : stdFacePoint w k = fun y : Fin 3 → ℝ =>
      kleinPoint (w (k + 1) * y (k + 1) + w (k + 2) * y (k + 2)) (-(w (k + 2) * y (k + 2)))
        (w k * y k + w (k + 2) * y (k + 2)) := by
    funext y
    rw [stdFacePoint, stdTri_eq]
  rw [e]
  have c : ∀ i : Fin 3, Continuous fun y : Fin 3 → ℝ => w i * y i :=
    fun i => continuous_const.mul (continuous_apply i)
  exact continuousAt_kleinPoint ((c _).add (c _)).continuousAt (c _).neg.continuousAt
    ((c _).add (c _)).continuousAt h

/-- The vertex `k` of the triangle of barycentric coordinates has the coordinate `k + 1` equal to
zero. -/
theorem single_add_one (k : Fin 3) : (Pi.single k 1 : Fin 3 → ℝ) (k + 1) = 0 := by
  fin_cases k <;> simp

/-- The vertex `k` of the triangle of barycentric coordinates has the coordinate `k + 2` equal to
zero. -/
theorem single_add_two (k : Fin 3) : (Pi.single k 1 : Fin 3 → ℝ) (k + 2) = 0 := by
  fin_cases k <;> simp

/-- The vertex `k + 2` of the triangle of barycentric coordinates has the coordinate `k` equal to
zero. -/
theorem single_add_two_self (k : Fin 3) : (Pi.single (k + 2) 1 : Fin 3 → ℝ) k = 0 := by
  fin_cases k <;> simp

/-- The vertex `k + 2` of the triangle of barycentric coordinates has the coordinate `k + 1` equal
to zero. -/
theorem single_add_two_add_one (k : Fin 3) : (Pi.single (k + 2) 1 : Fin 3 → ℝ) (k + 1) = 0 := by
  fin_cases k <;> simp

/-- The standard parametrisation tends to `0` at the missing vertex `k`. -/
theorem tendsto_stdFace_zero (hw : ∀ i, 0 < w i) (k : Fin 3) :
    Filter.Tendsto (fun y => (stdFace w hw k y : ℂ))
      (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1)))
      (𝓝 0) := by
  have hc : ContinuousAt (stdFacePoint w k) (Pi.single k 1) := by
    refine continuousAt_stdFacePoint w k ?_
    rw [Pi.single_eq_same, single_add_two, mul_one, mul_zero, add_zero]
    exact (hw k).ne'
  have hv : stdFacePoint w k (Pi.single k 1) = 0 := by
    rw [stdFacePoint, stdTri_eq, Pi.single_eq_same, single_add_one, single_add_two]
    apply Complex.ext <;> simp [kleinPoint]
  rw [← hv]
  exact hc.tendsto.comp Filter.tendsto_comap

/-- The standard parametrisation tends to `-1` at the missing vertex `k + 2`. -/
theorem tendsto_stdFace_neg_one (hw : ∀ i, 0 < w i) (k : Fin 3) :
    Filter.Tendsto (fun y => (stdFace w hw k y : ℂ))
      (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 2) 1)))
      (𝓝 (-1)) := by
  have hc : ContinuousAt (stdFacePoint w k) (Pi.single (k + 2) 1) := by
    refine continuousAt_stdFacePoint w k ?_
    rw [Pi.single_eq_same, single_add_two_self, mul_one, mul_zero, zero_add]
    exact (hw _).ne'
  have hv : stdFacePoint w k (Pi.single (k + 2) 1) = -1 := by
    rw [stdFacePoint, stdTri_eq, Pi.single_eq_same, single_add_two_self, single_add_two_add_one]
    have h := (hw (k + 2)).ne'
    simp only [mul_zero, mul_one, zero_add]
    apply Complex.ext
    · simp [kleinPoint, h]
    · change Real.sqrt (w (k + 2) * w (k + 2) - (-w (k + 2)) ^ 2) / w (k + 2) = (-1 : ℂ).im
      rw [show w (k + 2) * w (k + 2) - (-w (k + 2)) ^ 2 = 0 by ring, Real.sqrt_zero, zero_div]
      simp
  rw [← hv]
  exact hc.tendsto.comp Filter.tendsto_comap

/-- The imaginary part of the standard parametrisation tends to infinity at the missing vertex
`k + 1`. -/
theorem tendsto_stdFace_im_atTop (hw : ∀ i, 0 < w i) (k : Fin 3) :
    Filter.Tendsto (fun y => (stdFace w hw k y).im)
      (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 1) 1)))
      Filter.atTop := by
  set l := Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ)
    (𝓝 (Pi.single (k + 1) 1)) with hl
  have c : ∀ i : Fin 3, Continuous fun y : Fin 3 → ℝ => w i * y i :=
    fun i => continuous_const.mul (continuous_apply i)
  -- the weight at the vertex tends to `w (k + 1)`
  have hb : Filter.Tendsto (fun y : Surface.idealTriangle => w (k + 1) * (y : Fin 3 → ℝ) (k + 1))
      l (𝓝 (w (k + 1))) := by
    have h : Filter.Tendsto (fun y : Fin 3 → ℝ => w (k + 1) * y (k + 1))
        (𝓝 (Pi.single (k + 1) 1)) (𝓝 (w (k + 1))) := by
      have h' := (c (k + 1)).tendsto (Pi.single (k + 1) 1)
      simpa using h'
    exact h.comp Filter.tendsto_comap
  -- the last coefficient tends to `0` through positive values
  have hC0 : Filter.Tendsto (fun y : Surface.idealTriangle =>
      w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2)) l (𝓝 0) := by
    have h : Filter.Tendsto (fun y : Fin 3 → ℝ => w k * y k + w (k + 2) * y (k + 2))
        (𝓝 (Pi.single (k + 1) 1)) (𝓝 0) := by
      have c' : Continuous fun y : Fin 3 → ℝ => w k * y k + w (k + 2) * y (k + 2) :=
        (c k).add (c (k + 2))
      have h' := c'.tendsto (Pi.single (k + 1) 1)
      simpa using h'
    exact h.comp Filter.tendsto_comap
  have hC : Filter.Tendsto (fun y : Surface.idealTriangle =>
      w k * (y : Fin 3 → ℝ) k + w (k + 2) * (y : Fin 3 → ℝ) (k + 2)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hC0, Filter.Eventually.of_forall fun y => (stdFace_sideFn hw k y).1⟩
  have hq := Filter.Tendsto.pos_mul_atTop (hw (k + 1)) hb (tendsto_inv_nhdsGT_zero.comp hC)
  refine Filter.tendsto_atTop_mono (fun y => ?_) (Real.tendsto_sqrt_atTop.comp hq)
  -- the comparison of the imaginary part with the square root of the quotient
  obtain ⟨hCpos, -⟩ := stdFace_sideFn hw k y
  have n0 := Surface.idealTriangle_nonneg y.2 k
  have n1 := Surface.idealTriangle_nonneg y.2 (k + 1)
  have n2 := Surface.idealTriangle_nonneg y.2 (k + 2)
  set a := w k * (y : Fin 3 → ℝ) k with ha
  set b := w (k + 1) * (y : Fin 3 → ℝ) (k + 1) with hb'
  set c' := w (k + 2) * (y : Fin 3 → ℝ) (k + 2) with hc'
  have a0 : 0 ≤ a := mul_nonneg (hw _).le n0
  have b0 : 0 ≤ b := mul_nonneg (hw _).le n1
  have c0 : 0 ≤ c' := mul_nonneg (hw _).le n2
  have him : (stdFace w hw k y).im = Real.sqrt ((b + c') * (a + c') - (-c') ^ 2) / (a + c') := by
    change (stdFacePoint w k y).im = _
    rw [stdFacePoint, stdTri_eq]
    rfl
  change Real.sqrt (b * (a + c')⁻¹) ≤ (stdFace w hw k y).im
  rw [him, ← Real.sqrt_sq hCpos.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hCpos.le]
  refine Real.sqrt_le_sqrt ?_
  rw [← div_eq_mul_inv, div_le_div_iff₀ hCpos (pow_pos hCpos 2)]
  nlinarith [mul_nonneg a0 c0, mul_nonneg b0 (mul_nonneg hCpos.le hCpos.le)]

/-! ### The normal position of a triangle of forms -/

/-- The product of the three determinants of a triple of vectors; it does not change when a
vector is replaced by its opposite, and it is positive exactly when the three points at infinity
follow each other counterclockwise. -/
def vecDet3 (U V W : ℝ × ℝ) : ℝ :=
  vecDet U V * vecDet V W * vecDet W U

/-- If the product of the three determinants of a triple of vectors is positive, none of the three
determinants is zero. -/
theorem vecDet3_ne_zero {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W) :
    vecDet U V ≠ 0 ∧ vecDet V W ≠ 0 ∧ vecDet W U ≠ 0 := by
  unfold vecDet3 at h
  refine ⟨?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at h

/-- The matrix of `SL(2, ℝ)` that moves the ideal triangle given by the vectors `U, V, W`, whose
points at infinity follow each other counterclockwise, to the standard position: the point of
`U` goes to `0`, the point of `V` to `∞` and the point of `W` to `-1`. -/
noncomputable def triNorm (U V W : ℝ × ℝ) (h : 0 < vecDet3 U V W) : SL(2, ℝ) :=
  ⟨!![(Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet V W * U.2),
      -((Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet V W * U.1));
      (Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet W U * V.2),
      -((Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet W U * V.1))], by
    rw [Matrix.det_fin_two_of]
    have hs : (Real.sqrt (vecDet3 U V W))⁻¹ ^ 2 * vecDet3 U V W = 1 := by
      rw [inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
    generalize (Real.sqrt (vecDet3 U V W))⁻¹ = r at hs ⊢
    have e : vecDet3 U V W = vecDet V W * vecDet W U * (U.1 * V.2 - U.2 * V.1) := by
      simp only [vecDet3, vecDet]
      ring
    rw [e] at hs
    linear_combination hs⟩

/-- The entry `0, 0` of the normalising matrix. -/
theorem triNorm_zero_zero (U V W : ℝ × ℝ) (h : 0 < vecDet3 U V W) :
    triNorm U V W h 0 0 = (Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet V W * U.2) := rfl

/-- The entry `0, 1` of the normalising matrix. -/
theorem triNorm_zero_one (U V W : ℝ × ℝ) (h : 0 < vecDet3 U V W) :
    triNorm U V W h 0 1 = -((Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet V W * U.1)) := rfl

/-- The entry `1, 0` of the normalising matrix. -/
theorem triNorm_one_zero (U V W : ℝ × ℝ) (h : 0 < vecDet3 U V W) :
    triNorm U V W h 1 0 = (Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet W U * V.2) := rfl

/-- The entry `1, 1` of the normalising matrix. -/
theorem triNorm_one_one (U V W : ℝ × ℝ) (h : 0 < vecDet3 U V W) :
    triNorm U V W h 1 1 = -((Real.sqrt (vecDet3 U V W))⁻¹ * (vecDet W U * V.1)) := rfl

/-- The normalising matrix carries the point with weights `a, b, c` of the triangle of the
vectors `U, V, W` to the point of the standard triangle whose weights are `a, b, c` multiplied by
the weights of the three vertices: the product of the three determinants divided by the square
of the determinant of the two other vectors. -/
theorem triNorm_smul_kleinTri {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W) {a b c : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : 0 < a + b) (hbc : 0 < b + c) (hca : 0 < c + a) {z : ℍ}
    (hz : (z : ℂ) = kleinTri U V W a b c) :
    ((triNorm U V W h • z : ℍ) : ℂ) =
      stdTri (vecDet3 U V W / vecDet V W ^ 2 * a) (vecDet3 U V W / vecDet W U ^ 2 * b)
        (vecDet3 U V W / vecDet U V ^ 2 * c) := by
  obtain ⟨hUV, hVW, hWU⟩ := vecDet3_ne_zero h
  rw [smul_kleinTri (triNorm U V W h) hUV hVW hWU ha hb hc hab hbc hca hz]
  set r := (Real.sqrt (vecDet3 U V W))⁻¹ with hr
  have hr2 : r ^ 2 * vecDet3 U V W = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  have eU : mobVec (triNorm U V W h) U =
      (r * (vecDet W U * vecDet U V) * 0, r * (vecDet W U * vecDet U V) * 1) := by
    refine Prod.ext ?_ ?_
    · simp only [mobVec, triNorm_zero_zero, triNorm_zero_one, ← hr]
      ring
    · simp only [mobVec, triNorm_one_zero, triNorm_one_one, ← hr, vecDet]
      ring
  have eV : mobVec (triNorm U V W h) V =
      (-(r * (vecDet V W * vecDet U V)) * 1, -(r * (vecDet V W * vecDet U V)) * 0) := by
    refine Prod.ext ?_ ?_
    · simp only [mobVec, triNorm_zero_zero, triNorm_zero_one, ← hr, vecDet]
      ring
    · simp only [mobVec, triNorm_one_zero, triNorm_one_one, ← hr]
      ring
  have eW : mobVec (triNorm U V W h) W =
      (-(r * (vecDet V W * vecDet W U)) * (-1 : ℝ), -(r * (vecDet V W * vecDet W U)) * 1) := by
    refine Prod.ext ?_ ?_
    · simp only [mobVec, triNorm_zero_zero, triNorm_zero_one, ← hr, vecDet]
      ring
    · simp only [mobVec, triNorm_one_zero, triNorm_one_one, ← hr, vecDet]
      ring
  rw [eU, eV, eW, kleinTri_smul (0, 1) (1, 0) (-1, 1)]
  unfold stdTri
  have hΔ : vecDet3 U V W = vecDet U V * vecDet V W * vecDet W U := rfl
  congr 1
  · have : (r * (vecDet W U * vecDet U V)) ^ 2 = vecDet3 U V W / vecDet V W ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hVW)]
      have e : (r * (vecDet W U * vecDet U V)) ^ 2 * vecDet V W ^ 2 =
          r ^ 2 * vecDet3 U V W * vecDet3 U V W := by
        rw [hΔ]
        ring
      rw [e, hr2, one_mul]
    rw [this]
  · have : (-(r * (vecDet V W * vecDet U V))) ^ 2 = vecDet3 U V W / vecDet W U ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hWU)]
      have e : (-(r * (vecDet V W * vecDet U V))) ^ 2 * vecDet W U ^ 2 =
          r ^ 2 * vecDet3 U V W * vecDet3 U V W := by
        rw [hΔ]
        ring
      rw [e, hr2, one_mul]
    rw [this]
  · have : (-(r * (vecDet V W * vecDet W U))) ^ 2 = vecDet3 U V W / vecDet U V ^ 2 := by
      rw [eq_div_iff (pow_ne_zero 2 hUV)]
      have e : (-(r * (vecDet V W * vecDet W U))) ^ 2 * vecDet U V ^ 2 =
          r ^ 2 * vecDet3 U V W * vecDet3 U V W := by
        rw [hΔ]
        ring
      rw [e, hr2, one_mul]
    rw [this]

/-- A matrix of `SL(2, ℝ)` with vanishing diagonal entries acts as `z ↦ - b² / z`, where `b` is
its upper right entry. -/
theorem sl2_smul_coe_of_antidiag (M : SL(2, ℝ)) (h0 : M 0 0 = 0) (h1 : M 1 1 = 0) (z : ℍ) :
    ((M • z : ℍ) : ℂ) = -((M 0 1 ^ 2 : ℝ) : ℂ) / (z : ℂ) := by
  have hdet := sl2_det M
  rw [h0, h1] at hdet
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have h10 : M 1 0 ≠ 0 := by
    intro h
    rw [h] at hdet
    simp at hdet
  have h10' : ((M 1 0 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h10
  have hdet' : ((M 0 1 : ℝ) : ℂ) * ((M 1 0 : ℝ) : ℂ) = -1 := by
    rw [← Complex.ofReal_mul]
    have : M 0 1 * M 1 0 = -1 := by linarith
    rw [this]
    simp
  rw [sl2_smul_coe, h0, h1]
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  rw [div_eq_div_iff (mul_ne_zero h10' hz) hz]
  push_cast
  linear_combination ((z : ℂ) * ((M 0 1 : ℝ) : ℂ)) * hdet'

/-- The transition between the normal positions of two triangles of forms with a common side.
Let the triangle of the vectors `U, V, W` and the triangle of the vectors `V, U, R` lie on the
two sides of the geodesic between the points of `U` and `V`.  The normal position of the first
one is obtained from the normal position of the second one by the transformation `z ↦ - x / z`,
where `x` is the cross-ratio `- det (V, W) det (U, R) / (det (W, U) det (R, V))`. -/
theorem triNorm_smul_eq_neg_div {U V W R : ℝ × ℝ} (h : 0 < vecDet3 U V W)
    (h' : 0 < vecDet3 V U R) (z : ℍ) :
    ((triNorm U V W h • z : ℍ) : ℂ) =
      -((-(vecDet V W * vecDet U R) / (vecDet W U * vecDet R V) : ℝ) : ℂ) /
        ((triNorm V U R h' • z : ℍ) : ℂ) := by
  obtain ⟨hUV, hVW, hWU⟩ := vecDet3_ne_zero h
  obtain ⟨hVU, hUR, hRV⟩ := vecDet3_ne_zero h'
  set N := triNorm U V W h with hN
  set N' := triNorm V U R h' with hN'
  have hsplit : N • z = (N * N'⁻¹) • (N' • z) := by
    rw [← mul_smul, inv_mul_cancel_right]
  set r := (Real.sqrt (vecDet3 U V W))⁻¹ with hr
  set r' := (Real.sqrt (vecDet3 V U R))⁻¹ with hr'
  have hr2 : r ^ 2 * vecDet3 U V W = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  have hr2' : r' ^ 2 * vecDet3 V U R = 1 := by
    rw [hr', inv_pow, Real.sq_sqrt h'.le, inv_mul_cancel₀ h'.ne']
  have hent : ∀ i j : Fin 2, (N * N'⁻¹) i j =
      N i 0 * (N'⁻¹ : SL(2, ℝ)) 0 j + N i 1 * (N'⁻¹ : SL(2, ℝ)) 1 j := by
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  have hinv : ((N'⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![N' 1 1, -N' 0 1; -N' 1 0, N' 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have i00 : (N'⁻¹ : SL(2, ℝ)) 0 0 = N' 1 1 := by rw [hinv]; rfl
  have i01 : (N'⁻¹ : SL(2, ℝ)) 0 1 = -N' 0 1 := by rw [hinv]; rfl
  have i10 : (N'⁻¹ : SL(2, ℝ)) 1 0 = -N' 1 0 := by rw [hinv]; rfl
  have i11 : (N'⁻¹ : SL(2, ℝ)) 1 1 = N' 0 0 := by rw [hinv]; rfl
  have m00 : (N * N'⁻¹) 0 0 = 0 := by
    rw [hent, i00, i10, hN, hN', triNorm_zero_zero, triNorm_zero_one, triNorm_one_one,
      triNorm_one_zero]
    ring
  have m11 : (N * N'⁻¹) 1 1 = 0 := by
    rw [hent, i01, i11, hN, hN', triNorm_one_zero, triNorm_one_one, triNorm_zero_one,
      triNorm_zero_zero]
    ring
  have m01 : (N * N'⁻¹) 0 1 = -(r * r' * (vecDet V W * vecDet U R * vecDet U V)) := by
    rw [hent, i01, i11, hN, hN', triNorm_zero_zero, triNorm_zero_one, triNorm_zero_one,
      triNorm_zero_zero]
    simp only [vecDet, ← hr, ← hr']
    ring
  rw [hsplit, sl2_smul_coe_of_antidiag _ m00 m11, m01]
  congr 3
  rw [eq_div_iff (mul_ne_zero hWU hRV)]
  have hΔ : vecDet3 U V W = vecDet U V * vecDet V W * vecDet W U := rfl
  have hΔ' : vecDet3 V U R = vecDet V U * vecDet U R * vecDet R V := rfl
  have hVU' : vecDet V U = -vecDet U V := by
    simp only [vecDet]
    ring
  rw [hΔ] at hr2
  rw [hΔ', hVU'] at hr2'
  have key : (r ^ 2 * (vecDet U V * vecDet V W * vecDet W U)) *
      (r' ^ 2 * (-vecDet U V * vecDet U R * vecDet R V)) = 1 := by
    rw [hr2, hr2', one_mul]
  linear_combination (-(vecDet V W * vecDet U R)) * key

end Teichmuller

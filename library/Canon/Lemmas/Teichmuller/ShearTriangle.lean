/-
A parametrisation of the ideal triangle of the upper half-plane with vertices `∞, -1, 0` whose
three sides are parametrised at the same speed, with a prescribed shift on every side.
-/
import Canon.Lemmas.Surface.IdealRealization.Quotient
import Canon.Lemmas.Teichmuller.Moebius

/-!
# The standard ideal triangle and its shifted parametrisations

The ideal triangle `Δ` of the upper half-plane with vertices `∞, -1, 0` is the set of the points
`z` with `-1 ≤ re z ≤ 0` and `|z + 1/2| ≥ 1/2`.  Its three sides are exchanged by the Möbius
transformation `z ↦ -1 / (z + 1)`, of order three.

To develop a surface glued from ideal triangles, with prescribed shears along the edges, one
needs to parametrise `Δ` by the ideal triangle of barycentric coordinates in such a way that the
three sides are parametrised in the same way up to a shift.  For three positive numbers
`κ 0, κ 1, κ 2` the map `Teichmuller.shearPoint κ` does this: it sends the vertices `0, 1, 2`
to `∞, -1, 0`, and the point of the side `k` with barycentric coordinates `1 - t` at the vertex
`k` and `t` at the vertex `k + 1` to the point that the rotation `Teichmuller.triRot k`, which
moves the side `k` to the imaginary axis, sends to `i κ k t / (1 - t)`.

## Main definitions and statements

* `Teichmuller.triRot k`: the rotation of `Δ` which sends the side `k` to the imaginary axis.
* `Teichmuller.sideFn k`: a function which is non-negative on `Δ` and vanishes on its side `k`.
* `Teichmuller.shearPoint κ y`, `Teichmuller.shearFace κ hκ y`: the point of `Δ` with barycentric
  coordinates `y`, for the shifts `κ`.
* `Teichmuller.triRot_smul_shearFace`: the parametrisation of the side `k`, in normal form.
* `Teichmuller.shearFace_injective`: the parametrisation is injective.
* `Teichmuller.sideFn_shearPoint_nonneg`, `Teichmuller.sideFn_shearPoint_eq_zero_iff`: the values
  lie in `Δ`, and on the side `k` exactly for the points of the side `k`.
* `Teichmuller.sideFn_pos_of_sideFn_nonpos`: a point on the other side of a side of `Δ` is
  strictly on the inner side of the two other sides.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

/-! ### The rotations of the standard triangle -/

/-- The rotation of the ideal triangle with vertices `∞, -1, 0` that sends its side `k` to the
imaginary axis, directed from `0` to `∞`: the identity for `k = 2`, the transformation
`z ↦ -1 / (z + 1)` for `k = 0`, and its square `z ↦ -(z + 1) / z` for `k = 1`.  The side `0` runs
from `∞` to `-1`, the side `1` from `-1` to `0` and the side `2` from `0` to `∞`. -/
def triRot : Fin 3 → SL(2, ℝ) :=
  ![⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two_of]⟩,
    ⟨!![-1, -1; 1, 0], by simp [Matrix.det_fin_two_of]⟩, 1]

/-- The rotation for the side `0` is the transformation `z ↦ -1 / (z + 1)`. -/
theorem triRot_zero_smul_coe (z : ℍ) : ((triRot 0 • z : ℍ) : ℂ) = -1 / ((z : ℂ) + 1) := by
  rw [sl2_smul_coe]
  simp [triRot]

/-- The rotation for the side `1` is the transformation `z ↦ -(z + 1) / z`. -/
theorem triRot_one_smul_coe (z : ℍ) : ((triRot 1 • z : ℍ) : ℂ) = -((z : ℂ) + 1) / (z : ℂ) := by
  rw [sl2_smul_coe]
  simp [triRot]
  ring

/-- The rotation for the side `2` is the identity. -/
@[simp] theorem triRot_two : triRot 2 = 1 := rfl

/-! ### The three sides of the standard triangle -/

/-- A function on the upper half-plane which is positive inside the ideal triangle with vertices
`∞, -1, 0`, vanishes on its side `k` and is negative beyond this side: `re z + 1` for the side
`0`, from `∞` to `-1`; `|z|² + re z` for the side `1`, from `-1` to `0`; and `- re z` for the side
`2`, from `0` to `∞`. -/
noncomputable def sideFn (k : Fin 3) (z : ℂ) : ℝ :=
  ![z.re + 1, Complex.normSq z + z.re, -z.re] k

/-- The rotation `Teichmuller.triRot k` sends the side `k` of the standard triangle to the
imaginary axis and the triangle to the left of it: the real part of the image of a point is a
negative multiple of the value of `Teichmuller.sideFn k`. -/
theorem triRot_smul_re (k : Fin 3) (z : ℍ) :
    ∃ d : ℝ, 0 < d ∧ ((triRot k • z : ℍ) : ℂ).re = -sideFn k z * d := by
  have hz : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.2 z.ne_zero
  have hz1 : 0 < Complex.normSq ((z : ℂ) + 1) := by
    refine Complex.normSq_pos.2 fun h => ?_
    have him := congrArg Complex.im h
    simp only [Complex.add_im, Complex.one_im, add_zero, Complex.zero_im] at him
    exact z.coe_im_pos.ne' him
  fin_cases k
  · refine ⟨(Complex.normSq ((z : ℂ) + 1))⁻¹, inv_pos.2 hz1, ?_⟩
    change ((triRot 0 • z : ℍ) : ℂ).re = _
    rw [triRot_zero_smul_coe, Complex.div_re]
    simp [sideFn]
    ring
  · refine ⟨(Complex.normSq (z : ℂ))⁻¹, inv_pos.2 hz, ?_⟩
    change ((triRot 1 • z : ℍ) : ℂ).re = _
    rw [triRot_one_smul_coe, Complex.div_re]
    simp [sideFn, Complex.normSq_apply]
    ring
  · refine ⟨1, one_pos, ?_⟩
    change ((triRot 2 • z : ℍ) : ℂ).re = _
    simp [sideFn]

/-- The rotation `Teichmuller.triRot k` sends a point to the imaginary axis exactly when the point
is on the geodesic of the side `k`. -/
theorem triRot_smul_re_eq_zero_iff (k : Fin 3) (z : ℍ) :
    ((triRot k • z : ℍ) : ℂ).re = 0 ↔ sideFn k z = 0 := by
  obtain ⟨d, hd, h⟩ := triRot_smul_re k z
  rw [h]
  constructor
  · intro h'
    rcases mul_eq_zero.1 h' with h'' | h''
    · linarith
    · exact absurd h'' hd.ne'
  · intro h'
    rw [h']
    ring

/-- A point which lies on a side of the standard triangle, or beyond it, is strictly on the inner
side of the two other sides: the three half-planes cut off by the sides are disjoint. -/
theorem sideFn_pos_of_sideFn_nonpos {j k : Fin 3} (hjk : j ≠ k) (z : ℍ)
    (h : sideFn j z ≤ 0) : 0 < sideFn k z := by
  have him : 0 < z.im := z.im_pos
  have hsq : 0 < z.im * z.im := mul_pos him him
  have hre : 0 ≤ z.re * z.re := mul_self_nonneg _
  fin_cases j <;> fin_cases k <;> simp [sideFn, Complex.normSq_apply] at h hjk ⊢ <;> nlinarith

/-! ### The parametrisation of the standard triangle -/

/-- The point of the ideal triangle with vertices `∞, -1, 0` that has barycentric coordinates `y`,
for the shifts `κ 0, κ 1, κ 2` of the parametrisations of the three sides: the vertex `0` of the
triangle of barycentric coordinates is at `∞`, the vertex `1` at `-1` and the vertex `2` at `0`.
The real part depends on the ratio of `y 1` and `y 2` only, and runs from `-1` to `0`; the
imaginary part is the height of the half-circle from `-1` to `0` plus a term which is zero on the
side `y 0 = 0` and tends to infinity at the vertex `0`. -/
noncomputable def shearPoint (κ y : Fin 3 → ℝ) : ℂ :=
  ⟨-(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)),
    κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) +
      y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2⟩

variable {κ : Fin 3 → ℝ}

/-- The coordinates `y 1` and `y 2` of a point of the ideal triangle do not vanish together. -/
theorem idealTriangle_add_pos {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) :
    0 < y 1 + y 2 := by
  have h := Surface.idealTriangle_sum_three hy
  have h0 := Surface.idealTriangle_lt_one hy 0
  linarith

/-- The denominator of the half-circle term is positive on the ideal triangle. -/
theorem shearPoint_den_pos (hκ : ∀ i, 0 < κ i) {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) :
    0 < y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2 := by
  have h := idealTriangle_add_pos hy
  have h1 := Surface.idealTriangle_nonneg hy 1
  have h2 := Surface.idealTriangle_nonneg hy 2
  have hk := hκ 1
  rcases h1.lt_or_eq with h1' | h1'
  · positivity
  · have h2' : 0 < y 2 := by linarith
    positivity

/-- The weight of the term which tends to infinity at the vertex `0` is positive. -/
theorem shearPoint_weight_pos (hκ : ∀ i, 0 < κ i) {y : Fin 3 → ℝ}
    (hy : y ∈ Surface.idealTriangle) : 0 < y 1 / κ 0 + κ 2 * y 2 := by
  have h := idealTriangle_add_pos hy
  have h1 := Surface.idealTriangle_nonneg hy 1
  have h2 := Surface.idealTriangle_nonneg hy 2
  have hk0 := hκ 0
  have hk2 := hκ 2
  rcases h1.lt_or_eq with h1' | h1'
  · positivity
  · have h2' : 0 < y 2 := by linarith
    rw [← h1']
    positivity

/-- The parametrisation takes its values in the upper half-plane. -/
theorem shearPoint_im_pos (hκ : ∀ i, 0 < κ i) {y : Fin 3 → ℝ} (hy : y ∈ Surface.idealTriangle) :
    0 < (shearPoint κ y).im := by
  have hD := shearPoint_den_pos hκ hy
  have hm := shearPoint_weight_pos hκ hy
  have hs := idealTriangle_add_pos hy
  have h0 := Surface.idealTriangle_nonneg hy 0
  have h1 := Surface.idealTriangle_nonneg hy 1
  have h2 := Surface.idealTriangle_nonneg hy 2
  have hk := hκ 1
  have hsum := Surface.idealTriangle_sum_three hy
  change 0 < κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) +
      y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2
  rcases h0.lt_or_eq with h0' | h0'
  · have t1 : 0 ≤ κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) := by positivity
    have t2 : 0 < y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2 := by positivity
    linarith
  · have h1' : 0 < y 1 := by
      have := Surface.idealTriangle_lt_one hy 2
      linarith
    have h2' : 0 < y 2 := by
      have := Surface.idealTriangle_lt_one hy 1
      linarith
    have t1 : 0 < κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) := by positivity
    have t2 : 0 ≤ y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2 := by positivity
    linarith

/-- The parametrisation of the ideal triangle with vertices `∞, -1, 0` by the ideal triangle of
barycentric coordinates, for the shifts `κ`, as a map to the upper half-plane. -/
noncomputable def shearFace (κ : Fin 3 → ℝ) (hκ : ∀ i, 0 < κ i) (y : Surface.idealTriangle) : ℍ :=
  ⟨shearPoint κ y, shearPoint_im_pos hκ y.2⟩

/-- The parametrisation with the shifts `κ`, as a complex number. -/
@[simp] theorem coe_shearFace (hκ : ∀ i, 0 < κ i) (y : Surface.idealTriangle) :
    (shearFace κ hκ y : ℂ) = shearPoint κ y :=
  rfl

/-- The parametrisation is continuous. -/
theorem continuous_shearFace (hκ : ∀ i, 0 < κ i) : Continuous (shearFace κ hκ) := by
  refine continuous_of_coe _ ?_
  have hc : ∀ i : Fin 3, Continuous fun y : Surface.idealTriangle => (y : Fin 3 → ℝ) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  have e : (fun y : Surface.idealTriangle => (shearFace κ hκ y : ℂ)) =
      fun y : Surface.idealTriangle =>
      ((-((y : Fin 3 → ℝ) 1 ^ 2 /
          ((y : Fin 3 → ℝ) 1 ^ 2 + κ 1 ^ 2 * (y : Fin 3 → ℝ) 2 ^ 2)) : ℝ) : ℂ) +
        ((κ 1 * (y : Fin 3 → ℝ) 1 * (y : Fin 3 → ℝ) 2 /
            ((y : Fin 3 → ℝ) 1 ^ 2 + κ 1 ^ 2 * (y : Fin 3 → ℝ) 2 ^ 2) +
          (y : Fin 3 → ℝ) 0 * ((y : Fin 3 → ℝ) 1 / κ 0 + κ 2 * (y : Fin 3 → ℝ) 2) /
            ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) ^ 2 : ℝ) : ℂ) * Complex.I := by
    funext y
    rw [← Complex.mk_eq_add_mul_I]
    rfl
  rw [e]
  have hD : ∀ y : Surface.idealTriangle,
      (y : Fin 3 → ℝ) 1 ^ 2 + κ 1 ^ 2 * (y : Fin 3 → ℝ) 2 ^ 2 ≠ 0 :=
    fun y => (shearPoint_den_pos hκ y.2).ne'
  have hs : ∀ y : Surface.idealTriangle, ((y : Fin 3 → ℝ) 1 + (y : Fin 3 → ℝ) 2) ^ 2 ≠ 0 :=
    fun y => (pow_pos (idealTriangle_add_pos y.2) 2).ne'
  have c1 := hc 1
  have c2 := hc 2
  have c0 := hc 0
  refine Continuous.add (Complex.continuous_ofReal.comp ?_)
    ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
  · exact (Continuous.div (c1.pow 2) ((c1.pow 2).add (continuous_const.mul (c2.pow 2))) hD).neg
  · exact (Continuous.div ((continuous_const.mul c1).mul c2)
      ((c1.pow 2).add (continuous_const.mul (c2.pow 2))) hD).add
      (Continuous.div (c0.mul ((c1.div_const _).add (continuous_const.mul c2)))
        ((c1.add c2).pow 2) hs)

/-- The parametrisation of the side `k` in normal form: the rotation that moves the side `k` of
the standard triangle to the imaginary axis sends the point of this side with barycentric
coordinates `y k` at the vertex `k` and `y (k + 1)` at the vertex `k + 1` to the point
`i κ k y (k + 1) / y k`. -/
theorem triRot_smul_shearFace (hκ : ∀ i, 0 < κ i) (k : Fin 3) (y : Surface.idealTriangle)
    (hy : (y : Fin 3 → ℝ) (k + 2) = 0) :
    ((triRot k • shearFace κ hκ y : ℍ) : ℂ) =
      ((κ k * (y : Fin 3 → ℝ) (k + 1) / (y : Fin 3 → ℝ) k : ℝ) : ℂ) * Complex.I := by
  obtain ⟨h0, h1, h2, hsum, l0, l1, l2⟩ := Surface.idealTriangle_facts y
  have hk0 := hκ 0
  have hk1 := hκ 1
  have hk2 := hκ 2
  fin_cases k
  · -- the side from `∞` to `-1`
    have hy2 : (y : Fin 3 → ℝ) 2 = 0 := hy
    have p0 : 0 < (y : Fin 3 → ℝ) 0 := by linarith
    have p1 : 0 < (y : Fin 3 → ℝ) 1 := by linarith
    change ((triRot 0 • shearFace κ hκ y : ℍ) : ℂ) =
      ((κ 0 * (y : Fin 3 → ℝ) 1 / (y : Fin 3 → ℝ) 0 : ℝ) : ℂ) * Complex.I
    have hz : (shearFace κ hκ y : ℂ) + 1 =
        (((y : Fin 3 → ℝ) 0 / (κ 0 * (y : Fin 3 → ℝ) 1) : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext
      · simp only [coe_shearFace, shearPoint, hy2, Complex.add_re, Complex.one_re,
          Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        field_simp
        ring
      · simp only [coe_shearFace, shearPoint, hy2, Complex.add_im, Complex.one_im,
          Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
        field_simp
        ring
    rw [triRot_zero_smul_coe, hz]
    have hne : (((y : Fin 3 → ℝ) 0 / (κ 0 * (y : Fin 3 → ℝ) 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (div_pos p0 (mul_pos hk0 p1)).ne'
    rw [div_eq_iff (mul_ne_zero hne Complex.I_ne_zero)]
    have e : ((κ 0 * (y : Fin 3 → ℝ) 1 / (y : Fin 3 → ℝ) 0 : ℝ) : ℂ) *
        (((y : Fin 3 → ℝ) 0 / (κ 0 * (y : Fin 3 → ℝ) 1) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]
      have : κ 0 * (y : Fin 3 → ℝ) 1 / (y : Fin 3 → ℝ) 0 *
          ((y : Fin 3 → ℝ) 0 / (κ 0 * (y : Fin 3 → ℝ) 1)) = 1 := by
        field_simp
      rw [this, Complex.ofReal_one]
    linear_combination e - ((κ 0 * (y : Fin 3 → ℝ) 1 / (y : Fin 3 → ℝ) 0 : ℝ) : ℂ) *
      (((y : Fin 3 → ℝ) 0 / (κ 0 * (y : Fin 3 → ℝ) 1) : ℝ) : ℂ) * Complex.I_mul_I
  · -- the side from `-1` to `0`
    have hy0 : (y : Fin 3 → ℝ) 0 = 0 := hy
    have p1 : 0 < (y : Fin 3 → ℝ) 1 := by linarith
    have p2 : 0 < (y : Fin 3 → ℝ) 2 := by linarith
    have hD := shearPoint_den_pos hκ y.2
    change ((triRot 1 • shearFace κ hκ y : ℍ) : ℂ) =
      ((κ 1 * (y : Fin 3 → ℝ) 2 / (y : Fin 3 → ℝ) 1 : ℝ) : ℂ) * Complex.I
    rw [triRot_one_smul_coe, div_eq_iff (shearFace κ hκ y).ne_zero]
    apply Complex.ext
    · simp only [coe_shearFace, shearPoint, hy0, Complex.neg_re, Complex.add_re, Complex.one_re,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        Complex.mul_im]
      field_simp
      ring
    · simp only [coe_shearFace, shearPoint, hy0, Complex.neg_im, Complex.add_im, Complex.one_im,
        Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
        Complex.mul_im]
      field_simp
      ring
  · -- the side from `0` to `∞`
    have hy1 : (y : Fin 3 → ℝ) 1 = 0 := hy
    have p0 : 0 < (y : Fin 3 → ℝ) 0 := by linarith
    have p2 : 0 < (y : Fin 3 → ℝ) 2 := by linarith
    change ((triRot 2 • shearFace κ hκ y : ℍ) : ℂ) =
      ((κ 2 * (y : Fin 3 → ℝ) 0 / (y : Fin 3 → ℝ) 2 : ℝ) : ℂ) * Complex.I
    rw [triRot_two, one_smul]
    apply Complex.ext
    · simp [coe_shearFace, shearPoint, hy1]
    · simp only [coe_shearFace, shearPoint, hy1, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      field_simp
      ring

/-- The parametrisation is injective on the ideal triangle. -/
theorem shearPoint_injOn (hκ : ∀ i, 0 < κ i) :
    Set.InjOn (shearPoint κ) Surface.idealTriangle := by
  intro y hy y' hy' h
  have hD := shearPoint_den_pos hκ hy
  have hD' := shearPoint_den_pos hκ hy'
  have hm := shearPoint_weight_pos hκ hy
  have hs := idealTriangle_add_pos hy
  have hs' := idealTriangle_add_pos hy'
  have hsum := Surface.idealTriangle_sum_three hy
  have hsum' := Surface.idealTriangle_sum_three hy'
  have b0 := Surface.idealTriangle_nonneg hy 1
  have c0 := Surface.idealTriangle_nonneg hy 2
  have b0' := Surface.idealTriangle_nonneg hy' 1
  have c0' := Surface.idealTriangle_nonneg hy' 2
  have hk0 := hκ 0
  have hk1 := hκ 1
  have hk2 := hκ 2
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [shearPoint] at hre him
  -- the ratio of the coordinates `1` and `2`
  have h1 : y 1 ^ 2 * (y' 1 ^ 2 + κ 1 ^ 2 * y' 2 ^ 2) =
      y' 1 ^ 2 * (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) := by
    have := neg_injective hre
    rwa [div_eq_div_iff hD.ne' hD'.ne'] at this
  have h2 : (y 1 * y' 2) ^ 2 = (y' 1 * y 2) ^ 2 := by
    have hk : κ 1 ^ 2 ≠ 0 := (pow_pos hk1 2).ne'
    have : κ 1 ^ 2 * ((y 1 * y' 2) ^ 2 - (y' 1 * y 2) ^ 2) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd h' hk
    · linarith
  have h3 : y 1 * y' 2 = y' 1 * y 2 :=
    (sq_eq_sq₀ (mul_nonneg b0 c0') (mul_nonneg b0' c0)).1 h2
  have hb : y 1 * (y' 1 + y' 2) = y' 1 * (y 1 + y 2) := by linear_combination h3
  have hc : y 2 * (y' 1 + y' 2) = y' 2 * (y 1 + y 2) := by linear_combination -h3
  -- the half-circle terms are equal
  have ht : κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) =
      κ 1 * y' 1 * y' 2 / (y' 1 ^ 2 + κ 1 ^ 2 * y' 2 ^ 2) := by
    rw [div_eq_div_iff hD.ne' hD'.ne']
    linear_combination (κ 1 * (κ 1 ^ 2 * y 2 * y' 2 - y 1 * y' 1)) * h3
  have hE : y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2 =
      y' 0 * (y' 1 / κ 0 + κ 2 * y' 2) / (y' 1 + y' 2) ^ 2 := by linarith
  rw [div_eq_div_iff (pow_pos hs 2).ne' (pow_pos hs' 2).ne'] at hE
  have hms : (y 1 / κ 0 + κ 2 * y 2) * (y' 1 + y' 2) =
      (y' 1 / κ 0 + κ 2 * y' 2) * (y 1 + y 2) := by
    linear_combination (1 / κ 0) * hb + κ 2 * hc
  have ha : y 0 = 1 - (y 1 + y 2) := by linarith
  have ha' : y' 0 = 1 - (y' 1 + y' 2) := by linarith
  rw [ha, ha'] at hE
  have hss : y' 1 + y' 2 = y 1 + y 2 := by
    have hP : 0 < (y 1 / κ 0 + κ 2 * y 2) * (y' 1 + y' 2) := mul_pos hm hs'
    have : ((y' 1 + y' 2) - (y 1 + y 2)) * ((y 1 / κ 0 + κ 2 * y 2) * (y' 1 + y' 2)) = 0 := by
      linear_combination hE - (1 - (y' 1 + y' 2)) * (y 1 + y 2) * hms
    rcases mul_eq_zero.1 this with h' | h'
    · linarith
    · exact absurd h' hP.ne'
  rw [hss] at hb hc
  have e1 : y 1 = y' 1 := mul_right_cancel₀ hs.ne' hb
  have e2 : y 2 = y' 2 := mul_right_cancel₀ hs.ne' hc
  have e0 : y 0 = y' 0 := by linarith
  exact Surface.fin3_ext_cyclic 0 e0 e1 e2

/-- The parametrisation is injective. -/
theorem shearFace_injective (hκ : ∀ i, 0 < κ i) : Function.Injective (shearFace κ hκ) := by
  intro y y' h
  exact Subtype.ext (shearPoint_injOn hκ y.2 y'.2 (congrArg UpperHalfPlane.coe h))

/-- The values of the parametrisation lie in the closed standard triangle, on the inner side of
each of its three sides. -/
theorem sideFn_shearPoint_nonneg (hκ : ∀ i, 0 < κ i) {y : Fin 3 → ℝ}
    (hy : y ∈ Surface.idealTriangle) (k : Fin 3) : 0 ≤ sideFn k (shearPoint κ y) := by
  have hD := shearPoint_den_pos hκ hy
  have hm := shearPoint_weight_pos hκ hy
  have hs := idealTriangle_add_pos hy
  have a0 := Surface.idealTriangle_nonneg hy 0
  have b0 := Surface.idealTriangle_nonneg hy 1
  have c0 := Surface.idealTriangle_nonneg hy 2
  have hk1 := hκ 1
  fin_cases k
  · change 0 ≤ -(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) + 1
    have : -(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) + 1 =
        κ 1 ^ 2 * y 2 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) := by
      field_simp
      ring
    rw [this]
    positivity
  · have e : sideFn 1 (shearPoint κ y) =
        2 * (κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) *
          (y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2) +
        (y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2) ^ 2 := by
      simp only [sideFn, shearPoint, Complex.normSq_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp
      ring
    change 0 ≤ sideFn 1 (shearPoint κ y)
    rw [e]
    positivity
  · change 0 ≤ - -(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2))
    rw [neg_neg]
    positivity

/-- A value of the parametrisation lies on the side `k` of the standard triangle exactly when the
point lies on the side `k` of the triangle of barycentric coordinates. -/
theorem sideFn_shearPoint_eq_zero_iff (hκ : ∀ i, 0 < κ i) {y : Fin 3 → ℝ}
    (hy : y ∈ Surface.idealTriangle) (k : Fin 3) :
    sideFn k (shearPoint κ y) = 0 ↔ y (k + 2) = 0 := by
  have hD := shearPoint_den_pos hκ hy
  have hm := shearPoint_weight_pos hκ hy
  have hs := idealTriangle_add_pos hy
  have a0 := Surface.idealTriangle_nonneg hy 0
  have b0 := Surface.idealTriangle_nonneg hy 1
  have c0 := Surface.idealTriangle_nonneg hy 2
  have hk1 := hκ 1
  fin_cases k
  · change -(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) + 1 = 0 ↔ y 2 = 0
    have : -(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) + 1 =
        κ 1 ^ 2 * y 2 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) := by
      field_simp
      ring
    rw [this, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · rcases mul_eq_zero.1 h with h' | h'
        · exact absurd h' (pow_pos hk1 2).ne'
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h'
      · exact absurd h hD.ne'
    · intro h
      left
      rw [h]
      ring
  · have e : sideFn 1 (shearPoint κ y) =
        2 * (κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) *
          (y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2) +
        (y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2) ^ 2 := by
      simp only [sideFn, shearPoint, Complex.normSq_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      field_simp
      ring
    change sideFn 1 (shearPoint κ y) = 0 ↔ y 0 = 0
    rw [e]
    have t1 : 0 ≤ κ 1 * y 1 * y 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2) := by positivity
    constructor
    · intro h
      by_contra hne
      have a0' : 0 < y 0 := lt_of_le_of_ne a0 (Ne.symm hne)
      have t2 : 0 < y 0 * (y 1 / κ 0 + κ 2 * y 2) / (y 1 + y 2) ^ 2 := by positivity
      nlinarith [mul_nonneg t1 t2.le, pow_pos t2 2]
    · intro h
      rw [h]
      ring
  · change - -(y 1 ^ 2 / (y 1 ^ 2 + κ 1 ^ 2 * y 2 ^ 2)) = 0 ↔ y 1 = 0
    rw [neg_neg, div_eq_zero_iff]
    constructor
    · rintro (h | h)
      · exact pow_eq_zero_iff (two_ne_zero) |>.1 h
      · exact absurd h hD.ne'
    · intro h
      left
      rw [h]
      ring

end Teichmuller

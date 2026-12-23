/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.KleinFace

/-!
# Horocycles given by vectors of the plane

A non-zero vector `u` of the plane, up to sign, gives a horocycle of the upper half-plane: its
centre is the point `u.1 / u.2` at infinity and the horocycle is the level `1` of the positive
function `Teichmuller.horoHeight z u = |u.1 - z u.2|² / im z`, the horoball being where this
function is smaller than `1`.  As a function of `u` it is the positive quadratic form attached
to the point `z`; its bilinear form is `Teichmuller.horoPair z`.  Everything is invariant under
`SL(2, ℝ)`.

The sign of `Teichmuller.horoSide z u v = [u v] B_z(u, v)` tells on which side of the geodesic
between the centres of `u` and `v` the point `z` lies, and a point lies in the ideal triangle of
three vectors in counterclockwise order exactly when this sign is non-positive on its three
sides.

## Main definitions and statements

* `Teichmuller.horoHeight`, `Teichmuller.horoPair`, `Teichmuller.horoSide`.
* `Teichmuller.horoHeight_smul`, `Teichmuller.horoPair_smul`: invariance.
* `Teichmuller.horoHeight_mul_horoHeight`: Lagrange's identity.
* `Teichmuller.horoPair_div_sub`: how the cotangent of the angle under which a geodesic is seen
  changes when one of its ends moves.
* `Teichmuller.eq_kleinTri_horoSide`: the weights of a point in a triangle of vectors.
-/

open UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

/-- The height of the point `z` for the horocycle of the vector `u`: it is `1` on the horocycle
and smaller inside the horoball. -/
noncomputable def horoHeight (z : ℍ) (u : ℝ × ℝ) : ℝ :=
  ((u.1 - z.re * u.2) ^ 2 + (z.im * u.2) ^ 2) / z.im

/-- The bilinear form of `Teichmuller.horoHeight z`. -/
noncomputable def horoPair (z : ℍ) (u v : ℝ × ℝ) : ℝ :=
  ((u.1 - z.re * u.2) * (v.1 - z.re * v.2) + z.im * u.2 * (z.im * v.2)) / z.im

/-- The function whose sign gives the side of the geodesic from the centre of `u` to the centre
of `v` on which the point `z` lies. -/
noncomputable def horoSide (z : ℍ) (u v : ℝ × ℝ) : ℝ :=
  vecDet u v * horoPair z u v

/-- The determinant is antisymmetric. -/
theorem vecDet_swap (u v : ℝ × ℝ) : vecDet v u = -vecDet u v := by
  simp only [vecDet]; ring

/-- The side function changes sign when the two ends are exchanged. -/
theorem horoSide_swap (z : ℍ) (u v : ℝ × ℝ) : horoSide z v u = -horoSide z u v := by
  simp only [horoSide, horoPair, vecDet]; ring

/-- The bilinear form is symmetric. -/
theorem horoPair_comm (z : ℍ) (u v : ℝ × ℝ) : horoPair z v u = horoPair z u v := by
  simp only [horoPair]; ring

/-- The height of a non-zero vector is positive. -/
theorem horoHeight_pos (z : ℍ) {u : ℝ × ℝ} (hu : u ≠ 0) : 0 < horoHeight z u := by
  refine div_pos ?_ z.im_pos
  rcases eq_or_ne u.2 0 with h | h
  · have h1 : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 h)
    rw [h, mul_zero, mul_zero, sub_zero]
    positivity
  · have := mul_ne_zero z.im_pos.ne' h
    positivity

/-- The height is never negative. -/
theorem horoHeight_nonneg (z : ℍ) (u : ℝ × ℝ) : 0 ≤ horoHeight z u :=
  div_nonneg (by positivity) z.im_pos.le

/-- **Lagrange's identity** for the quadratic form of a point. -/
theorem horoHeight_mul_horoHeight (z : ℍ) (u v : ℝ × ℝ) :
    horoHeight z u * horoHeight z v = vecDet u v ^ 2 + horoPair z u v ^ 2 := by
  have := z.im_pos.ne'
  simp only [horoHeight, horoPair, vecDet]
  field_simp
  ring

/-- Moving one end of a geodesic: the change of the cotangent `B_z(p, q) / [p q]` of the angle
under which the point `z` sees it. -/
theorem horoPair_div_sub (z : ℍ) {p q c : ℝ × ℝ} (hpq : vecDet p q ≠ 0)
    (hpc : vecDet p c ≠ 0) :
    horoPair z p c / vecDet p c - horoPair z p q / vecDet p q =
      horoHeight z p * vecDet c q / (vecDet p c * vecDet p q) := by
  rw [div_sub_div _ _ hpc hpq]
  congr 1
  have := z.im_pos.ne'
  simp only [horoPair, horoHeight, vecDet]
  field_simp
  ring

/-- The bilinear form in complex coordinates. -/
theorem horoPair_eq_re (z : ℍ) (u v : ℝ × ℝ) : horoPair z u v =
    (((u.1 : ℂ) - (z : ℂ) * (u.2 : ℂ)) * starRingEnd ℂ ((v.1 : ℂ) - (z : ℂ) * (v.2 : ℂ))).re /
      z.im := by
  simp [horoPair, Complex.mul_re, Complex.mul_im]

/-- The form of a point, evaluated through a Möbius transformation. -/
theorem horoPair_smul (g : SL(2, ℝ)) (z : ℍ) (u v : ℝ × ℝ) :
    horoPair (g • z) (mobVec g u) (mobVec g v) = horoPair z u v := by
  set D : ℂ := ((g 1 0 : ℝ) : ℂ) * (z : ℂ) + ((g 1 1 : ℝ) : ℂ) with hD
  have hD0 : D ≠ 0 := sl2_denom_ne_zero g z
  have hdet : ((g 0 0 : ℝ) : ℂ) * (g 1 1 : ℝ) - (g 0 1 : ℝ) * (g 1 0 : ℝ) = 1 := by
    exact_mod_cast sl2_det g
  have key : ∀ w : ℝ × ℝ, ((mobVec g w).1 : ℂ) - ((g • z : ℍ) : ℂ) * ((mobVec g w).2 : ℂ) =
      ((w.1 : ℂ) - (z : ℂ) * (w.2 : ℂ)) / D := by
    intro w
    rw [sl2_smul_coe, ← hD, eq_div_iff hD0, sub_mul, mul_right_comm, div_mul_cancel₀ _ hD0, hD]
    simp only [mobVec]
    push_cast
    linear_combination ((w.1 : ℂ) - (z : ℂ) * (w.2 : ℂ)) * hdet
  have him : (g • z).im = z.im / Complex.normSq D := by
    rw [← coe_im, sl2_smul_coe, ← hD, Complex.div_im, ← sub_div]
    congr 1
    have h := sl2_det g
    simp [hD]
    linear_combination z.im * h
  have hn : Complex.normSq D ≠ 0 := fun h => hD0 (Complex.normSq_eq_zero.1 h)
  have hy := z.im_pos.ne'
  rw [horoPair_eq_re, horoPair_eq_re, key, key, him, map_div₀, div_mul_div_comm,
    Complex.mul_conj, Complex.div_ofReal_re]
  field_simp

/-- The height is invariant under Möbius transformations. -/
theorem horoHeight_smul (g : SL(2, ℝ)) (z : ℍ) (u : ℝ × ℝ) :
    horoHeight (g • z) (mobVec g u) = horoHeight z u := by
  have h : ∀ (w : ℍ) (v : ℝ × ℝ), horoHeight w v = horoPair w v v := fun w v => by
    simp only [horoHeight, horoPair]; ring
  rw [h, h, horoPair_smul]

/-- The side function is invariant under Möbius transformations. -/
theorem horoSide_smul (g : SL(2, ℝ)) (z : ℍ) (u v : ℝ × ℝ) :
    horoSide (g • z) (mobVec g u) (mobVec g v) = horoSide z u v := by
  rw [horoSide, horoSide, vecDet_mobVec, horoPair_smul]

/-- The weights `-S(V, W)`, `-S(W, U)`, `-S(U, V)` of a point in the triangle of three vectors
give back this point. -/
theorem eq_kleinTri_horoSide (z : ℍ) {U V W : ℝ × ℝ} (h : 0 < vecDet3 U V W) :
    (z : ℂ) = kleinTri U V W (-horoSide z V W) (-horoSide z W U) (-horoSide z U V) := by
  have hy := z.im_pos.ne'
  have hC : -horoSide z V W * U.2 ^ 2 + -horoSide z W U * V.2 ^ 2 + -horoSide z U V * W.2 ^ 2 =
      vecDet3 U V W / z.im := by
    simp only [horoSide, horoPair, vecDet3, vecDet]
    field_simp
    ring
  rw [kleinTri, hC, eq_kleinPoint_iff (div_pos h z.im_pos), Complex.normSq_apply, coe_re, coe_im]
  constructor
  · simp only [horoSide, horoPair, vecDet3, vecDet]
    field_simp
    ring
  · simp only [horoSide, horoPair, vecDet3, vecDet]
    field_simp
    ring

end Teichmuller

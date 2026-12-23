/-
The Jacobian of the gluing equations in the one-loop invariant.
-/
import Canon.KnotResurgence.OneLoopInvariant
import Canon.Lemmas.SpineCalculus.OneLoop.FlatteningMonomial

/-!
# The gluing Jacobian

The derivatives of the logarithms of `z`, `1/(1-z)`, `1-1/z` by that of `z` are
`1`, `z/(1-z)`, `1/(z-1)`.  The Jacobian of the gluing equations in these variables differs from
the matrix of the one-loop invariant by the factor `1-1/z` in each column.

## Main results

* `SpineCalculus.OneLoop.det_gluingMatrix_eq`: the matrix of the invariant and the Jacobian.
* `SpineCalculus.OneLoop.oneLoopInvariant_eq_det_gluingJacobian`: the one-loop invariant by the
  determinant of the Jacobian.
* `SpineCalculus.OneLoop.oneLoopInvariant_ne_zero_of_det_gluingJacobian`: it does not vanish with
  an invertible Jacobian.
* `SpineCalculus.OneLoop.oneLoopInvariant_eq_or_eq_neg_of_flattenings`: independence of the
  flattening.
-/

noncomputable section

open Finset Matrix
open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop

/-- The derivatives of the logarithms of the three edge parameters by the logarithm of `z`. -/
def shapeRatio (z : ℂ) (j : Fin 3) : ℂ :=
  sideVector z j / (1 - z)

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) {ι : Type*}

/-- The Jacobian of the gluing equations of the edges and of the loops, in the logarithms of
the shapes. -/
def gluingJacobian (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) (z : T.Tet → ℂ) :
    Matrix T.Tet T.Tet ℂ :=
  fun i t => ∑ j, (T.gluingMatrix e r L j i t : ℂ) * shapeRatio (z t) j

open Classical in
/-- The matrix of the one-loop invariant has as determinant that of the Jacobian times the product
of `1 - 1/z`. -/
theorem det_gluingMatrix_eq (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop)
    {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) :
    ((T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
          diagonal (fun t => (z t)⁻¹) +
        (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1).map (Int.cast : ℤ → ℂ) *
          diagonal (fun t => 1 - 1 / z t)).det =
      (gluingJacobian T e r L z).det * ∏ t, (1 - 1 / z t) := by
  rw [← det_diagonal (d := fun t => 1 - 1 / z t), ← det_mul]
  congr 1
  ext i t
  have h0 := (hz t).1
  have h1 : (1 : ℂ) - z t ≠ 0 := sub_ne_zero.2 (hz t).2.symm
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.map_apply, Matrix.sub_apply,
    gluingJacobian, Fin.sum_univ_three, shapeRatio, sideVector, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Int.cast_sub]
  field_simp
  ring

open Classical in
/-- **The one-loop invariant by the Jacobian**: its determinant times the product of `1 - 1/z`
and the monomial of the flattening, halved. -/
theorem oneLoopInvariant_eq_det_gluingJacobian (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet)
    (L : ι → T.CuspLoop) {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e r L z f =
      (gluingJacobian T e r L z).det * (∏ t, (1 - 1 / z t)) * flatteningMonomial T z f / 2 := by
  rw [oneLoopInvariant, det_gluingMatrix_eq T e r L hz, flatteningMonomial]

open Classical in
/-- The one-loop invariant does not vanish when the Jacobian is invertible. -/
theorem oneLoopInvariant_ne_zero_of_det_gluingJacobian {e : T.Tet ≃ T.Edge} {r : ι ↪ T.Tet}
    {L : ι → T.CuspLoop} {z : T.Tet → ℂ} (hz : ∀ t, z t ≠ 0 ∧ z t ≠ 1)
    (hJ : (gluingJacobian T e r L z).det ≠ 0) (f : T.Tet → Fin 3 → ℤ) :
    T.oneLoopInvariant e r L z f ≠ 0 := by
  rw [oneLoopInvariant_eq_det_gluingJacobian T e r L hz f]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero hJ (prod_ne_zero_iff.2 fun t _ => ?_))
    (flatteningMonomial_ne_zero T hz f)) two_ne_zero
  rw [one_div, sub_ne_zero]
  exact fun h => (hz t).2 (inv_eq_one.1 h.symm)

/-- **Independence of the flattening**: two flattenings, along any loops, give the same one-loop
invariant up to sign. -/
theorem oneLoopInvariant_eq_or_eq_neg_of_flattenings {z : T.Tet → ℂ} (hz : T.IsCompleteShape z)
    (e : T.Tet ≃ T.Edge) (r : ι ↪ T.Tet) (L : ι → T.CuspLoop) {L₁ L₂ : T.CuspLoop}
    {f f' : T.Tet → Fin 3 → ℤ} (hf : T.IsCombinatorialFlattening L₁ f)
    (hf' : T.IsCombinatorialFlattening L₂ f') :
    T.oneLoopInvariant e r L z f' = T.oneLoopInvariant e r L z f ∨
      T.oneLoopInvariant e r L z f' = -T.oneLoopInvariant e r L z f := by
  have hne := shape_ne_of_isCompleteShape hz
  rcases flatteningMonomial_eq_or_eq_neg T hz
    (fun t => (sum_eq_one_of_flattening hf' t).trans (sum_eq_one_of_flattening hf t).symm)
    (fun e => (edgeSum_eq_two_of_flattening hf' e).trans (edgeSum_eq_two_of_flattening hf e).symm)
    with h | h
  · exact .inl (by
      rw [oneLoopInvariant_eq_det_gluingJacobian T e r L hne, h,
        ← oneLoopInvariant_eq_det_gluingJacobian T e r L hne])
  · exact .inr (by
      rw [oneLoopInvariant_eq_det_gluingJacobian T e r L hne, h, mul_neg, neg_div,
        ← oneLoopInvariant_eq_det_gluingJacobian T e r L hne])

end SpineCalculus.OneLoop

end

/-
The sign of three orthogonal planes moved by an isometry that preserves the orientation.
-/
import Canon.Lemmas.Hyperbolic.Reflection.WallTransport
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# The sign of moved triples

For three pairwise orthogonal planes the determinant of their vectors and a vector of the
hyperboloid is never zero, so its sign does not depend on that vector.  An isometry preserving the
orientation multiplies it by a positive number.  Hence moved triples show the same sign.

## Main results

* `Manifold3.Pattern.tripleSign_transport`: the sign of a moved triple.
-/

open Matrix Hyperbolic UpperHalfSpace

noncomputable section

namespace Manifold3.Pattern

/-- The determinant of the vectors of three planes and a fourth vector. -/
def volumeWith (u v w : Wall) (x : Fin 4 → ℝ) : ℝ :=
  (Pi.basisFun ℝ (Fin 4)).det ![u.normalVector, v.normalVector, w.normalVector, x]

/-- The determinant is additive and homogeneous in the fourth vector. -/
theorem volumeWith_add_smul (u v w : Wall) (a b : ℝ) (x y : Fin 4 → ℝ) :
    volumeWith u v w (a • x + b • y) = a * volumeWith u v w x + b * volumeWith u v w y := by
  simp only [volumeWith, Pi.basisFun_det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The sign of three planes is minus that of their determinant with the base point. -/
theorem tripleSign_eq_neg_sign (u v w : Wall) :
    tripleSign u v w = -SignType.sign (volumeWith u v w (toHyperboloid basePoint)) := by
  have h : Matrix.det !![u.a, u.b.re, u.b.im, u.d; v.a, v.b.re, v.b.im, v.d;
      w.a, w.b.re, w.b.im, w.d; 1, 0, 0, 1] =
      (-2) * volumeWith u v w (toHyperboloid basePoint) := by
    simp only [volumeWith, Pi.basisFun_det_apply, toHyperboloid_basePoint]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, Wall.normalVector]
    ring
  rw [tripleSign, h, sign_mul, sign_neg (by norm_num : (-2 : ℝ) < 0)]
  simp

/-- With a timelike vector the determinant of three orthogonal planes is not zero. -/
theorem volumeWith_ne_zero {u v w : Wall} (huv : u.inner v = 0) (hvw : v.inner w = 0)
    (hwu : w.inner u = 0) {x : Fin 4 → ℝ} (hx : lorentz x x < 0) :
    volumeWith u v w x ≠ 0 := by
  set M : Matrix (Fin 4) (Fin 4) ℝ := of ![u.normalVector, v.normalVector, w.normalVector, x]
  set J : Matrix (Fin 4) (Fin 4) ℝ := diagonal ![-1, 1, 1, 1]
  have hJ : ∀ i j, (M * J * Mᵀ) i j = lorentz (M i) (M j) := fun i j => by
    simp [J, Matrix.mul_apply, Fin.sum_univ_four, lorentz_apply]
  have hG : M * J * Mᵀ = !![1, 0, 0, lorentz u.normalVector x;
      0, 1, 0, lorentz v.normalVector x; 0, 0, 1, lorentz w.normalVector x;
      lorentz u.normalVector x, lorentz v.normalVector x, lorentz w.normalVector x,
      lorentz x x] := by
    have e : ∀ a b : Fin 4 → ℝ, lorentz a b = lorentz b a := fun a b => by
      simp only [lorentz_apply]; ring
    ext i j
    rw [hJ]
    show lorentz (![u.normalVector, v.normalVector, w.normalVector, x] i)
      (![u.normalVector, v.normalVector, w.normalVector, x] j) = _
    fin_cases i <;> fin_cases j <;>
      simp [e x, ← Wall.inner_eq_lorentz, Wall.inner_self, huv, hvw, hwu,
        Wall.inner_comm v u, Wall.inner_comm w v, Wall.inner_comm u w]
  intro h0
  have hdet := congrArg Matrix.det hG
  rw [det_mul, det_mul, det_transpose, show M.det = 0 from
    (Pi.basisFun_det_apply _).symm.trans h0] at hdet
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove] at hdet
  nlinarith [sq_nonneg (lorentz u.normalVector x), sq_nonneg (lorentz v.normalVector x),
    sq_nonneg (lorentz w.normalVector x)]

/-- The sign of the determinant does not depend on the point of the hyperboloid. -/
theorem sign_volumeWith_eq {u v w : Wall} (huv : u.inner v = 0) (hvw : v.inner w = 0)
    (hwu : w.inner u = 0) (p q : UpperHalfSpace) :
    SignType.sign (volumeWith u v w (toHyperboloid p)) =
      SignType.sign (volumeWith u v w (toHyperboloid q)) := by
  set a := volumeWith u v w (toHyperboloid p) with ha
  set b := volumeWith u v w (toHyperboloid q) with hb
  have hne : ∀ r, volumeWith u v w (toHyperboloid r) ≠ 0 := fun r =>
    volumeWith_ne_zero huv hvw hwu (by rw [lorentz_toHyperboloid, dist_self, Real.cosh_zero]; norm_num)
  have key : ¬ a * b < 0 := fun hab => by
    refine volumeWith_ne_zero huv hvw hwu (x := (b * b) • toHyperboloid p + (-(a * b)) •
      toHyperboloid q) ?_ ?_
    · simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        lorentz_toHyperboloid, dist_self, Real.cosh_zero, dist_comm q p]
      nlinarith [mul_pos (neg_pos.2 hab) (mul_pos (mul_self_pos.2 (hne q)) (Real.cosh_pos (dist p q))),
        mul_self_pos.2 (mul_self_pos.2 (hne q)).ne', sq_nonneg (a * b)]
    · rw [volumeWith_add_smul]
      ring
  rcases lt_or_gt_of_ne (hne p) with h | h <;> rcases lt_or_gt_of_ne (hne q) with h' | h'
  · rw [sign_neg h, sign_neg h']
  · exact absurd (mul_neg_of_neg_of_pos h h') key
  · exact absurd (mul_neg_of_pos_of_neg h h') key
  · rw [sign_pos h, sign_pos h']

/-- **Moved triples show the same sign.** -/
theorem tripleSign_transport {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ orientationPreserving) {u v w u' v' w' : Wall}
    (hu : ∀ p, u'.value (g p) = u.value p) (hv : ∀ p, v'.value (g p) = v.value p)
    (hw : ∀ p, w'.value (g p) = w.value p) (huv : u.inner v = 0) (hvw : v.inner w = 0)
    (hwu : w.inner u = 0) : tripleSign u' v' w' = tripleSign u v w := by
  have e : volumeWith u' v' w' (toHyperboloid basePoint) =
      LinearMap.det (lorentzMap g : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) *
        volumeWith u v w (toHyperboloid (g⁻¹ basePoint)) := by
    rw [volumeWith, volumeWith, ← Module.Basis.det_comp]
    congr 1
    funext i
    fin_cases i <;>
      simp [Wall.normalVector_eq_lorentzMap hu, Wall.normalVector_eq_lorentzMap hv,
        Wall.normalVector_eq_lorentzMap hw, lorentzMap_toHyperboloid]
  rw [tripleSign_eq_neg_sign, tripleSign_eq_neg_sign, e, sign_mul,
    sign_pos (det_lorentzMap_pos hg), one_mul, sign_volumeWith_eq huv hvw hwu _ basePoint]

end Manifold3.Pattern

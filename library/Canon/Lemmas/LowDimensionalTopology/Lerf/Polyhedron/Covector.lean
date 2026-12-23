/-
Covectors of planes in the Klein model and their transport by isometries.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.FrontierCount.Klein
import Canon.Lemmas.Hyperbolic.VisualSphere.Basic

/-!
# Covectors of planes in the Klein model

The plane `⟪a, ·⟫ = 1` of a covector `a` is, on the hyperboloid, the orthogonal complement of the
vector `(1, a)`.  An isometry carries the covector to that of the image vector under its Lorentz
map, and multiplies `⟪a, klein ·⟫ - 1` by a positive factor that is bounded below.  A point with
a definite margin on the inner side of a plane is far from the plane when it is far from the
centre.

## Main results

* `LowDimensionalTopology.Polyhedron.inner_covectorMap_sub_one`: the transport of a height over a plane.
* `LowDimensionalTopology.Polyhedron.cosh_dist_mul_le`: the margin bounds the distance from the centre.
-/

open Real Set Hyperbolic Hyperbolic.UpperHalfSpace
open scoped RealInnerProductSpace

noncomputable section

namespace LowDimensionalTopology.Polyhedron

/-- The vector of the hyperboloid model of a covector. -/
def covectorVec (a : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ := ![1, a 0, a 1, a 2]

/-- The last three coordinates of a vector divided by the first. -/
def normalCoord (N : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![N 1 / N 0, N 2 / N 0, N 3 / N 0]

/-- The covector of the image of a plane under an isometry. -/
def covectorMap (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (a : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  normalCoord (lorentzMap g (covectorVec a))

/-- The Lorentz product with a point is an affine function of its Klein coordinate. -/
theorem lorentz_toHyperboloid_eq (p : UpperHalfSpace) (N : Fin 4 → ℝ) :
    lorentz (toHyperboloid p) N =
      toHyperboloid p 0 * (⟪WithLp.toLp 2 ![N 1, N 2, N 3], klein p⟫ - N 0) := by
  have hp := toHyperboloid_zero_pos p
  rw [lorentz_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [klein, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  field_simp
  ring

/-- The Lorentz product with the vector of a covector. -/
theorem lorentz_toHyperboloid_covectorVec (p : UpperHalfSpace) (a : EuclideanSpace ℝ (Fin 3)) :
    lorentz (toHyperboloid p) (covectorVec a) =
      toHyperboloid p 0 * (⟪a, klein p⟫ - 1) := by
  have ha : WithLp.toLp 2 ![a 0, a 1, a 2] = a := PiLp.ext fun i => by fin_cases i <;> rfl
  simp [lorentz_toHyperboloid_eq, covectorVec, ha]

/-- The Lorentz square of the vector of a covector. -/
theorem lorentz_covectorVec_self (a : EuclideanSpace ℝ (Fin 3)) :
    lorentz (covectorVec a) (covectorVec a) = ‖a‖ ^ 2 - 1 := by
  rw [lorentz_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [covectorVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Real.norm_eq_abs, sq_abs]
  ring

/-- The vector of the normalised coordinates is the vector divided by its first coordinate. -/
theorem covectorVec_normalCoord {N : Fin 4 → ℝ} (h : N 0 ≠ 0) :
    covectorVec (normalCoord N) = (N 0)⁻¹ • N := by
  funext i
  fin_cases i <;> simp [covectorVec, normalCoord, div_eq_inv_mul, h]

/-- The image vector has positive first coordinate when the preimage of the centre is on the
inner side. -/
theorem lorentzMap_covectorVec_zero_pos {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {a : EuclideanSpace ℝ (Fin 3)}
    (h : ⟪a, klein (g.symm basePoint)⟫ < 1) : 0 < lorentzMap g (covectorVec a) 0 := by
  have h1 := lorentz_lorentzMap g (toHyperboloid (g.symm basePoint)) (covectorVec a)
  rw [lorentzMap_toHyperboloid, g.apply_symm_apply, lorentz_toHyperboloid_covectorVec,
    toHyperboloid_basePoint] at h1
  have h2 : lorentz ![1, 0, 0, 0] (lorentzMap g (covectorVec a)) =
      -lorentzMap g (covectorVec a) 0 := by
    simp [lorentz_apply]
  rw [h2] at h1
  nlinarith [toHyperboloid_zero_pos (g.symm basePoint)]

/-- An isometry multiplies the height over a plane by a positive factor. -/
theorem inner_covectorMap_sub_one {g : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    {a : EuclideanSpace ℝ (Fin 3)}
    (h : ⟪a, klein (g.symm basePoint)⟫ < 1) (p : UpperHalfSpace) :
    ⟪covectorMap g a, klein (g p)⟫ - 1 =
      toHyperboloid p 0 / (toHyperboloid (g p) 0 * lorentzMap g (covectorVec a) 0) *
        (⟪a, klein p⟫ - 1) := by
  have hN := lorentzMap_covectorVec_zero_pos h
  have hgp := toHyperboloid_zero_pos (g p)
  have h1 := lorentz_toHyperboloid_covectorVec (g p) (covectorMap g a)
  rw [covectorMap, covectorVec_normalCoord hN.ne', map_smul, ← lorentzMap_toHyperboloid,
    lorentz_lorentzMap, lorentz_toHyperboloid_covectorVec, lorentzMap_toHyperboloid,
    smul_eq_mul] at h1
  rw [covectorMap]
  field_simp at h1 ⊢
  linarith

/-- The factor of `inner_covectorMap_sub_one` is bounded below. -/
theorem exp_neg_le_toHyperboloid_div (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    Real.exp (-dist basePoint (g basePoint)) ≤ toHyperboloid p 0 / toHyperboloid (g p) 0 := by
  rw [toHyperboloid_zero_eq, toHyperboloid_zero_eq, le_div_iff₀ (cosh_pos _),
    Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
  set D := dist basePoint (g basePoint)
  set x := dist basePoint p
  have hle : dist basePoint (g p) ≤ D + x := by
    refine (dist_triangle _ (g basePoint) _).trans (le_of_eq ?_)
    rw [g.dist_eq]
  refine (cosh_le_cosh.2 (abs_le_abs_of_nonneg dist_nonneg hle)).trans ?_
  rw [cosh_add, ← cosh_add_sinh D, add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (sinh_lt_cosh x).le
    (sinh_nonneg_iff.2 dist_nonneg)) _

/-- The Lorentz product is nonnegative on the orthogonal complement of a timelike vector. -/
theorem lorentz_self_nonneg_of_orthogonal {v U : Fin 4 → ℝ} (hU : lorentz U U = -1)
    (hvU : lorentz v U = 0) : 0 ≤ lorentz v v := by
  rw [lorentz_apply] at hU hvU ⊢
  by_contra hlt
  rw [not_le] at hlt
  have hcs : (v 1 * U 1 + v 2 * U 2 + v 3 * U 3) ^ 2 ≤
      (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * (U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2) := by
    nlinarith [sq_nonneg (v 1 * U 2 - v 2 * U 1), sq_nonneg (v 1 * U 3 - v 3 * U 1),
      sq_nonneg (v 2 * U 3 - v 3 * U 2)]
  rw [show v 1 * U 1 + v 2 * U 2 + v 3 * U 3 = v 0 * U 0 by linarith,
    show U 1 ^ 2 + U 2 ^ 2 + U 3 ^ 2 = U 0 ^ 2 - 1 by linarith] at hcs
  nlinarith [sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3), sq_nonneg (U 0)]

/-- A point with margin `c` inside a plane that is within `r` of it is not far from the centre. -/
theorem cosh_dist_mul_le {q s : UpperHalfSpace} {a : EuclideanSpace ℝ (Fin 3)} {r c : ℝ}
    (hq : ⟪a, klein q⟫ = 1)
    (hqs : dist q s ≤ r) (hs : ⟪a, klein s⟫ ≤ 1 - c) :
    cosh (dist basePoint s) * c ≤ sinh r * √(‖a‖ ^ 2 - 1) := by
  set N := covectorVec a with hN
  set Q := toHyperboloid q with hQ
  set v := toHyperboloid s - cosh (dist q s) • Q with hv
  have hQQ : lorentz Q Q = -1 := lorentz_toHyperboloid_self q
  have hNQ : lorentz Q N = 0 := by
    rw [hN, hQ, lorentz_toHyperboloid_covectorVec, hq, sub_self, mul_zero]
  have hsym : ∀ x y : Fin 4 → ℝ, lorentz x y = lorentz y x := fun x y => by
    rw [lorentz_apply, lorentz_apply]; ring
  have hvQ : lorentz v Q = 0 := by
    rw [hv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hQQ,
      hQ, lorentz_toHyperboloid, dist_comm s q]
    ring
  have hvv : lorentz v v = sinh (dist q s) ^ 2 := by
    rw [hv]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hQQ]
    rw [hQ, lorentz_toHyperboloid_self, lorentz_toHyperboloid, lorentz_toHyperboloid,
      dist_comm s q, sinh_sq]
    ring
  have hvN : lorentz v N = lorentz (toHyperboloid s) N := by
    rw [hv, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hNQ, smul_zero,
      sub_zero]
  have hNN : lorentz N N = ‖a‖ ^ 2 - 1 := lorentz_covectorVec_self a
  have hN0 : 0 ≤ lorentz N N := lorentz_self_nonneg_of_orthogonal hQQ (by rw [hsym, hNQ])
  have hsr : sinh (dist q s) ≤ sinh r := sinh_le_sinh.2 hqs
  have hs0 : 0 ≤ sinh (dist q s) := sinh_nonneg_iff.2 dist_nonneg
  have hdiscr : ∀ t : ℝ, 0 ≤ lorentz N N * (t * t) + 2 * lorentz v N * t + lorentz v v := by
    intro t
    have h := lorentz_self_nonneg_of_orthogonal (v := v + t • N) hQQ
      (by rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hvQ, hsym N, hNQ]
          simp)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsym N v] at h
    linarith
  have h := discrim_le_zero hdiscr
  rw [discrim, hvv] at h
  have hle : -lorentz v N ≤ sinh (dist q s) * √(lorentz N N) := by
    have h2 : lorentz v N ^ 2 ≤ (sinh (dist q s) * √(lorentz N N)) ^ 2 := by
      rw [mul_pow, sq_sqrt hN0]; linarith
    exact (neg_le_abs _).trans (abs_le_of_sq_le_sq h2 (by positivity))
  rw [hvN, hN, lorentz_toHyperboloid_covectorVec, toHyperboloid_zero_eq] at hle
  rw [← hNN]
  nlinarith [mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg (lorentz N N)),
    mul_le_mul_of_nonneg_left hs (cosh_pos (dist basePoint s)).le]

end LowDimensionalTopology.Polyhedron

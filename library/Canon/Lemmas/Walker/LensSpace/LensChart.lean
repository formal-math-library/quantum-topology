/-
A chart of the three-sphere that covers a torus in a lens space but for two circles.
-/
import Canon.Lemmas.Manifold3.CliffordChart

/-!
# Twisted Clifford charts

The Clifford torus `|z| = |w|` of the three-sphere covers a torus in a lens space.  On the latter,
less two circles, two angles `2 arctan x`, `2 arctan y` serve as coordinates, and the angles of `z`
and `w` are linear combinations of them.  With the latitude as third coordinate this gives a smooth
map of `ℝ³` to the three-sphere, which preserves orientation if the linear combinations do.

## Main definitions and results

* `ComparisonTheorems.Walker.twistedChart A`: the map, for the matrix `A` of the linear combinations.
* `ComparisonTheorems.Walker.twistedChart_preserves`: it preserves orientation if `A` has positive
  determinant.
-/

noncomputable section

open Manifold3 Metric Module
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

/-- The linear combination of the angles `2 arctan (v 0)` and `2 arctan (v 1)` with the coefficients
in the row `i` of the matrix `A`. -/
def twistedAngle (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  A i 0 * (2 * Real.arctan (v 0)) + A i 1 * (2 * Real.arctan (v 1))

/-- The twisted Clifford chart as a map into `ℝ⁴`. -/
def twistedMap (A : Matrix (Fin 2) (Fin 2) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (cliffordAngle (v 2)) * Real.cos (twistedAngle A 0 v),
    Real.cos (cliffordAngle (v 2)) * Real.sin (twistedAngle A 0 v),
    Real.sin (cliffordAngle (v 2)) * Real.cos (twistedAngle A 1 v),
    Real.sin (cliffordAngle (v 2)) * Real.sin (twistedAngle A 1 v)]

variable (A : Matrix (Fin 2) (Fin 2) ℝ)

/-- The first coordinate of the twisted chart. -/
theorem twistedMap_apply_zero (v : EuclideanSpace ℝ (Fin 3)) : twistedMap A v 0 =
    Real.cos (cliffordAngle (v 2)) * Real.cos (twistedAngle A 0 v) := rfl

/-- The second coordinate of the twisted chart. -/
theorem twistedMap_apply_one (v : EuclideanSpace ℝ (Fin 3)) : twistedMap A v 1 =
    Real.cos (cliffordAngle (v 2)) * Real.sin (twistedAngle A 0 v) := rfl

/-- The third coordinate of the twisted chart. -/
theorem twistedMap_apply_two (v : EuclideanSpace ℝ (Fin 3)) : twistedMap A v 2 =
    Real.sin (cliffordAngle (v 2)) * Real.cos (twistedAngle A 1 v) := rfl

/-- The fourth coordinate of the twisted chart. -/
theorem twistedMap_apply_three (v : EuclideanSpace ℝ (Fin 3)) : twistedMap A v 3 =
    Real.sin (cliffordAngle (v 2)) * Real.sin (twistedAngle A 1 v) := rfl

/-- The twisted chart lands on the unit sphere. -/
theorem norm_twistedMap (v : EuclideanSpace ℝ (Fin 3)) : ‖twistedMap A v‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four, twistedMap_apply_zero,
    twistedMap_apply_one, twistedMap_apply_two, twistedMap_apply_three]
  simp only [Real.norm_eq_abs, sq_abs]
  linear_combination
    Real.cos (cliffordAngle (v 2)) ^ 2 * Real.cos_sq_add_sin_sq (twistedAngle A 0 v) +
    Real.sin (cliffordAngle (v 2)) ^ 2 * Real.cos_sq_add_sin_sq (twistedAngle A 1 v) +
    Real.cos_sq_add_sin_sq (cliffordAngle (v 2))

/-- The twisted chart is smooth as a map into `ℝ⁴`. -/
theorem contDiff_twistedMap : ContDiff ℝ ∞ (twistedMap A) := by
  rw [contDiff_euclidean]
  intro i
  have hA : ∀ k : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) =>
      2 * Real.arctan (v k) := fun k =>
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).arctan
  have hB : ∀ i : Fin 2, ContDiff ℝ ∞ (twistedAngle A i) := fun i =>
    (contDiff_const.mul (hA 0)).add (contDiff_const.mul (hA 1))
  have hφ : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => cliffordAngle (v 2) := by
    unfold cliffordAngle
    exact contDiff_const.sub
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff).arctan.div_const 2)
  fin_cases i
  · exact hφ.cos.mul (hB 0).cos
  · exact hφ.cos.mul (hB 0).sin
  · exact hφ.sin.mul (hB 1).cos
  · exact hφ.sin.mul (hB 1).sin

/-- The **twisted Clifford chart** with the matrix `A`, a map of `ℝ³` to the unit sphere of `ℝ⁴`. -/
def twistedChart (v : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ⟨twistedMap A v, mem_sphere_zero_iff_norm.2 (norm_twistedMap A v)⟩

/-- The twisted chart is smooth. -/
theorem contMDiff_twistedChart : ContMDiff (𝓡 3) (𝓡 3) ∞ (twistedChart A) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere (n := 3)
    (contMDiff_iff_contDiff.2 (contDiff_twistedMap A))
    fun v => mem_sphere_zero_iff_norm.2 (norm_twistedMap A v)

/-- A linear combination of the two angles has the expected derivatives along the first two
coordinate lines. -/
theorem hasDerivAt_twistedAngle (i : Fin 2) (v : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun r : ℝ => twistedAngle A i (v + EuclideanSpace.single 0 r))
      (A i 0 * (2 / (1 + v 0 ^ 2))) 0 ∧
    HasDerivAt (fun r : ℝ => twistedAngle A i (v + EuclideanSpace.single 1 r))
      (A i 1 * (2 / (1 + v 1 ^ 2))) 0 := by
  constructor
  · refine (((hasDerivAt_two_arctan_add (v 0)).const_mul (A i 0)).add_const
      (A i 1 * (2 * Real.arctan (v 1)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => ?_)
    simp [twistedAngle]
  · refine (((hasDerivAt_two_arctan_add (v 1)).const_mul (A i 1)).const_add
      (A i 0 * (2 * Real.arctan (v 0)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun r => ?_)
    simp [twistedAngle]

/-- The first partial derivative of the twisted chart. -/
theorem fderiv_twistedMap_single_zero (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (twistedMap A) v (EuclideanSpace.single 0 1) =
      !₂[Real.cos (cliffordAngle (v 2)) *
          (-Real.sin (twistedAngle A 0 v) * (A 0 0 * (2 / (1 + v 0 ^ 2)))),
        Real.cos (cliffordAngle (v 2)) *
          (Real.cos (twistedAngle A 0 v) * (A 0 0 * (2 / (1 + v 0 ^ 2)))),
        Real.sin (cliffordAngle (v 2)) *
          (-Real.sin (twistedAngle A 1 v) * (A 1 0 * (2 / (1 + v 0 ^ 2)))),
        Real.sin (cliffordAngle (v 2)) *
          (Real.cos (twistedAngle A 1 v) * (A 1 0 * (2 / (1 + v 0 ^ 2))))] := by
  have hd : DifferentiableAt ℝ (twistedMap A) v :=
    ((contDiff_twistedMap A).differentiable (by simp)).differentiableAt
  have h (i : Fin 2) := (hasDerivAt_twistedAngle A i v).1
  have h0 : v + (EuclideanSpace.single 0 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = v := by simp
  have h2 (r : ℝ) : (v + EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 3)) 2 = v 2 := by simp
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 0 0 ?_
    simp only [twistedMap_apply_zero, h2]
    exact ((h 0).cos.const_mul _).congr_deriv (by rw [h0]; rfl)
  · refine fderiv_single_apply_eq hd 0 1 ?_
    simp only [twistedMap_apply_one, h2]
    exact ((h 0).sin.const_mul _).congr_deriv (by rw [h0]; rfl)
  · refine fderiv_single_apply_eq hd 0 2 ?_
    simp only [twistedMap_apply_two, h2]
    exact ((h 1).cos.const_mul _).congr_deriv (by rw [h0]; rfl)
  · refine fderiv_single_apply_eq hd 0 3 ?_
    simp only [twistedMap_apply_three, h2]
    exact ((h 1).sin.const_mul _).congr_deriv (by rw [h0]; rfl)

/-- The second partial derivative of the twisted chart. -/
theorem fderiv_twistedMap_single_one (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (twistedMap A) v (EuclideanSpace.single 1 1) =
      !₂[Real.cos (cliffordAngle (v 2)) *
          (-Real.sin (twistedAngle A 0 v) * (A 0 1 * (2 / (1 + v 1 ^ 2)))),
        Real.cos (cliffordAngle (v 2)) *
          (Real.cos (twistedAngle A 0 v) * (A 0 1 * (2 / (1 + v 1 ^ 2)))),
        Real.sin (cliffordAngle (v 2)) *
          (-Real.sin (twistedAngle A 1 v) * (A 1 1 * (2 / (1 + v 1 ^ 2)))),
        Real.sin (cliffordAngle (v 2)) *
          (Real.cos (twistedAngle A 1 v) * (A 1 1 * (2 / (1 + v 1 ^ 2))))] := by
  have hd : DifferentiableAt ℝ (twistedMap A) v :=
    ((contDiff_twistedMap A).differentiable (by simp)).differentiableAt
  have h (i : Fin 2) := (hasDerivAt_twistedAngle A i v).2
  have h0 : v + (EuclideanSpace.single 1 (0 : ℝ) : EuclideanSpace ℝ (Fin 3)) = v := by simp
  have h2 (r : ℝ) : (v + EuclideanSpace.single 1 r : EuclideanSpace ℝ (Fin 3)) 2 = v 2 := by simp
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 1 0 ?_
    simp only [twistedMap_apply_zero, h2]
    exact ((h 0).cos.const_mul _).congr_deriv (by rw [h0]; rfl)
  · refine fderiv_single_apply_eq hd 1 1 ?_
    simp only [twistedMap_apply_one, h2]
    exact ((h 0).sin.const_mul _).congr_deriv (by rw [h0]; rfl)
  · refine fderiv_single_apply_eq hd 1 2 ?_
    simp only [twistedMap_apply_two, h2]
    exact ((h 1).cos.const_mul _).congr_deriv (by rw [h0]; rfl)
  · refine fderiv_single_apply_eq hd 1 3 ?_
    simp only [twistedMap_apply_three, h2]
    exact ((h 1).sin.const_mul _).congr_deriv (by rw [h0]; rfl)

/-- The third partial derivative of the twisted chart. -/
theorem fderiv_twistedMap_single_two (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (twistedMap A) v (EuclideanSpace.single 2 1) =
      !₂[Real.sin (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.cos (twistedAngle A 0 v),
        Real.sin (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.sin (twistedAngle A 0 v),
        -Real.cos (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) * Real.cos (twistedAngle A 1 v),
        -Real.cos (cliffordAngle (v 2)) * (1 / (1 + v 2 ^ 2) / 2) *
          Real.sin (twistedAngle A 1 v)] := by
  have hd : DifferentiableAt ℝ (twistedMap A) v :=
    ((contDiff_twistedMap A).differentiable (by simp)).differentiableAt
  have h1 := hasDerivAt_cos_cliffordAngle_add (v 2)
  have h2 := hasDerivAt_sin_cliffordAngle_add (v 2)
  have ha (i : Fin 2) (r : ℝ) :
      twistedAngle A i (v + EuclideanSpace.single 2 r) = twistedAngle A i v := by
    simp [twistedAngle]
  have hv (r : ℝ) : (v + EuclideanSpace.single 2 r : EuclideanSpace ℝ (Fin 3)) 2 = v 2 + r := by
    simp
  ext i
  fin_cases i
  · refine fderiv_single_apply_eq hd 2 0 ?_
    simp only [twistedMap_apply_zero, ha, hv]
    exact h1.mul_const _
  · refine fderiv_single_apply_eq hd 2 1 ?_
    simp only [twistedMap_apply_one, ha, hv]
    exact h1.mul_const _
  · refine fderiv_single_apply_eq hd 2 2 ?_
    simp only [twistedMap_apply_two, ha, hv]
    exact h2.mul_const _
  · refine fderiv_single_apply_eq hd 2 3 ?_
    simp only [twistedMap_apply_three, ha, hv]
    exact h2.mul_const _

variable {A}

/-- If the matrix has positive determinant, the twisted chart preserves orientation. -/
theorem twistedChart_preserves (hA : 0 < A 0 0 * A 1 1 - A 0 1 * A 1 0) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
      (twistedChart A) := by
  intro v
  have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (twistedChart A) v :=
    (contMDiff_twistedChart A).mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hf]
  have hcons : (Fin.cons ((twistedChart A v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) (fun j : Fin 3 => fderiv ℝ (fun y =>
          ((twistedChart A y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
            EuclideanSpace ℝ (Fin 4))) v (EuclideanSpace.single j (1 : ℝ))) :
        Fin 4 → EuclideanSpace ℝ (Fin 4)) =
      ![twistedMap A v, fderiv ℝ (twistedMap A) v (EuclideanSpace.single 0 1),
        fderiv ℝ (twistedMap A) v (EuclideanSpace.single 1 1),
        fderiv ℝ (twistedMap A) v (EuclideanSpace.single 2 1)] := by
    ext j : 1
    fin_cases j <;> rfl
  rw [hcons, det_basisFun_fin_four, fderiv_twistedMap_single_zero,
    fderiv_twistedMap_single_one, fderiv_twistedMap_single_two, twistedMap_apply_zero,
    twistedMap_apply_one, twistedMap_apply_two, twistedMap_apply_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hcf := cos_cliffordAngle_pos (v 2)
  have hsf := sin_cliffordAngle_pos (v 2)
  have h0 : 0 < 2 / (1 + v 0 ^ 2) := by positivity
  have h1 : 0 < 2 / (1 + v 1 ^ 2) := by positivity
  have h2 : 0 < 1 / (1 + v 2 ^ 2) / 2 := by positivity
  have ha := Real.cos_sq_add_sin_sq (twistedAngle A 0 v)
  have hb := Real.cos_sq_add_sin_sq (twistedAngle A 1 v)
  have hc := Real.cos_sq_add_sin_sq (cliffordAngle (v 2))
  generalize 2 / (1 + v 0 ^ 2) = B at *
  generalize 2 / (1 + v 1 ^ 2) = C at *
  generalize 1 / (1 + v 2 ^ 2) / 2 = D at *
  refine lt_of_lt_of_eq (?_ : 0 <
    (Real.cos (cliffordAngle (v 2)) * Real.sin (cliffordAngle (v 2))) *
    (Real.cos (twistedAngle A 0 v) ^ 2 + Real.sin (twistedAngle A 0 v) ^ 2) *
    (Real.cos (twistedAngle A 1 v) ^ 2 + Real.sin (twistedAngle A 1 v) ^ 2) *
    (Real.cos (cliffordAngle (v 2)) ^ 2 + Real.sin (cliffordAngle (v 2)) ^ 2) *
    (A 0 0 * A 1 1 - A 0 1 * A 1 0) * B * C * D) (by ring)
  rw [ha, hb, hc]
  positivity

end ComparisonTheorems.Walker

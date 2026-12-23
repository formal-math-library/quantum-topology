import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Sphere
import Canon.Lemmas.LinearAlgebra.Orientation.ProdLine
import Canon.Manifold.Orientation.Euclidean
import Canon.Manifold.Orientation.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# Orientation of a map of the annulus into the plane

A map of `S¹ × ℝ` into the plane reverses orientation where the derivatives along the angle and
along the line have negative determinant.
-/

open scoped Manifold ContDiff
open Module Metric

noncomputable section

namespace Manifold

/-- The point of the unit circle of the plane at the angle `v 0`. -/
def anglePoint (v : EuclideanSpace ℝ (Fin 1)) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨!₂[Real.cos (v 0), Real.sin (v 0)], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]⟩

/-- Every point of the circle has an angle. -/
theorem exists_anglePoint_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ v, anglePoint v = x := by
  set z : ℂ := ⟨(x : EuclideanSpace ℝ (Fin 2)) 0, (x : EuclideanSpace ℝ (Fin 2)) 1⟩ with hz
  have hn : ‖z‖ = 1 := by
    have h : ‖(x : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at h
    rw [Complex.norm_def, Complex.normSq_apply, Real.sqrt_eq_one]
    simp only [Real.norm_eq_abs, sq_abs] at h
    simp only [hz]
    linarith [h, sq ((x : EuclideanSpace ℝ (Fin 2)) 0), sq ((x : EuclideanSpace ℝ (Fin 2)) 1)]
  have hz0 : z ≠ 0 := fun h => by simp [h] at hn
  refine ⟨EuclideanSpace.single 0 z.arg, Subtype.ext (PiLp.ext fun i => ?_)⟩
  fin_cases i
  · simpa [anglePoint, hn] using Complex.cos_arg hz0
  · simpa [anglePoint, hn] using Complex.sin_arg z

/-- The angle parametrisation of the circle has this velocity in the plane. -/
theorem hasFDerivAt_coe_anglePoint (v : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun w => (anglePoint w : EuclideanSpace ℝ (Fin 2)))
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
        (!₂[-Real.sin (v 0), Real.cos (v 0)] : EuclideanSpace ℝ (Fin 2))) v := by
  have hp : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) => w 0)
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) v :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine ((Real.hasDerivAt_cos _).comp_hasFDerivAt v hp).congr_fderiv ?_
    ext w
    simp [mul_comm]
  · refine ((Real.hasDerivAt_sin _).comp_hasFDerivAt v hp).congr_fderiv ?_
    ext w
    simp [mul_comm]

/-- The angle parametrisation of the circle is smooth. -/
theorem contMDiff_anglePoint : ContMDiff (𝓡 1) (𝓡 1) ∞ anglePoint := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 2)
  have hv : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) => v 0 :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have h : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 1) =>
      (!₂[Real.cos (v 0), Real.sin (v 0)] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact Real.contDiff_cos.comp hv
    · exact Real.contDiff_sin.comp hv
  exact (h.contMDiff.codRestrict_sphere (n := 1) fun v => (anglePoint v).2).congr fun v => rfl

/-- The angle parametrisation of the circle preserves orientation. -/
theorem preservesAt_anglePoint (v : EuclideanSpace ℝ (Fin 1)) :
    (Orientation.euclidean 1).PreservesAt (sphereOrientation 1) anglePoint v := by
  rw [preservesAt_euclidean_sphereOrientation_iff 1
    ((contMDiff_anglePoint v).mdifferentiableAt (by simp))]
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr,
    Fin.cons_zero, Fin.cons_one, (hasFDerivAt_coe_anglePoint v).fderiv]
  simp only [anglePoint, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp
  nlinarith [Real.sin_sq_add_cos_sq (v 0)]

/-- A map of `S¹ × ℝ` into the plane reverses orientation at the point at the angle `v 0` and the
height `t` if its velocities along the angle and along the line have negative determinant. -/
theorem Orientation.preservesAt_neg_of_angle_det_neg
    {A : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 2)}
    {v t : EuclideanSpace ℝ (Fin 1)}
    (hA : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) A (anglePoint v, t))
    {D₁ D₂ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (h₁ : HasFDerivAt (fun w => A (anglePoint w, t)) D₁ v)
    (h₂ : HasFDerivAt (fun w => A (anglePoint v, w)) D₂ t)
    (hdet : D₁ (EuclideanSpace.single 0 1) 0 * D₂ (EuclideanSpace.single 0 1) 1 -
      D₁ (EuclideanSpace.single 0 1) 1 * D₂ (EuclideanSpace.single 0 1) 0 < 0) :
    ((sphereOrientation 1).prod (Orientation.euclidean 1)).PreservesAt
      (-Orientation.euclidean 2) A (anglePoint v, t) := by
  have hc := (contMDiff_anglePoint v).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (id : EuclideanSpace ℝ (Fin 1) → _) t :=
    mdifferentiableAt_id
  have hjd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1))
      (Prod.map anglePoint id) (v, t) :=
    MDifferentiableAt.prodMap hc hid
  refine Orientation.PreservesAt.of_comp_right (j := Prod.map anglePoint id) (w := (v, t))
    (Orientation.PreservesAt.prodMap (preservesAt_anglePoint v)
      (Orientation.preservesAt_id _ t) hc hid) ?_ hA hjd
  set G := A ∘ Prod.map anglePoint id with hG
  have hGd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓡 2) G (v, t) :=
    hA.comp (v, t) hjd
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) = 2 := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
  set e := (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis with he
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (e.prod e).reindex finSumFinEquiv
  have hB0 : B 0 = (e 0, 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_zero e e
  have hB1 : B 1 = (0, e 0) := _root_.Orientation.prod_reindex_finSumFinEquiv_one e e
  refine Orientation.preservesAt_neg_of_basis_det_neg hn finrank_euclideanSpace_fin B
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis ?_ ?_ ?_
  · have hb : ((Orientation.euclidean 1).prod (Orientation.euclidean 1)).toFun (v, t) =
        _root_.Orientation.prod
          (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
          (e.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation := by
      rw [Basis.orientation_reindex]
      rfl
    exact hb.trans (_root_.Orientation.prod_orientation_of_finrank_eq_one
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin hn e e B hB0 hB1)
  · exact (Basis.orientation_reindex _ _).symm
  · have hs : ∀ a b : EuclideanSpace ℝ (Fin 1),
        mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) G (v, t) (a, b) = D₁ a + D₂ b := fun a b => by
      refine (mfderiv_prod_eq_add_apply hGd).trans ?_
      simp only [hG, Function.comp_def, Prod.map_apply, id, mfderiv_eq_fderiv, h₁.fderiv,
        h₂.fderiv]
      rfl
    have key : ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 2), u 0 0 * u 1 1 - u 0 1 * u 1 0 < 0 →
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det u < 0 := by
      intro u hu
      rw [Basis.det_apply, Matrix.det_fin_two]
      simp only [Basis.toMatrix_apply, EuclideanSpace.basisFun_toBasis, PiLp.basisFun_repr]
      linarith
    refine key (fun i => mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 2) G (v, t) (B i)) ?_
    have e0 : e 0 = EuclideanSpace.single 0 1 := by simp [he]
    simp only [hB0, hB1, hs, map_zero, add_zero, zero_add, e0]
    exact hdet

end Manifold

/-
The solid angle form of a plane in a complex coordinate.
-/
import Canon.Lemmas.StatementNotions.SeamAgreement.SolidAngle
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The solid angle form of a plane

## Main results

* `StatementNotions.exists_unit_orthogonal`: a plane has an orthonormal basis with a given vector.
* `StatementNotions.solidAngle_mul_detForm`: in an orthonormal complex coordinate the solid angle form
  of a plane is the differential of the argument, over `2 π`.
-/

open Set Function Module
open scoped RealInnerProductSpace
open AngularForm MeasureTheory

noncomputable section

namespace StatementNotions

/-- The determinant of the plane. -/
theorem detForm_two (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    detForm (AngularForm.stdBasis 2) v = v 0 0 * v 1 1 - v 0 1 * v 1 0 := by
  have h : detForm (AngularForm.stdBasis 2) v = (AngularForm.stdBasis 2).det v := rfl
  rw [h, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, AngularForm.stdBasis]
  ring

/-- A plane in a Euclidean space is spanned by a given unit vector of it and an orthogonal one. -/
theorem exists_unit_orthogonal {N : ℕ}
    {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)} (hB : Injective B)
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (hνB : ν ∈ range B) :
    ∃ τ : EuclideanSpace ℝ (Fin N), ‖τ‖ = 1 ∧ ⟪τ, ν⟫ = 0 ∧
      ∀ v, B v = ⟪τ, B v⟫ • τ + ⟪ν, B v⟫ • ν := by
  obtain ⟨u₀, rfl⟩ := hνB
  set l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (B u₀) ∘L B
  have hl : ∀ v, l v = ⟪B u₀, B v⟫ := fun v => rfl
  have hl1 : l u₀ = 1 := by rw [hl, real_inner_self_eq_norm_sq, hν, one_pow]
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := l.toLinearMap) (by simp))
  have hlu : l u = 0 := hu
  have hBu : ‖B u‖ ≠ 0 := norm_ne_zero_iff.2 ((map_ne_zero_iff B hB).2 hu0)
  have hli : LinearIndependent ℝ ![u, u₀] := by
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have h1 := congrArg l hab
    rw [map_add, map_smul, map_smul, hlu, hl1, smul_zero, zero_add, map_zero, smul_eq_mul,
      mul_one] at h1
    rw [h1, zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.1 hab).resolve_right hu0, h1⟩
  refine ⟨‖B u‖⁻¹ • B u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hBu], ?_,
    fun v => ?_⟩
  · rw [real_inner_smul_left, real_inner_comm, ← hl, hlu, mul_zero]
  · obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (show v ∈ Submodule.span ℝ {u, u₀} by
      have h := hli.span_eq_top_of_card_eq_finrank (by simp)
      rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty] at h
      exact h ▸ Submodule.mem_top)
    have h1 : ⟪B u, B u₀⟫ = 0 := by rw [real_inner_comm, ← hl, hlu]
    have h2 : ⟪B u₀, B (a • u + b • u₀)⟫ = b := by
      rw [← hl, map_add, map_smul, map_smul, hlu, hl1]
      simp
    rw [h2, map_add, map_smul, map_smul, real_inner_smul_left, inner_add_right, inner_smul_right,
      inner_smul_right, h1, real_inner_self_eq_norm_sq, smul_smul]
    congr 2
    field_simp
    ring

/-- **The solid angle form of a plane** in an orthonormal complex coordinate of it. -/
theorem solidAngle_mul_detForm {N : ℕ}
    {B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin N)} {τ ν : EuclideanSpace ℝ (Fin N)}
    (hτ : ‖τ‖ = 1) (hν : ‖ν‖ = 1) (hτν : ⟪τ, ν⟫ = 0) {T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ}
    (hT : ∀ v, B v = (T v).re • τ + (T v).im • ν) {χ : ℝ} (hχ1 : χ * χ = 1)
    (hχ : 0 ≤ χ * ((T (EuclideanSpace.single 0 1)).re * (T (EuclideanSpace.single 1 1)).im -
      (T (EuclideanSpace.single 0 1)).im * (T (EuclideanSpace.single 1 1)).re))
    (d : EuclideanSpace ℝ (Fin 2)) (ξ : Fin 1 → EuclideanSpace ℝ (Fin 2)) :
    χ * (solidAngle (n := 1) B d * detForm (AngularForm.stdBasis 2) (Fin.cons d ξ)) =
      (2 * Real.pi)⁻¹ * (T (ξ 0) / T d).im := by
  let κ : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toLinearEquiv
  have hκ : ∀ z, κ z 0 = z.re ∧ κ z 1 = z.im := fun z => by
    constructor <;> simp [κ, Complex.orthonormalBasisOneI_repr_apply]
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := κ ∘ₗ T
  have hnorm : ∀ a b : ℝ, ‖a • τ + b • ν‖ ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
    rw [norm_add_sq_real, norm_smul, norm_smul, hτ, hν, real_inner_smul_left, inner_smul_right, hτν]
    simp
  let J : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) :=
    { toFun := fun a => a 0 • τ + a 1 • ν
      map_add' := fun a b => by
        show (a 0 + b 0) • τ + (a 1 + b 1) • ν = (a 0 • τ + a 1 • ν) + (b 0 • τ + b 1 • ν)
        module
      map_smul' := fun c a => by
        show (c * a 0) • τ + (c * a 1) • ν = c • (a 0 • τ + a 1 • ν)
        module
      norm_map' := fun a => by
        have h : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
            sq_abs, sq_abs]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h]
        exact hnorm _ _ }
  have hBJ : B.toLinearMap = J.toLinearMap ∘ₗ S := LinearMap.ext fun v => by
    show B v = κ (T v) 0 • τ + κ (T v) 1 • ν
    rw [(hκ _).1, (hκ _).2, hT]
  have hdet : B.toLinearMap.normDet = |LinearMap.det S| := by
    rw [hBJ, LinearMap.normDet_comp_of_finrank_eq _ _ rfl, J.normDet_eq_one, one_mul,
      LinearMap.normDet_eq_abs_det]
  have harea : ∀ d ξ : EuclideanSpace ℝ (Fin 2), (T d).re * (T ξ).im - (T d).im * (T ξ).re =
      LinearMap.det S * (d 0 * ξ 1 - d 1 * ξ 0) := fun d ξ => by
    have h := (AngularForm.stdBasis 2).det_comp S ![d, ξ]
    rw [show (AngularForm.stdBasis 2).det (S ∘ ![d, ξ]) = _ from detForm_two (S ∘ ![d, ξ]),
      show (AngularForm.stdBasis 2).det ![d, ξ] = _ from detForm_two ![d, ξ]] at h
    rw [← (hκ (T d)).1, ← (hκ (T d)).2, ← (hκ (T ξ)).1, ← (hκ (T ξ)).2]
    exact h
  have hsign : χ * |LinearMap.det S| = LinearMap.det S := by
    have h := harea (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    rw [h] at hχ
    have h1 : 0 ≤ χ * LinearMap.det S := by simpa using hχ
    have h2 : |χ| = 1 := by
      rw [← Real.sqrt_sq_eq_abs, sq, hχ1, Real.sqrt_one]
    rw [← one_mul |LinearMap.det S|, ← h2, ← abs_mul, abs_of_nonneg h1, ← mul_assoc, hχ1, one_mul]
  have hBd : ‖B d‖ ^ 2 = Complex.normSq (T d) := by
    rw [hT, hnorm, Complex.normSq_apply]
    ring
  have hvol : volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
    rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k := 1) (by simp)]
    simp [Real.pi_pos.le]
  have hdξ : detForm (AngularForm.stdBasis 2) (Fin.cons d ξ) = d 0 * ξ 0 1 - d 1 * ξ 0 0 :=
    detForm_two (Fin.cons d ξ)
  have hsolid : solidAngle (n := 1) B d =
      |LinearMap.det S| * ((2 * Real.pi)⁻¹ * (Complex.normSq (T d))⁻¹) := by
    rw [← hdet, ← hBd, ← hvol]
    rfl
  rw [hsolid, hdξ, ← mul_assoc, ← mul_assoc, hsign, mul_right_comm, ← harea,
    Complex.div_im]
  ring

end StatementNotions

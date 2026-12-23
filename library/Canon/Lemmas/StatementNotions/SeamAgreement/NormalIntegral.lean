/-
Integrals over a Euclidean space by tangential and normal parts.
-/
import Canon.Lemmas.Manifold.AngularForm.Algebra
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tangential and normal parts

For an injective linear map `A` of Euclidean spaces the integral of a function of the coordinates
`(A† A)⁻¹ A† x` times a function of the part of `x` normal to the range of `A` is a product.  The
integral of a radial function along a ray is determined by its integral over the space.

## Main results

* `StatementNotions.integral_tangential_mul_normal`: the product.
* `StatementNotions.integral_ray_of_radial`: the integral along a ray.
-/

open MeasureTheory Module Set Function
open scoped RealInnerProductSpace

noncomputable section

namespace StatementNotions

open AngularForm

variable {d N : ℕ} {A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin N)}

/-- The normal vectors have the coordinates zero. -/
theorem leftInv_eq_zero {c : EuclideanSpace ℝ (Fin N)}
    (hc : c ∈ (LinearMap.range A.toLinearMap)ᗮ) : leftInv A c = 0 := by
  have h1 : adjointCLM A c = 0 := by
    refine ext_inner_right ℝ fun b => ?_
    rw [adjointCLM_apply, ContinuousLinearMap.adjoint_inner_left, inner_zero_left, real_inner_comm]
    exact hc _ ⟨b, rfl⟩
  show Ring.inverse (gramMap A) (adjointCLM A _) = 0
  rw [h1, map_zero]

/-- The integral over the range of a function of the coordinates. -/
theorem integral_range_leftInv (hA : A ∈ immersive) (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ p : LinearMap.range A.toLinearMap, F (leftInv A p) =
      √(LinearMap.det (A.adjoint ∘L A).toLinearMap) * ∫ b, F b := by
  set K := LinearMap.range A.toLinearMap
  have hinj := injective_of_mem_immersive hA
  have hfin : finrank ℝ K = d := by
    rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin]
  let U : K ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    ((stdOrthonormalBasis ℝ K).reindex (finCongr hfin)).repr
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    U.toLinearIsometry.toLinearMap ∘ₗ A.toLinearMap.rangeRestrict
  have hdet : |LinearMap.det S| = √(LinearMap.det (A.adjoint ∘L A).toLinearMap) := by
    rw [← LinearMap.normDet_eq_abs_det, LinearMap.normDet_comp_of_finrank_eq _ _ (by simp [hfin]),
      U.toLinearIsometry.normDet_eq_one, one_mul, LinearMap.rangeRestrict,
      LinearMap.normDet_codRestrict, ← Real.sqrt_sq A.toLinearMap.normDet_nonneg]
    exact congrArg _ A.normDet_sq
  have hS0 : LinearMap.det S ≠ 0 := by
    rw [Ne, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]
    exact U.injective.comp fun x y h => hinj (congrArg Subtype.val h)
  have hSC : ∀ b, leftInv A (U.symm (S b)) = b := fun b => by
    simp only [S, LinearMap.comp_apply]
    refine (congrArg (fun p : K => leftInv A p) (U.symm_apply_apply _)).trans ?_
    exact leftInv_apply_self hA b
  set h : EuclideanSpace ℝ (Fin d) → ℝ := fun y => F (leftInv A (U.symm y))
  have h1 : ∫ p : K, F (leftInv A p) = ∫ y, h y :=
    (U.symm.measurePreserving.integral_comp U.symm.toMeasurableEquiv.measurableEmbedding
      fun p : K => F (leftInv A p)).symm
  have h2 : ∫ b, F b = |(LinearMap.det S)⁻¹| * ∫ y, h y := by
    let T := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.2 hS0)).toContinuousLinearEquiv
    have hemb : MeasurableEmbedding S :=
      (show ⇑T.toHomeomorph = ⇑S from funext fun x => by simp [T]) ▸
        T.toHomeomorph.measurableEmbedding
    rw [show (∫ b, F b) = ∫ b, h (S b) by simp only [h, hSC], ← hemb.integral_map,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hS0, integral_smul_measure,
      ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  rw [h1, h2, ← hdet, ← mul_assoc, ← abs_mul, mul_inv_cancel₀ hS0, abs_one, one_mul]

/-- **The product.** -/
theorem integral_tangential_mul_normal (hA : A ∈ immersive) (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → ℝ) :
    ∫ x, F (leftInv A x) * G (x - rangeProj A x) =
      √(LinearMap.det (A.adjoint ∘L A).toLinearMap) * (∫ b, F b) *
        ∫ c : (LinearMap.range A.toLinearMap)ᗮ, G c := by
  set K := LinearMap.range A.toLinearMap
  rw [← integral_range_leftInv hA F]
  have hmp : MeasurePreserving
      (K.orthogonalDecomposition.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (K × Kᗮ)).symm) :=
    K.orthogonalDecomposition.measurePreserving.trans
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod K Kᗮ)
  have h := (hmp.symm.integral_comp (MeasurableEquiv.measurableEmbedding _)
    fun x => F (leftInv A x) * G (x - rangeProj A x)).symm
  rw [h, ← integral_prod_mul (fun p : K => F (leftInv A p)) fun c : Kᗮ => G c]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have h0 : leftInv A (z.2 : EuclideanSpace ℝ (Fin N)) = 0 := leftInv_eq_zero z.2.2
  obtain ⟨b, hb⟩ := z.1.2
  have hz : rangeProj A (z.1 : EuclideanSpace ℝ (Fin N)) = z.1 := by
    rw [← hb]
    exact rangeProj_apply_self hA b
  have hx : (K.orthogonalDecomposition.toMeasurableEquiv.trans
      (MeasurableEquiv.toLp 2 (K × Kᗮ)).symm).symm z =
        (z.1 : EuclideanSpace ℝ (Fin N)) + z.2 := by
    simp
  simp only [hx, map_add, h0, add_zero, rangeProj_apply A (z.2 : EuclideanSpace ℝ (Fin N)),
    map_zero, hz, add_sub_cancel_left]

/-- **The integral along a ray.** -/
theorem integral_ray_of_radial {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ∀ x y, ‖x‖ = ‖y‖ → g x = g y) (hi : ∫ x, g x = 1) {v : EuclideanSpace ℝ (Fin N)}
    (hv : v ≠ 0) :
    ∫ ρ in Ioi (0 : ℝ), ρ ^ (N - 1) * g (ρ • v) =
      (N * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1))⁻¹ * (‖v‖ ^ N)⁻¹ := by
  have hr : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := ⟨⟨v, 0, hv⟩⟩
  have hN : N ≠ 0 := by
    rintro rfl
    exact hv (Subsingleton.elim _ _)
  set f : ℝ → ℝ := fun τ => g (τ • (‖v‖⁻¹ • v))
  have hf : ∀ x, g x = f ‖x‖ := fun x => hg _ _ (by
    rw [norm_smul, norm_smul, norm_norm, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne', mul_one])
  have h1 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin N))) f
  simp only [← hf, hi, finrank_euclideanSpace_fin, smul_eq_mul, nsmul_eq_mul] at h1
  have h2 : ∫ ρ in Ioi (0 : ℝ), ρ ^ (N - 1) * g (ρ • v) =
      (‖v‖ ^ N)⁻¹ * ∫ τ in Ioi (0 : ℝ), τ ^ (N - 1) * f τ := by
    have h3 := integral_comp_mul_right_Ioi (fun τ => τ ^ (N - 1) * f τ) 0 hr
    rw [zero_mul, smul_eq_mul] at h3
    have h4 : ∀ ρ, (ρ * ‖v‖) ^ (N - 1) * f (ρ * ‖v‖) = ‖v‖ ^ (N - 1) * (ρ ^ (N - 1) * g (ρ • v)) :=
      fun ρ => by
        simp only [f, smul_smul]
        rw [mul_assoc ρ, mul_inv_cancel₀ hr.ne', mul_one, mul_pow]
        ring
    simp only [h4, integral_const_mul] at h3
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h3 ⊢
    rw [pow_succ, mul_inv, mul_assoc, ← h3, ← mul_assoc, inv_mul_cancel₀ (pow_pos hr m).ne',
      one_mul]
  rw [h2, mul_comm, ← one_mul (∫ τ in Ioi (0 : ℝ), τ ^ (N - 1) * f τ)]
  refine congrArg (· * (‖v‖ ^ N)⁻¹) ?_
  rw [one_mul]
  refine (inv_eq_of_mul_eq_one_right ?_).symm
  rw [mul_assoc]
  exact h1.symm

end StatementNotions

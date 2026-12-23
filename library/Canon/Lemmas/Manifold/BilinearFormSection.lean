import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Families of bilinear forms on a vector space as sections

A family of bilinear forms on a real normed space `F`, indexed by the points of `F`, is a
section of the bundle of bilinear forms on the tangent spaces of the manifold `F`. The section
is of class `C^m` exactly when the family is, as a map from `F` to the space of bilinear forms.

The product of a `C^m` function with a fixed bilinear form is such a family of class `C^m`.

For a positive definite bilinear form on a space of finite dimension, the vectors `v` with
`B(v, v) < 1` form a bounded set.
-/

open scoped Manifold ContDiff
open Bundle

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

set_option backward.isDefEq.respectTransparency false in
/-- A family `G` of bilinear forms on a real normed space `F` is a `C^m` section of the bundle
of bilinear forms on the tangent spaces of `F` exactly when it is a `C^m` map. -/
theorem contMDiff_bilinearFormSection_iff {m : WithTop ℕ∞} (G : F → F →L[ℝ] F →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, F).prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) m
      (fun p : F => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
        (E := fun p : F => TangentSpace 𝓘(ℝ, F) p →L[ℝ] TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) p (G p)) ↔
      ContDiff ℝ m G := by
  rw [← contMDiff_iff_contDiff]
  refine forall_congr' fun x₀ => ?_
  rw [contMDiffAt_section]
  have : (fun x => (trivializationAt (F →L[ℝ] F →L[ℝ] ℝ)
      (fun p : F => TangentSpace 𝓘(ℝ, F) p →L[ℝ] TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ) x₀
        ⟨x, G x⟩).2) = G := by
    funext x
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]
  rw [this]

/-- For a positive definite bilinear form `B` on a real normed space of finite dimension, the
set of the vectors `v` with `B(v, v) < 1` is bounded. -/
theorem isBounded_setOf_posDef_lt_one [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : Bornology.IsBounded {v : F | B v v < 1} := by
  rcases subsingleton_or_nontrivial F with hF | hF
  · exact (Set.toFinite _).isBounded
  have hcont : Continuous fun v : F => B v v :=
    B.isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : F) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hc : 0 < B u u := hB u fun h0 => by simp [h0] at hu1
  refine (Metric.isBounded_iff_subset_closedBall (0 : F)).2 ⟨max 1 (B u u)⁻¹, fun v hv => ?_⟩
  rw [mem_closedBall_zero_iff]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hmem : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h1 : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin hmem
  have h2 : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = (‖v‖⁻¹) ^ 2 * B v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have h3 : B u u * ‖v‖ ^ 2 ≤ B v v := by
    rw [h2] at h1
    have := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
    rwa [mul_right_comm, ← mul_pow, inv_mul_cancel₀ hn.ne', one_pow, one_mul] at this
  have h4 : B u u * ‖v‖ ^ 2 < 1 := lt_of_le_of_lt h3 hv
  by_cases h5 : ‖v‖ ≤ 1
  · exact le_max_of_le_left h5
  · refine le_max_of_le_right ?_
    rw [le_inv_comm₀ hn hc, ← one_div, le_div_iff₀ hn]
    have h6 : 1 < ‖v‖ := not_le.1 h5
    nlinarith

/-- For a positive definite bilinear form `B` on a real normed space of finite dimension, the
set of the vectors `v` with `B(v, v) < 1` is bounded in the sense of von Neumann. -/
theorem isVonNBounded_setOf_posDef_lt_one [FiniteDimensional ℝ F] (B : F →L[ℝ] F →L[ℝ] ℝ)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) : Bornology.IsVonNBounded ℝ {v : F | B v v < 1} :=
  (NormedSpace.isVonNBounded_iff ℝ).2 (isBounded_setOf_posDef_lt_one B hB)

/-- The product of a `C^m` function with a fixed bilinear form is a `C^m` family of bilinear
forms. -/
theorem contDiff_smul_bilinearForm {m : WithTop ℕ∞} {c : F → ℝ} (hc : ContDiff ℝ m c)
    (B : F →L[ℝ] F →L[ℝ] ℝ) : ContDiff ℝ m fun p => c p • B := by
  have : IsBoundedSMul ℝ (F →L[ℝ] F →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  exact hc.smul contDiff_const

/-- A bilinear form `B` on `ℝⁿ` is given by its coefficients on the standard basis:
`B(v, w) = ∑ vⁱ wʲ B(e_i, e_j)`. -/
theorem bilinearForm_eq_sum_single {n : ℕ}
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    B v w = ∑ i, ∑ j, v i * w j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have hv := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have hw := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr w
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at hv hw
  conv_lhs => rw [← hv, ← hw]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

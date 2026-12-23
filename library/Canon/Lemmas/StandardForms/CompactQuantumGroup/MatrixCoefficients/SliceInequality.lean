import Canon.Lemmas.Analysis.CStarAlgebra.StateSlice

/-!
# The Cauchy–Schwarz inequality for slices by a state

For a state `φ` of `A` and elements `z`, `w` of `A ⊗ B` the slice `E = φ ⊗ id` satisfies
`‖E (z* w)‖ ^ 2 ≤ ‖E (z* z)‖ ‖E (w* w)‖`.

## Main results

* `norm_leftSlice_star_mul_sq_le`: the inequality.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace
open CStarAlgebra CStarMinTensor

universe u

namespace StandardForms.CompactQuantumGroup

variable {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A matrix element of the slice by a vector functional. -/
theorem inner_algSlice (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (y : A ⊗[ℂ] B)
    (η ξ : K) :
    ⟪η, ρ (algSlice π Ω y) ξ⟫_ℂ =
      ⟪Ω ⊗ₜ[ℂ] η,
        ({ H := H, K := K, left := π, right := ρ } : CStarRepPair A B).tensorHom y
          (Ω ⊗ₜ[ℂ] ξ)⟫_ℂ := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [algSlice_tmul, map_smul, smul_apply, inner_smul_right]
    refine Eq.trans ?_
      (congrArg _ (CStarRepPair.tensorHom_tmul_apply { H := H, K := K, left := π, right := ρ }
        a b Ω ξ)).symm
    exact (TensorProduct.inner_tmul (𝕜 := ℂ) Ω (π a Ω) η (ρ b ξ)).symm
  | add y z hy hz => simp only [map_add, add_apply, inner_add_right, hy, hz]

/-- The Cauchy–Schwarz inequality for the slice by a vector functional, for finite sums of
elementary tensors. -/
theorem norm_algSlice_star_mul_sq_le (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (Ω : H) (z w : A ⊗[ℂ] B) :
    ‖algSlice π Ω (star z * w)‖ ^ 2 ≤
      ‖algSlice π Ω (star z * z)‖ * ‖algSlice π Ω (star w * w)‖ := by
  rcases subsingleton_or_nontrivial B with hB | hB
  · rw [Subsingleton.elim (algSlice π Ω (star z * w)) 0, norm_zero, zero_pow two_ne_zero]
    positivity
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  obtain ⟨K, _, _, _, ρ, ξ, hξ, hattain⟩ :=
    CStarAlgebra.exists_unit_vector_norm_apply (algSlice π Ω (star z * w))
  let P : CStarRepPair A B := { H := H, K := K, left := π, right := ρ }
  have hP : ∀ (x y : A ⊗[ℂ] B) (η ζ : K), ⟪η, ρ (algSlice π Ω (star x * y)) ζ⟫_ℂ =
      ⟪P.tensorHom x (Ω ⊗ₜ η : P.H ⊗[ℂ] P.K), P.tensorHom y (Ω ⊗ₜ ζ)⟫_ℂ := by
    intro x y η ζ
    rw [inner_algSlice, map_mul]
    change ⟪(Ω ⊗ₜ η : P.H ⊗[ℂ] P.K), P.tensorHom (star x) (P.tensorHom y (Ω ⊗ₜ ζ))⟫_ℂ = _
    have hadj := P.tensorHom_adjoint (star x) (Ω ⊗ₜ η : P.H ⊗[ℂ] P.K)
      (P.tensorHom y (Ω ⊗ₜ ζ))
    rw [star_star] at hadj
    exact hadj.symm
  have hsq : ∀ (x : A ⊗[ℂ] B) (η : K),
      ‖P.tensorHom x (Ω ⊗ₜ η : P.H ⊗[ℂ] P.K)‖ ^ 2 ≤ ‖algSlice π Ω (star x * x)‖ * ‖η‖ ^ 2 := by
    intro x η
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← hP]
    refine (re_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left ((ρ _).le_of_opNorm_le
      (NonUnitalStarAlgHom.norm_apply_le ρ _) η) (norm_nonneg η)).trans_eq ?_
    ring
  set η := ρ (algSlice π Ω (star z * w)) ξ with hη
  have h1 : ‖η‖ ^ 2 ≤ ‖P.tensorHom z (Ω ⊗ₜ η : P.H ⊗[ℂ] P.K)‖ *
      ‖P.tensorHom w (Ω ⊗ₜ ξ : P.H ⊗[ℂ] P.K)‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    nth_rw 2 [hη]
    rw [hP]
    exact re_inner_le_norm (𝕜 := ℂ) (P.tensorHom z (Ω ⊗ₜ η : P.H ⊗[ℂ] P.K))
      (P.tensorHom w (Ω ⊗ₜ ξ : P.H ⊗[ℂ] P.K))
  have hξ2 : ‖ξ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg ξ) hξ
  have h2 : (‖η‖ ^ 2) ^ 2 ≤ ‖η‖ ^ 2 *
      (‖algSlice π Ω (star z * z)‖ * ‖algSlice π Ω (star w * w)‖) := by
    refine (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans ?_
    rw [mul_pow]
    refine (mul_le_mul (hsq z η) ((hsq w ξ).trans (mul_le_of_le_one_right (norm_nonneg _) hξ2))
      (sq_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [← hattain]
  rcases (sq_nonneg ‖η‖).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · rw [sq (‖η‖ ^ 2)] at h2
    exact le_of_mul_le_mul_left h2 h0

/-- The Cauchy–Schwarz inequality for the slice by a state. -/
theorem norm_leftSlice_star_mul_sq_le {φ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap)
    (z w : CStarMinTensor A B) :
    ‖leftSlice φ (star z * w)‖ ^ 2 ≤
      ‖leftSlice φ (star z * z)‖ * ‖leftSlice φ (star w * w)‖ := by
  obtain ⟨H, _, _, _, π, Ω, -, h⟩ := hφ.exists_gns
  simp only [ContinuousLinearMap.coe_coe] at h
  have hS : (leftSlice φ : CStarMinTensor A B →L[ℂ] B) = vectorSlice π Ω :=
    clm_ext fun a b => by rw [leftSlice_tmul hφ, vectorSlice_tmul, h]
  simp only [hS]
  refine denseRange_ofAlgTensor.induction_on₂ ?_ (fun x y => ?_) z w
  · exact isClosed_le (by fun_prop) (by fun_prop)
  · simp only [← map_star, ← map_mul, vectorSlice_ofAlgTensor]
    exact norm_algSlice_star_mul_sq_le π Ω x y

/-- The square root form of the inequality. -/
theorem norm_leftSlice_star_mul_le {φ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap)
    (z w : CStarMinTensor A B) :
    ‖leftSlice φ (star z * w)‖ ≤
      √‖leftSlice φ (star z * z)‖ * √‖leftSlice φ (star w * w)‖ := by
  rw [← Real.sqrt_mul (norm_nonneg _)]
  exact Real.le_sqrt_of_sq_le (norm_leftSlice_star_mul_sq_le hφ z w)

end StandardForms.CompactQuantumGroup

end

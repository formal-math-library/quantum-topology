import Canon.Lemmas.VonNeumann.SpatialTensor.Commutation

/-!
# Central elements of a spatial tensor product

The slices of a central element of `M ⊗̄ N` are central in the factors. So on a product `p ⊗ q`
of projections below which the centres of `M` and `N` are scalar, a central element is a scalar.

## Main results

* `VonNeumannAlgebra.exists_mul_map_eq_smul`: the statement.
-/

universe u

open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

open HilbertTensor

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}

/-- A compression of an operator between two embeddings of a space commutes with what the
embeddings intertwine with an operator commuting with it. -/
theorem adjoint_comp_comp_comm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {x : E →L[ℂ] E} {X c : F →L[ℂ] F} {R R' : E →L[ℂ] F} (h : X ∘L R = R ∘L x)
    (h' : star X ∘L R' = R' ∘L star x) (hc : X * c = c * X) :
    x * (ContinuousLinearMap.adjoint R' ∘L c ∘L R) =
      (ContinuousLinearMap.adjoint R' ∘L c ∘L R) * x := by
  have e : ContinuousLinearMap.adjoint R' ∘L X = x ∘L ContinuousLinearMap.adjoint R' := by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    show ⟪w, ContinuousLinearMap.adjoint R' (X v)⟫_ℂ = ⟪w, x (ContinuousLinearMap.adjoint R' v)⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.adjoint_inner_left X,
      ← ContinuousLinearMap.adjoint_inner_left x, ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (⟪·, v⟫_ℂ) (DFunLike.congr_fun h' w)
  refine ContinuousLinearMap.ext fun v => ?_
  show x (ContinuousLinearMap.adjoint R' (c (R v))) = ContinuousLinearMap.adjoint R' (c (R (x v)))
  have h₁ : X (c (R v)) = c (R (x v)) :=
    (DFunLike.congr_fun hc (R v)).trans (congrArg c (DFunLike.congr_fun h v))
  have h₂ : ContinuousLinearMap.adjoint R' (X (c (R v))) =
      x (ContinuousLinearMap.adjoint R' (c (R v))) := DFunLike.congr_fun e (c (R v))
  rw [← h₂, h₁]

omit [CompleteSpace H] [CompleteSpace K] in
/-- `x ⊗ 1` passes through tensoring with a vector on the right. -/
theorem leftAmp_comp_flip_tensorCLM (x : H →L[ℂ] H) (η : K) :
    leftAmp x ∘L (tensorCLM (H := H) (K := K)).flip η = tensorCLM.flip η ∘L x :=
  ContinuousLinearMap.ext fun ξ => leftAmp_tensorVector x ξ η

omit [CompleteSpace H] [CompleteSpace K] in
/-- `1 ⊗ y` passes through tensoring with a vector on the left. -/
theorem rightAmp_comp_tensorCLM (y : K →L[ℂ] K) (ξ : H) :
    rightAmp y ∘L tensorCLM (H := H) (K := K) ξ = tensorCLM ξ ∘L y :=
  ContinuousLinearMap.ext fun η => rightAmp_tensorVector y ξ η

/-- **The slices of a central element are central.** -/
theorem slice_left_mem_centre {c : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hc : c ∈ spatialTensor M N) (hc' : c ∈ (spatialTensor M N).commutant) (η η' : K) :
    ContinuousLinearMap.adjoint ((tensorCLM (H := H) (K := K)).flip η') ∘L c ∘L
        tensorCLM.flip η ∈ M ∧
      ContinuousLinearMap.adjoint ((tensorCLM (H := H) (K := K)).flip η') ∘L c ∘L
        tensorCLM.flip η ∈ M.commutant := by
  have key : ∀ x : H →L[ℂ] H, leftAmp x * c = c * leftAmp x →
      x * (ContinuousLinearMap.adjoint ((tensorCLM (H := H) (K := K)).flip η') ∘L c ∘L
          tensorCLM.flip η) =
        (ContinuousLinearMap.adjoint ((tensorCLM (H := H) (K := K)).flip η') ∘L c ∘L
          tensorCLM.flip η) * x := fun x hx =>
    adjoint_comp_comp_comm (leftAmp_comp_flip_tensorCLM x η)
      (by rw [leftAmp_eq_map, star_map, star_one, ← leftAmp_eq_map]
          exact leftAmp_comp_flip_tensorCLM _ η') hx
  refine ⟨?_, mem_commutant_iff.2 fun x hx => key x (mem_commutant_iff.1 hc' _
    (leftAmp_mem_spatialTensor hx))⟩
  rw [← commutant_commutant M]
  refine mem_commutant_iff.2 fun x hx => key x ?_
  have h := mem_commutant_iff.1 (map_mem_commutant_spatialTensor (N := N) hx
    (one_mem N.commutant)) c hc
  rw [← leftAmp_eq_map] at h
  exact h.symm

/-- **The slices of a central element are central.** -/
theorem slice_right_mem_centre {c : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hc : c ∈ spatialTensor M N) (hc' : c ∈ (spatialTensor M N).commutant) (ξ ξ' : H) :
    ContinuousLinearMap.adjoint (tensorCLM (H := H) (K := K) ξ') ∘L c ∘L tensorCLM ξ ∈ N ∧
      ContinuousLinearMap.adjoint (tensorCLM (H := H) (K := K) ξ') ∘L c ∘L tensorCLM ξ ∈
        N.commutant := by
  have key : ∀ y : K →L[ℂ] K, rightAmp y * c = c * rightAmp y →
      y * (ContinuousLinearMap.adjoint (tensorCLM (H := H) (K := K) ξ') ∘L c ∘L tensorCLM ξ) =
        (ContinuousLinearMap.adjoint (tensorCLM (H := H) (K := K) ξ') ∘L c ∘L tensorCLM ξ) * y :=
    fun y hy => adjoint_comp_comp_comm (rightAmp_comp_tensorCLM y ξ)
      (by rw [rightAmp_eq_map, star_map, star_one, ← rightAmp_eq_map]
          exact rightAmp_comp_tensorCLM _ ξ') hy
  refine ⟨?_, mem_commutant_iff.2 fun y hy => key y (mem_commutant_iff.1 hc' _
    (rightAmp_mem_spatialTensor hy))⟩
  rw [← commutant_commutant N]
  refine mem_commutant_iff.2 fun y hy => key y ?_
  have h := mem_commutant_iff.1 (map_mem_commutant_spatialTensor (M := M)
    (one_mem M.commutant) hy) c hc
  rw [← rightAmp_eq_map] at h
  exact h.symm

/-- **A central element is scalar on a product of projections below which both centres are.** -/
theorem exists_mul_map_eq_smul {c : HilbertTensor H K →L[ℂ] HilbertTensor H K}
    (hc : c ∈ spatialTensor M N) (hc' : c ∈ (spatialTensor M N).commutant)
    {p : H →L[ℂ] H} (hp : IsStarProjection p)
    (hP : ∀ z ∈ M, z ∈ M.commutant → ∃ k : ℂ, z * p = k • p) {q : K →L[ℂ] K}
    (hQ : ∀ z ∈ N, z ∈ N.commutant → ∃ k : ℂ, z * q = k • q) :
    ∃ k : ℂ, c * map p q = k • map p q := by
  by_cases hp0 : p = 0
  · refine ⟨0, HilbertTensor.ext fun ξ η => ?_⟩
    rw [mul_apply_eq_comp, zero_smul, zero_apply, map_tensorVector, hp0, zero_apply]
    simp [tensorVector, UniformSpace.Completion.coe_zero]
  obtain ⟨v, hv⟩ : ∃ v, p v ≠ 0 := by
    by_contra h
    exact hp0 (ContinuousLinearMap.ext fun v => not_not.1 (not_exists.1 h v))
  set e := (‖p v‖ : ℂ)⁻¹ • p v with he
  have hpe : p e = e := by
    rw [he, map_smul, ← mul_apply_eq_comp, hp.isIdempotentElem.eq]
  have hne : ⟪e, e⟫_ℂ = 1 := by
    rw [he, inner_self_eq_norm_sq_to_K, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    simp
  obtain ⟨hb, hb'⟩ := slice_right_mem_centre hc hc' e e
  obtain ⟨k, hk⟩ := hQ _ hb hb'
  refine ⟨k, HilbertTensor.ext fun ξ η => ?_⟩
  have key : ∀ η', ∀ u, ⟪tensorVector u η', c (tensorVector (p ξ) (q η))⟫_ℂ =
      k * (⟪u, p ξ⟫_ℂ * ⟪η', q η⟫_ℂ) := fun η' u => by
    obtain ⟨ha, ha'⟩ := slice_left_mem_centre hc hc' (q η) η'
    obtain ⟨l, hl⟩ := hP _ ha ha'
    have h₁ : ∀ u w, ⟪tensorVector u η', c (tensorVector (p w) (q η))⟫_ℂ = l * ⟪u, p w⟫_ℂ := by
      intro u w
      have h := congrArg (fun T : H →L[ℂ] H => ⟪u, T w⟫_ℂ) hl
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_right] at h
      exact h
    have h₂ : ⟪tensorVector e η', c (tensorVector e (q η))⟫_ℂ = k * ⟪η', q η⟫_ℂ := by
      have h := congrArg (fun T : K →L[ℂ] K => ⟪η', T η⟫_ℂ) hk
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right, smul_apply, inner_smul_right] at h
      exact h
    have h₃ := h₁ e e
    rw [hpe, hne, mul_one, h₂] at h₃
    rw [h₁, ← h₃]
    ring
  rw [mul_apply_eq_comp, smul_apply, map_tensorVector, ← sub_eq_zero,
    ← inner_self_eq_zero (𝕜 := ℂ)]
  refine DFunLike.congr_fun (g := (0 : HilbertTensor H K →L[ℂ] ℂ))
    (f := innerSL ℂ (c (tensorVector (p ξ) (q η)) - k • tensorVector (p ξ) (q η))) ?_ _
  refine HilbertTensor.ext fun u η' => ?_
  rw [innerSL_apply_apply, zero_apply, ← inner_conj_symm, inner_sub_right, key, inner_smul_right,
    inner_tensorVector, sub_self, map_zero]

end VonNeumannAlgebra

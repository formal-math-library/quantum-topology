import Canon.Analysis.CStarAlgebra.MinTensorMap
import Canon.Lemmas.QuantumGroup.Corep.InvariantSubspace
import Canon.Lemmas.StandardForms.CompactQuantumGroup.MatrixCoefficients.RegularPairing
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compact intertwiners of the regular corepresentation

For a vector `η` the map `q ↦ Λ (c η q)` of the coefficient map `c` of the regular corepresentation
is compact, because cancellation makes `c η` a norm limit of maps of finite rank; by coassociativity
it intertwines `c` with itself, and by cancellation so does its adjoint.  The maps separate vectors
on both sides.

Coassociativity is used through a `*`-homomorphism `Γ` with the values of `Δ ⊗ id` on elementary
tensors.

## Main results

* `isCompactOperator_regCoeff`, `intertwines_regOp`, `intertwines_adjoint_regOp`.
* `eq_zero_of_forall_regOp_apply`, `eq_zero_of_regOp_eq_zero`.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar QuantumCorep
open scoped InnerProductSpace

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {h : StrongDual ℂ A} {Λ : A →L[ℂ] H}

/-- A unital `*`-homomorphism as a continuous linear map. -/
def homCLM {B C : Type u} [CStarAlgebra B] [CStarAlgebra C] (φ : B →⋆ₐ[ℂ] C) : B →L[ℂ] C :=
  LinearMap.mkContinuous { toFun := φ, map_add' := map_add φ, map_smul' := map_smul φ } 1
    fun x => (one_mul ‖x‖).symm ▸ NonUnitalStarAlgHom.norm_apply_le φ x

/-- A slice into `A ⊗ A` of `(id ⊗ φ) u` is `φ` of the slice of `u`. -/
theorem leftSlice_mapRight (hh : IsState h.toLinearMap) (φ : A →⋆ₐ[ℂ] CStarMinTensor A A)
    (y : A) (u : CStarMinTensor A A) :
    leftSlice h (tmul y (1 : CStarMinTensor A A) * mapRight A φ u) =
      φ (leftSlice h (tmul y 1 * u)) := by
  let Φ : A →L[ℂ] CStarMinTensor A A := homCLM φ
  let M : CStarMinTensor A A →L[ℂ] CStarMinTensor A (CStarMinTensor A A) :=
    ⟨{ toFun := mapRight A φ, map_add' := map_add _, map_smul' := map_smul _ },
      continuous_mapRight A φ⟩
  refine DFunLike.congr_fun (clm_ext
    (S := ((leftSlice h).comp
      (ContinuousLinearMap.mul ℂ _ (tmul y (1 : CStarMinTensor A A)))).comp M)
    (T := (Φ.comp (leftSlice h)).comp (ContinuousLinearMap.mul ℂ _ (tmul y (1 : A))))
    fun a b => ?_) u
  change leftSlice h (tmul y (1 : CStarMinTensor A A) * mapRight A φ (tmul a b)) =
    φ (leftSlice h (tmul y 1 * tmul a b))
  rw [mapRight_tmul, tmul_mul_tmul, tmul_mul_tmul, leftSlice_tmul hh, leftSlice_tmul hh, one_mul,
    one_mul, map_smul]

variable (h) in
/-- The map `G ⊗ id` on `A ⊗ A` for `G x = (h ⊗ id) ((y* ⊗ 1) Δ x)`, read through `Γ`. -/
def regTensor (Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A)) (y : A) :
    CStarMinTensor A A →L[ℂ] CStarMinTensor A A :=
  ((leftSlice h).comp (ContinuousLinearMap.mul ℂ _ (tmul (star y) (1 : CStarMinTensor A A)))).comp
    (homCLM Γ)

/-- The value of `regTensor`. -/
theorem regTensor_apply (Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A))
    (y : A) (w : CStarMinTensor A A) :
    regTensor h Γ y w = leftSlice h (tmul (star y) 1 * Γ w) := rfl

section Tensor

variable (hG : IsRegularGNS Δ h Λ)
  {Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A)}
  (hΓ : ∀ a b, Γ (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
include hG hΓ

/-- `G ⊗ id` on an elementary tensor. -/
theorem regTensor_tmul (y z a : A) :
    regTensor h Γ y (tmul z a) = tmul (regCoeff hG (Λ y) (Λ z)) a := by
  rw [regTensor_apply, hΓ, ← mul_assoc, leftSlice_mul_inr hG.isState,
    leftSlice_mapRight hG.isState, regCoeff_apply_apply, inl_apply, tmul_mul_tmul, mul_one,
    one_mul]

/-- `G ⊗ id` is linear over the second leg on the right. -/
theorem regTensor_mul_inr (y a : A) (w : CStarMinTensor A A) :
    regTensor h Γ y (w * tmul 1 a) = regTensor h Γ y w * tmul 1 a := by
  have h1 : Γ (tmul 1 a) = tmul 1 (tmul 1 a) := by
    rw [hΓ, map_one, map_one, one_mul]
  rw [regTensor_apply, regTensor_apply, map_mul Γ, h1, ← mul_assoc, leftSlice_mul_inr hG.isState]

omit hΓ in
/-- `(G ⊗ id) Δ = Δ G`, by coassociativity. -/
theorem regTensor_comul (hco : ∀ a, Γ (Δ a) = mapRight A Δ (Δ a)) (y x : A) :
    regTensor h Γ y (Δ x) = Δ (regCoeff hG (Λ y) (Λ x)) := by
  rw [regTensor_apply, hco, leftSlice_mapRight hG.isState, regCoeff_apply_apply]

/-- `G ⊗ id` is bounded by the slice seminorm, by left invariance. -/
theorem norm_regTensor_le (y : A) (w : CStarMinTensor A A) :
    ‖regTensor h Γ y w‖ ≤ ‖Λ y‖ * sliceNorm h w := by
  have hslice : ∀ u, leftSlice h (Γ u) = inr A A (leftSlice h u) := by
    intro u
    let I : A →L[ℂ] CStarMinTensor A A := homCLM (inr A A)
    let G : CStarMinTensor A A →L[ℂ] CStarMinTensor A (CStarMinTensor A A) := homCLM Γ
    refine DFunLike.congr_fun (clm_ext (S := (leftSlice h).comp G)
      (T := I.comp (leftSlice h)) fun a b => ?_) u
    change leftSlice h (Γ (tmul a b)) = inr A A (leftSlice h (tmul a b))
    have h1 := leftSlice_mapRight hG.isState (inl A A) 1 (Δ a)
    rw [tmul_one_one, tmul_one_one, one_mul, one_mul] at h1
    rw [hΓ, leftSlice_mul_inr hG.isState, h1,
      show leftSlice h (Δ a) = h a • (1 : A) from hG.left_inv a, leftSlice_tmul hG.isState,
      map_smul, map_smul, map_one, smul_mul_assoc, one_mul, inr_apply]
  have hs : sliceNorm h (Γ w) ≤ sliceNorm h w := by
    refine Real.sqrt_le_sqrt ?_
    rw [← StarHomClass.map_star Γ, ← map_mul, hslice]
    exact NonUnitalStarAlgHom.norm_apply_le _ _
  have hy : √‖leftSlice h (star (tmul y (1 : CStarMinTensor A A)) * tmul y 1)‖ ≤ ‖Λ y‖ := by
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [star_tmul, tmul_mul_tmul, star_one, one_mul, leftSlice_tmul hG.isState,
      hG.apply_star_mul_self, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _)]
    refine mul_le_of_le_one_right (sq_nonneg _) ?_
    rcases subsingleton_or_nontrivial (CStarMinTensor A A) with h0 | h0
    · rw [Subsingleton.elim (1 : CStarMinTensor A A) 0, norm_zero]
      exact zero_le_one
    · exact norm_one.le
  rw [regTensor_apply, show tmul (star y) (1 : CStarMinTensor A A) = star (tmul y 1) by
    rw [star_tmul, star_one]]
  exact (norm_leftSlice_star_mul_le hG.isState _ _).trans
    (mul_le_mul hy hs (Real.sqrt_nonneg _) (norm_nonneg _))

end Tensor

variable [CompleteSpace H] (hG : IsRegularGNS Δ h Λ)

/-- The operator `q ↦ Λ (c η q)`. -/
def regOp (η : H) : H →L[ℂ] H := Λ.comp (regCoeff hG η)

omit [CompleteSpace H] in
/-- The value of the operator. -/
theorem regOp_apply (η q : H) : regOp hG η q = Λ (regCoeff hG η q) := rfl

omit [CompleteSpace H] in
/-- The operator depends continuously on the vector. -/
theorem continuous_regOp : Continuous (regOp hG) := by
  unfold regOp
  fun_prop

include hG

omit [CompleteSpace H] in
/-- A vector that every operator kills is zero. -/
theorem eq_zero_of_forall_regOp_apply {ξ : H} (hξ : ∀ η, regOp hG η ξ = 0) : ξ = 0 := by
  have h1 : h.comp (colPairing Δ h Λ ξ) = 0 := clm_ext fun y a => by
    rw [ContinuousLinearMap.comp_apply, colPairing_tmul hG, zero_apply, ← hG.inner_apply,
      show Λ (regCoeff hG (Λ y) ξ) = 0 from hξ (Λ y), inner_zero_left]
  refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
  refine hG.denseRange.induction_on (p := fun q => ⟪ξ, q⟫_ℂ = 0) ξ
    (isClosed_eq (by fun_prop) continuous_const) fun z => ?_
  have h2 := DFunLike.congr_fun h1 (Δ z)
  rwa [ContinuousLinearMap.comp_apply, colPairing_comul hG, map_smul, hG.isState.map_one,
    smul_eq_mul, mul_one, zero_apply] at h2

omit [CompleteSpace H] in
/-- A vector whose operator is zero is zero, by cancellation. -/
theorem eq_zero_of_regOp_eq_zero
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    {η : H} (hη : ∀ q, regOp hG η q = 0) : η = 0 := by
  have hleft : ∀ (a : A) (w : CStarMinTensor A A),
      rowPairing h Λ η (tmul 1 a * w) = a * rowPairing h Λ η w := by
    intro a w
    refine hG.denseRange.induction_on η (isClosed_eq (by fun_prop) (by fun_prop)) fun y => ?_
    rw [rowPairing_apply hG, rowPairing_apply hG, ← mul_assoc, tmul_mul_tmul, mul_one, one_mul,
      ← leftSlice_inr_mul hG.isState, ← mul_assoc, tmul_mul_tmul, mul_one, one_mul]
  have h1 : h.comp (rowPairing h Λ η) = 0 := ContinuousLinearMap.ext_on hR (by
    rintro _ ⟨⟨a, x⟩, rfl⟩
    change h.comp (rowPairing h Λ η) (inr A A a * Δ x) = 0
    rw [ContinuousLinearMap.comp_apply, inr_apply, hleft, ← regCoeff_apply hG,
      ← star_star a, ← hG.inner_apply,
      show Λ (regCoeff hG η (Λ x)) = 0 from hη (Λ x), inner_zero_right])
  refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
  refine hG.denseRange.induction_on (p := fun q => ⟪η, q⟫_ℂ = 0) η
    (isClosed_eq (by fun_prop) continuous_const) fun z => ?_
  have h2 := DFunLike.congr_fun h1 (tmul z 1)
  rwa [ContinuousLinearMap.comp_apply, rowPairing_tmul hG, map_smul, hG.isState.map_one,
    smul_eq_mul, mul_one, zero_apply] at h2

omit [CompleteSpace H] in
/-- The coefficient at a fixed first vector is a compact map into the algebra, by cancellation. -/
theorem isCompactOperator_regCoeff
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inr A A p.2) :
      Set (CStarMinTensor A A)))
    (η : H) : IsCompactOperator (regCoeff hG η) := by
  refine hG.denseRange.induction_on (p := fun η => IsCompactOperator (regCoeff hG η)) η
    (isClosed_setOfPred_isCompactOperator.preimage (regCoeff hG).continuous) fun y => ?_
  let Φ : CStarMinTensor A A → H →L[ℂ] A := fun w =>
    (starL ℂ : A ≃L⋆[ℂ] A).toContinuousLinearMap.comp ((colPairing Δ h Λ).flip w)
  have hΦ : ∀ w q, Φ w q = star (colPairing Δ h Λ q w) := fun _ _ => rfl
  have hΦc : Continuous Φ := by
    have : Continuous fun w => (colPairing Δ h Λ).flip w := (colPairing Δ h Λ).flip.continuous
    exact ((ContinuousLinearMap.compSL H A A (starRingEnd ℂ) (starRingEnd ℂ))
      ((starL ℂ : A ≃L⋆[ℂ] A).toContinuousLinearMap)).continuous.comp this
  have hall : ∀ w, IsCompactOperator (Φ w) := by
    intro w
    refine hR.induction (P := fun w => IsCompactOperator (Φ w)) (fun w hw => ?_)
      (isClosed_setOfPred_isCompactOperator.preimage hΦc) w
    refine Submodule.span_induction (p := fun w _ => IsCompactOperator (Φ w)) ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨⟨a, b⟩, rfl⟩
      have hrank : Φ (Δ a * inr A A b) =
          (ContinuousLinearMap.toSpanSingleton ℂ (star b)).comp (innerSL ℂ (Λ a)) := by
        ext q
        rw [hΦ, inr_apply, colPairing_mul_inr hG, colPairing_comul hG, smul_one_mul, star_smul,
          Complex.star_def, inner_conj_symm]
        rfl
      rw [hrank]
      exact IsCompactOperator.clm_comp
        (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ (Λ a)))
        (ContinuousLinearMap.toSpanSingleton ℂ (star b))
    · have h0 : Φ 0 = 0 := by ext q; simp [hΦ]
      rw [h0]
      exact isCompactOperator_zero
    · intro u v _ _ hu hv
      have h0 : Φ (u + v) = Φ u + Φ v := by ext q; simp [hΦ]
      rw [h0]
      exact hu.add hv
    · intro r u _ hu
      have h0 : Φ (r • u) = star r • Φ u := by ext q; simp [hΦ]
      rw [h0]
      exact hu.smul (star r)
  have hy : regCoeff hG (Λ y) = Φ (tmul y 1) := by
    ext q
    rw [hΦ, colPairing_tmul hG, mul_one, star_star]
  rw [hy]
  exact hall _

omit [CompleteSpace H] in
/-- The operators are compact. -/
theorem isCompactOperator_regOp
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inr A A p.2) :
      Set (CStarMinTensor A A)))
    (η : H) : IsCompactOperator (regOp hG η) :=
  (isCompactOperator_regCoeff hG hR η).clm_comp Λ

section Intertwining

variable {Γ : CStarMinTensor A A →⋆ₐ[ℂ] CStarMinTensor A (CStarMinTensor A A)}
  (hΓ : ∀ a b, Γ (tmul a b) = mapRight A (inl A A) (Δ a) * tmul 1 (tmul 1 b))
  (hco : ∀ a, Γ (Δ a) = mapRight A Δ (Δ a))
include hΓ

/-- The row pairing after `G ⊗ id` is the row pairing at the adjoint. -/
theorem rowPairing_regTensor (y : A) (p : H) (w : CStarMinTensor A A) :
    rowPairing h Λ p (regTensor h Γ y w) =
      rowPairing h Λ (ContinuousLinearMap.adjoint (regOp hG (Λ y)) p) w := by
  refine DFunLike.congr_fun (clm_ext (S := (rowPairing h Λ p).comp (regTensor h Γ y))
    (T := rowPairing h Λ (ContinuousLinearMap.adjoint (regOp hG (Λ y)) p)) fun z a => ?_) w
  rw [ContinuousLinearMap.comp_apply, regTensor_tmul hG hΓ, rowPairing_tmul hG,
    rowPairing_tmul hG, ContinuousLinearMap.adjoint_inner_left, regOp_apply]

include hco

/-- The operators intertwine the coefficient map with itself. -/
theorem intertwines_regOp (η : H) : Intertwines (regCoeff hG) (regOp hG η) := by
  intro p q
  refine hG.denseRange.induction_on (p := fun η => regCoeff hG p (regOp hG η q) =
    regCoeff hG (ContinuousLinearMap.adjoint (regOp hG η) p) q) η ?_ fun y => ?_
  · have hc := continuous_regOp hG
    have ha : Continuous fun η => ContinuousLinearMap.adjoint (regOp hG η) :=
      ContinuousLinearMap.adjoint.continuous.comp hc
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine hG.denseRange.induction_on q (isClosed_eq (by fun_prop) (by fun_prop)) fun x => ?_
  rw [regOp_apply, regCoeff_apply hG p, ← regTensor_comul hG hco, rowPairing_regTensor hG hΓ,
    regCoeff_apply hG]

/-- The adjoints of the operators intertwine the coefficient map with itself, by cancellation. -/
theorem intertwines_adjoint_regOp
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => Δ p.1 * inr A A p.2) :
      Set (CStarMinTensor A A)))
    (η : H) : Intertwines (regCoeff hG) (ContinuousLinearMap.adjoint (regOp hG η)) := by
  intro p r
  rw [ContinuousLinearMap.adjoint_adjoint]
  refine hG.denseRange.induction_on (p := fun η =>
    regCoeff hG p (ContinuousLinearMap.adjoint (regOp hG η) r) =
      regCoeff hG (regOp hG η p) r) η ?_ fun y => ?_
  · have hc := continuous_regOp hG
    have ha : Continuous fun η => ContinuousLinearMap.adjoint (regOp hG η) :=
      ContinuousLinearMap.adjoint.continuous.comp hc
    exact isClosed_eq (by fun_prop) (by fun_prop)
  refine hG.denseRange.induction_on p (isClosed_eq (by fun_prop) (by fun_prop)) fun z => ?_
  have hkey : colPairing Δ h Λ (ContinuousLinearMap.adjoint (regOp hG (Λ y)) r) =
      (colPairing Δ h Λ r).comp (regTensor h Γ y) := ContinuousLinearMap.ext_on hR (by
    rintro _ ⟨⟨x, a⟩, rfl⟩
    simp only [inr_apply]
    rw [ContinuousLinearMap.comp_apply, colPairing_mul_inr hG, colPairing_comul hG,
      regTensor_mul_inr hG hΓ, regTensor_comul hG hco, colPairing_mul_inr hG, colPairing_comul hG,
      ContinuousLinearMap.adjoint_inner_left, regOp_apply])
  have h1 := DFunLike.congr_fun hkey (tmul z 1)
  rw [ContinuousLinearMap.comp_apply, regTensor_tmul hG hΓ, colPairing_tmul hG,
    colPairing_tmul hG, mul_one, mul_one, star_inj] at h1
  rw [h1, regOp_apply]

end Intertwining

end StandardForms.CompactQuantumGroup

end

import Canon.Lemmas.QuantumGroup.Corep.Coefficient
import Canon.Lemmas.QuantumGroup.Haar.Convolution
import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Averaging rank-one operators with an invariant state

For a unitary corepresentation `v` and a left invariant state `h`, the slice by `h` of
`v* (|η⟩⟨η| ⊗ 1) v` is a compact self-adjoint operator intertwining `v` with itself, and every
nonzero vector is moved by one of them.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup QuantumHaar
open scoped InnerProductSpace

universe u

namespace QuantumCorep

variable {A B H : Type u} [CStarAlgebra A] [CStarAlgebra B] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The restriction of `id ⊗ φ` to `K(H) ⊗ A` as a continuous linear map. -/
def mapCompactCLM (φ : A →⋆ₐ[ℂ] B) : compactTensor H A →L[ℂ] compactTensor H B where
  toFun := mapCompact φ
  map_add' _ _ := Subtype.ext (map_add (mapRight (H →L[ℂ] H) φ) _ _)
  map_smul' c _ := Subtype.ext (map_smul (mapRight (H →L[ℂ] H) φ) c _)
  cont := ((continuous_mapRight _ φ).comp continuous_subtype_val).subtype_mk _

/-- `id ⊗ φ` on a rank-one tensor. -/
theorem mapCompact_rankOneTmul (φ : A →⋆ₐ[ℂ] B) (x y : H) (a : A) :
    mapCompact φ (rankOneTmul x y a) = rankOneTmul x y (φ a) :=
  Subtype.ext (mapRight_tmul _ φ _ a)

/-- Multiplication of elements of `K(H) ⊗ A` on the left, into `B(H) ⊗ A`. -/
def mulInto (W : CStarMinTensor (H →L[ℂ] H) A) :
    compactTensor H A →L[ℂ] CStarMinTensor (H →L[ℂ] H) A :=
  (ContinuousLinearMap.mul ℂ _ W).comp (compactSubmodule H A).subtypeL

/-- The value of `mulInto`. -/
theorem mulInto_apply (W : CStarMinTensor (H →L[ℂ] H) A) (z : compactTensor H A) :
    mulInto W z = W * (z : CStarMinTensor (H →L[ℂ] H) A) := rfl

omit [CompleteSpace H] in
/-- Rank-one operators are compact. -/
theorem isCompactOperator_rankOne (x y : H) : IsCompactOperator (rankOne ℂ x y : H →L[ℂ] H) := by
  have h := (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    (ContinuousLinearMap.toSpanSingleton ℂ x)
  exact h

variable {e : H} (he : ‖e‖ = 1) {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  {v : 𝓜(ℂ, compactTensor H A)} {h : StrongDual ℂ A}
include he

/-- A column of `v` sandwiched with an adjoint column is carried by `|e⟩⟨e|`. -/
theorem star_col_mul_col (p q : H) (Z : CStarMinTensor (H →L[ℂ] H) A) :
    star (v.fst (rankOneTmul p e 1) : CStarMinTensor (H →L[ℂ] H) A) *
      (Z * (v.fst (rankOneTmul q e 1) : CStarMinTensor (H →L[ℂ] H) A)) =
    tmul (rankOne ℂ e e) (entry e e e
      (star (v.fst (rankOneTmul p e 1) : CStarMinTensor (H →L[ℂ] H) A) *
        (Z * (v.fst (rankOneTmul q e 1) : CStarMinTensor (H →L[ℂ] H) A)))) := by
  have hk : ∀ r : H, (v.fst (rankOneTmul r e 1) : CStarMinTensor (H →L[ℂ] H) A) *
      tmul (rankOne ℂ e e) 1 = (v.fst (rankOneTmul r e 1) : CStarMinTensor (H →L[ℂ] H) A) := by
    intro r
    conv_rhs => rw [← rankOneTmul_mul_e he r (1 : A), v.fst_mul_right]
    rfl
  have hk' : tmul (rankOne ℂ e e) (1 : A) *
      star (v.fst (rankOneTmul p e 1) : CStarMinTensor (H →L[ℂ] H) A) =
        star (v.fst (rankOneTmul p e 1) : CStarMinTensor (H →L[ℂ] H) A) := by
    conv_rhs => rw [← hk p, star_mul, star_tmul, star_rankOne, star_one]
  conv_lhs => rw [← hk q, ← hk', ← mul_assoc Z, mul_assoc (tmul (rankOne ℂ e e) (1 : A)),
    ← mul_assoc (star _)]
  rw [← mul_assoc, rankOne_mul_mul_rankOne he]

variable (e v) in
omit he in
/-- The average `(id ⊗ h) (v* (|η⟩⟨η| ⊗ 1) v)`. -/
def avgOp (h : StrongDual ℂ A) (η : H) : H →L[ℂ] H :=
  rightSlice h (star (v.snd (rankOneTmul e η 1) : CStarMinTensor (H →L[ℂ] H) A) *
    (v.snd (rankOneTmul e η 1) : CStarMinTensor (H →L[ℂ] H) A))

variable (e) in
omit he in
/-- Cutting by `|e⟩⟨e| ⊗ 1` on the left. -/
def rowCut : compactTensor H A →L[ℂ] compactTensor H A :=
  (DoubleCentralizer.coe ℂ (rankOneTmul e e (1 : A)) : 𝓜(ℂ, compactTensor H A)).fst

variable (e) in
omit he in
/-- A row, placed in the first of two legs and then moved by a multiplier of the second leg. -/
def legRow (v' : 𝓜(ℂ, compactTensor H (CStarMinTensor A A))) :
    compactTensor H A →L[ℂ] CStarMinTensor (H →L[ℂ] H) (CStarMinTensor A A) :=
  (compactSubmodule H (CStarMinTensor A A)).subtypeL.comp
    (v'.snd.comp ((mapCompactCLM (CStarMinTensor.inl A A)).comp (rowCut e)))

variable (e) in
omit he in
/-- The sliced entry of two moved rows. -/
def legSlice (h : StrongDual ℂ A) (v' : 𝓜(ℂ, compactTensor H (CStarMinTensor A A))) (p q : H)
    (z : compactTensor H A) : compactTensor H A →L[ℂ] A :=
  (leftSlice h).comp ((entry e p q).comp
    ((ContinuousLinearMap.mul ℂ _ (star (legRow e v' z))).comp (legRow e v')))

variable (e v) in
omit he in
/-- The entry of the slice of two rows sandwiched between two columns of `v`. -/
def sandwich (h : StrongDual ℂ A) (p q : H) (z : compactTensor H A) :
    compactTensor H A →L[ℂ] A :=
  (entry e e e).comp ((ContinuousLinearMap.mul ℂ _
    (star (v.fst (rankOneTmul p e 1) : CStarMinTensor (H →L[ℂ] H) A))).comp
    (((ContinuousLinearMap.mul ℂ _).flip
      (v.fst (rankOneTmul q e 1) : CStarMinTensor (H →L[ℂ] H) A)).comp
    ((tmulLeftCLM A (1 : A)).comp ((rightSlice h).comp ((mulInto
      (star (rowCut e z : CStarMinTensor (H →L[ℂ] H) A))).comp (rowCut e))))))

omit he in
/-- The sliced entry, spelt out. -/
theorem legSlice_apply (v' : 𝓜(ℂ, compactTensor H (CStarMinTensor A A))) (p q : H)
    (z w : compactTensor H A) :
    legSlice e h v' p q z w =
      leftSlice h (entry e p q (star (legRow e v' z) * legRow e v' w)) := rfl

omit he in
/-- The sandwiched slice, spelt out. -/
theorem sandwich_apply (p q : H) (z w : compactTensor H A) :
    sandwich e v h p q z w = entry e e e
      (star (v.fst (rankOneTmul p e 1) : CStarMinTensor (H →L[ℂ] H) A) *
        (tmul (rightSlice h (star (rowCut e z : CStarMinTensor (H →L[ℂ] H) A) *
          (rowCut e w : CStarMinTensor (H →L[ℂ] H) A))) 1 *
            (v.fst (rankOneTmul q e 1) : CStarMinTensor (H →L[ℂ] H) A))) := rfl

omit he in
/-- A rank-one tensor cut on the left. -/
theorem rowCut_rankOneTmul (p q : H) (a : A) :
    rowCut e (rankOneTmul p q a) = rankOneTmul e q (⟪e, p⟫_ℂ • a) := by
  refine Subtype.ext ?_
  change tmul (rankOne ℂ e e) (1 : A) * tmul (rankOne ℂ p q) a = _
  rw [tmul_mul_rankOne, one_mul, coe_rankOneTmul, tmul_smul, ← smul_tmul]
  simp

/-- A moved rank-one row. -/
theorem legRow_rankOneTmul {v₁₃ : 𝓜(ℂ, compactTensor H (CStarMinTensor A A))}
    (h₁₃ : IsMultiplierExtension (CStarMinTensor.inr A A) v v₁₃) (p q : H) (a : A) :
    legRow e v₁₃ (rankOneTmul p q a) =
      tmul (rankOne ℂ e e) (CStarMinTensor.inl A A (⟪e, p⟫_ℂ • a)) *
        mapRight (H →L[ℂ] H) (CStarMinTensor.inr A A)
          (v.snd (rankOneTmul e q 1) : CStarMinTensor (H →L[ℂ] H) A) := by
  change ((v₁₃.snd (mapCompact (CStarMinTensor.inl A A) (rowCut e (rankOneTmul p q a))) :
    compactTensor H (CStarMinTensor A A)) : CStarMinTensor (H →L[ℂ] H) (CStarMinTensor A A)) = _
  have hfac : rankOneTmul e q (CStarMinTensor.inl A A (⟪e, p⟫_ℂ • a)) =
      rankOneTmul e e (CStarMinTensor.inl A A (⟪e, p⟫_ℂ • a)) *
        mapCompact (CStarMinTensor.inr A A) (rankOneTmul e q 1) := by
    apply Subtype.ext
    simp [rankOneTmul, mapCompact, tmul_mul_rankOne, mapRight_tmul, he]
  rw [rowCut_rankOneTmul, mapCompact_rankOneTmul, hfac, v₁₃.snd_mul_left, (h₁₃ _).2]
  rfl

section Haar

variable (hh : CStarAlgebra.IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
  (hv : IsUnitaryCorepresentation Δ v)
include hh

/-- The sliced entry of two moved rows whose first legs are elementary. -/
theorem leftSlice_entry_legs (b₁ b₂ : A) (p q : H) (X Y : CStarMinTensor (H →L[ℂ] H) A) :
    leftSlice h (entry e p q
      (star (tmul (rankOne ℂ e e) (CStarMinTensor.inl A A b₁) *
          mapRight (H →L[ℂ] H) (CStarMinTensor.inr A A) X) *
        (tmul (rankOne ℂ e e) (CStarMinTensor.inl A A b₂) *
          mapRight (H →L[ℂ] H) (CStarMinTensor.inr A A) Y))) =
      h (star b₁ * b₂) • (star (entry e e p X) * entry e e q Y) := by
  rw [star_mul, star_tmul, star_rankOne, mul_assoc, ← mul_assoc (tmul _ _), tmul_mul_rankOne,
    ← map_star, ← map_star, ← map_mul, ← mul_assoc, rankOne_apply, inner_self_eq_norm_sq_to_K, he]
  simp only [RCLike.ofReal_one, one_pow, one_smul]
  rw [entry_mul_rankOne_mul _ _ he, entry_mapRight _ _ he, entry_mapRight _ _ he,
    entry_star _ _ he]
  simp only [CStarMinTensor.inl_apply, CStarMinTensor.inr_apply, tmul_mul_tmul, one_mul, mul_one,
    leftSlice_tmul hh]

/-- The entry of two columns around the slice of two elementary rows. -/
theorem entry_cols_slice (b₁ b₂ : A) (q₁ q₂ : H) (U W : CStarMinTensor (H →L[ℂ] H) A) :
    entry e e e (star U * (tmul (rightSlice h (star (tmul (rankOne ℂ e q₁) b₁) *
        tmul (rankOne ℂ e q₂) b₂)) 1 * W)) =
      h (star b₁ * b₂) • (star (entry e q₁ e U) * entry e q₂ e W) := by
  rw [star_tmul, star_rankOne, tmul_mul_rankOne, rankOne_apply, inner_self_eq_norm_sq_to_K, he]
  simp only [RCLike.ofReal_one, one_pow, one_smul, rightSlice_tmul hh]
  rw [smul_tmul, smul_mul_assoc, mul_smul_comm, map_smul, ← mul_assoc,
    entry_mul_rankOne_mul _ _ he, mul_one, entry_star _ _ he]

set_option maxHeartbeats 1000000 in
/-- The two forms agree on rank-one rows. -/
theorem legSlice_eq_sandwich_rankOneTmul {v₁₃ : 𝓜(ℂ, compactTensor H (CStarMinTensor A A))}
    (h₁₃ : IsMultiplierExtension (CStarMinTensor.inr A A) v v₁₃) (p q p₁ q₁ p₂ q₂ : H)
    (a₁ a₂ : A) :
    legSlice e h v₁₃ p q (rankOneTmul p₁ q₁ a₁) (rankOneTmul p₂ q₂ a₂) =
      sandwich e v h p q (rankOneTmul p₁ q₁ a₁) (rankOneTmul p₂ q₂ a₂) := by
  rw [legSlice_apply, sandwich_apply, legRow_rankOneTmul he h₁₃, legRow_rankOneTmul he h₁₃,
    rowCut_rankOneTmul, rowCut_rankOneTmul, coe_rankOneTmul, coe_rankOneTmul,
    leftSlice_entry_legs he hh, entry_cols_slice he hh, entry_snd_row he, entry_snd_row he,
    entry_fst_col he, entry_fst_col he, inner_self_eq_norm_sq_to_K, he]

set_option maxHeartbeats 1000000 in
/-- The two forms agree. -/
theorem legSlice_eq_sandwich {v₁₃ : 𝓜(ℂ, compactTensor H (CStarMinTensor A A))}
    (h₁₃ : IsMultiplierExtension (CStarMinTensor.inr A A) v v₁₃) (p q : H)
    (z w : compactTensor H A) :
    legSlice e h v₁₃ p q z w = sandwich e v h p q z w := by
  have hswap : ∀ p q z w, star (legSlice e h v₁₃ p q z w) = legSlice e h v₁₃ q p w z ∧
      star (sandwich e v h p q z w) = sandwich e v h q p w z := by
    intro p q z w
    simp only [legSlice_apply, sandwich_apply]
    refine ⟨?_, ?_⟩
    · rw [← leftSlice_star hh, ← entry_star _ _ he, star_mul, star_star]
    · rw [← entry_star _ _ he, star_mul, star_mul, star_star, star_tmul, star_one,
        ← rightSlice_star hh, star_mul, star_star, mul_assoc]
  refine DFunLike.congr_fun (compactTensor_clm_ext fun p₂ q₂ a₂ => star_injective ?_) w
  rw [(hswap p q z _).1, (hswap p q z _).2]
  exact DFunLike.congr_fun (compactTensor_clm_ext fun p₁ q₁ a₁ =>
    legSlice_eq_sandwich_rankOneTmul he hh h₁₃ q p p₂ q₂ p₁ q₁ a₂ a₁) z

include hl hv

/-- Left invariance in the form used for averaging: the slices of the entries of
`v* (|η⟩⟨η| ⊗ 1) v` are the entries of `v* (T ⊗ 1) v` for its slice `T`. -/
theorem entry_average (η x y : H) :
    ⟪x, avgOp e v h η y⟫_ℂ • (1 : A) =
      entry e e e (star (v.fst (rankOneTmul x e 1) : CStarMinTensor (H →L[ℂ] H) A) *
        (tmul (avgOp e v h η) 1 *
          (v.fst (rankOneTmul y e 1) : CStarMinTensor (H →L[ℂ] H) A))) := by
  obtain ⟨-, v₁₂, v₁₃, h₁₂, h₁₃, hΔ⟩ := hv
  set z := v.snd (rankOneTmul e η (1 : A)) with hzdef
  have hz : rowCut e z = z := by
    change rankOneTmul e e (1 : A) * v.snd (rankOneTmul e η 1) = _
    rw [← v.snd_mul_left, e_mul_rankOneTmul he]
  have hzR : legRow e v₁₃ z =
      mapRight (H →L[ℂ] H) Δ (z : CStarMinTensor (H →L[ℂ] H) A) := by
    change ((v₁₃.snd (mapCompact (CStarMinTensor.inl A A) (rowCut e z)) :
      compactTensor H (CStarMinTensor A A)) : CStarMinTensor (H →L[ℂ] H) (CStarMinTensor A A)) = _
    rw [hz]
    have h3 := (hΔ (rankOneTmul e η 1)).2
    rw [mapCompact_rankOneTmul, map_one, DoubleCentralizer.mul_snd] at h3
    change v₁₃.snd (v₁₂.snd (rankOneTmul e η 1)) = _ at h3
    have h4 := (h₁₂ (rankOneTmul e η 1)).2
    rw [mapCompact_rankOneTmul, map_one] at h4
    rw [← h4, h3]
    rfl
  have key := legSlice_eq_sandwich he hh h₁₃ x y z z
  rw [legSlice_apply, sandwich_apply, hz, hzR] at key
  rw [avgOp, ← hzdef, ← key, ← StarHomClass.map_star, ← map_mul, entry_mapRight _ _ he,
    ← apply_entry _ _ he hh]
  exact (hl _).symm

/-- The average of a rank-one projection intertwines `v` with itself. -/
theorem coeff_average (η p q : H) :
    coeff e v p (avgOp e v h η q) =
      coeff e v (ContinuousLinearMap.adjoint (avgOp e v h η) p) q := by
  set T := avgOp e v h η with hT
  let D : compactTensor H A :=
    ⟨tmul T 1 * (v.fst (rankOneTmul q e 1) : CStarMinTensor (H →L[ℂ] H) A),
      tmul_mul_mem H A T 1 (v.fst (rankOneTmul q e 1)).2⟩ - v.fst (rankOneTmul (T q) e 1)
  have hs : ∀ r : H, star (v.fst (rankOneTmul r e 1)) * D = 0 := by
    intro r
    apply Subtype.ext
    simp only [D, NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, AddSubgroupClass.coe_sub,
      mul_sub, ZeroMemClass.coe_zero]
    rw [star_col_mul_col he, hT, ← entry_average he hh hl hv η r q]
    have h5 := congrArg Subtype.val (star_fst_col_mul (e := e) hv.1 r (T q))
    simp only [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, coe_rankOneTmul] at h5
    rw [h5, sub_self]
  have hD : D = 0 := by
    refine DoubleCentralizer.eq_zero_of_star_fst_mul hv.1 fun w => ?_
    have h6 : mulInto (star (D : CStarMinTensor (H →L[ℂ] H) A)) ∘SL v.fst = 0 := by
      refine compactTensor_clm_ext fun r s a => ?_
      rw [ContinuousLinearMap.comp_apply, mulInto_apply, rankOneTmul_eq_mul he, v.fst_mul_right,
        NonUnitalStarSubalgebra.coe_mul, ← mul_assoc]
      have := congrArg (fun Z => (star Z : compactTensor H A).1) (hs r)
      simp only [star_mul, star_star, star_zero, NonUnitalStarSubalgebra.coe_mul,
        StarMemClass.coe_star, ZeroMemClass.coe_zero] at this
      simp [this]
    have := DFunLike.congr_fun h6 w
    refine star_injective (Subtype.ext ?_)
    simpa [mulInto_apply] using this
  have := congrArg (fun Z : compactTensor H A => entry e p e (Z : CStarMinTensor (H →L[ℂ] H) A)) hD
  simp only [D, AddSubgroupClass.coe_sub, map_sub, entry_op_mul _ _ he, entry_fst_col he,
    ZeroMemClass.coe_zero, map_zero, inner_self_eq_norm_sq_to_K, he] at this
  exact (sub_eq_zero.1 (by simpa using this)).symm

/-- Some averaged rank-one projection moves a given nonzero vector. -/
theorem exists_compact_intertwiner {ξ : H} (hξ : ξ ≠ 0) :
    ∃ T : H →L[ℂ] H, IsSelfAdjoint T ∧ IsCompactOperator T ∧
      (∀ p q, coeff e v p (T q) = coeff e v (T p) q) ∧ ⟪ξ, T ξ⟫_ℂ ≠ 0 := by
  have hsa : ∀ η, star (avgOp e v h η) = avgOp e v h η := fun η => by
    rw [avgOp, ← rightSlice_star hh, star_mul, star_star]
  suffices ∃ η, ⟪ξ, avgOp e v h η ξ⟫_ℂ ≠ 0 by
    obtain ⟨η, hη⟩ := this
    refine ⟨_, hsa η, ?_, fun p q => ?_, hη⟩
    · exact mapsTo_compactSubmodule H A (rightSlice h)
        (compactOperator (RingHom.id ℂ) H H) isClosed_setOfPred_isCompactOperator
        (fun x y a => by
          rw [rightSlice_tmul hh]
          exact Submodule.smul_mem _ (h a) (isCompactOperator_rankOne x y))
        (star (v.snd (rankOneTmul e η 1)) * v.snd (rankOneTmul e η 1)).2
    · rw [coeff_average he hh hl hv, ← ContinuousLinearMap.star_eq_adjoint, hsa]
  by_contra hne
  push Not at hne
  have hz : ∀ η, h (star (coeff e v η ξ) * coeff e v η ξ) = 0 := by
    intro η
    have := hne η
    rw [avgOp, ← apply_entry _ _ he hh] at this
    have e1 : (v.snd (rankOneTmul e η 1) : CStarMinTensor (H →L[ℂ] H) A) =
        tmul (rankOne ℂ e e) 1 * (v.snd (rankOneTmul e η 1) : CStarMinTensor (H →L[ℂ] H) A) := by
      conv_lhs => rw [← e_mul_rankOneTmul he η (1 : A), v.snd_mul_left]
      rfl
    conv at this => lhs; arg 2; arg 2; arg 2; rw [e1]
    rw [← mul_assoc, entry_mul_rankOne_mul _ _ he, entry_star _ _ he, entry_snd_row he, mul_one]
      at this
    simpa [he] using this
  have hq : (h.comp (entry e e e)).comp
      (mulInto (star (v.fst (rankOneTmul ξ e 1) : CStarMinTensor (H →L[ℂ] H) A))) = 0 := by
    refine compactTensor_clm_ext fun x y a => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, mulInto_apply,
      coe_rankOneTmul, entry_mul_rankOne _ _ he, entry_star _ _ he, entry_fst_col he]
    have h0 : h (star (coeff e v x ξ) * a) = 0 := by
      have := hh.star_mul_eq_zero (hz x) a
      rw [← star_star a, ← star_mul, hh.map_star, this, star_zero]
    simp [he, h0]
  have := DFunLike.congr_fun hq (v.fst (rankOneTmul ξ e 1))
  have h7 := congrArg Subtype.val (star_fst_col_mul (e := e) hv.1 ξ ξ)
  simp only [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, coe_rankOneTmul] at h7
  simp only [ContinuousLinearMap.comp_apply, mulInto_apply, h7, entry_tmul _ _ he] at this
  simp [he, hh.map_one, hξ] at this

end Haar

end QuantumCorep

end

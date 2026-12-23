import Canon.Lemmas.QuantumGroup.Corep.Entry
import Canon.QuantumGroup.Woronowicz
import Canon.QuantumGroup.Woronowicz.Corepresentation

/-!
# Coefficients of a multiplier of `K(H) ⊗ A`

With a unit vector `e`, the coefficient of a multiplier `v` at `ξ`, `η` is read off the column
`v (|η⟩⟨e| ⊗ 1)`; it is also read off the row `(|e⟩⟨ξ| ⊗ 1) v`.  The coefficients decide
which operators intertwine `v` with itself, and on a finite-dimensional subspace whose complement
they do not connect with it they form a unitary corepresentation matrix.
-/

noncomputable section

open InnerProductSpace MultiplierAlgebra CStarMinTensor CompactMatrixQuantumGroup
open scoped InnerProductSpace

universe u

namespace QuantumCorep

variable {A B H : Type u} [CStarAlgebra A] [CStarAlgebra B] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

variable (A) in
/-- The column map `η ↦ |η⟩⟨e| ⊗ 1`. -/
def colCLM (e : H) : H →L[ℂ] compactTensor H A :=
  ((tmulLeftCLM A (1 : A)).comp ((rankOne ℂ (E := H) (F := H)).flip e)).codRestrict
    (compactSubmodule H A) fun η => tmul_rankOne_mem η e 1

/-- The underlying tensor of a column. -/
theorem coe_rankOneTmul (x y : H) (a : A) :
    (rankOneTmul x y a : CStarMinTensor (H →L[ℂ] H) A) = tmul (rankOne ℂ x y) a := rfl

variable (e : H) (v : 𝓜(ℂ, compactTensor H A))

/-- The coefficient `⟪ξ, v η⟫`, antilinear in `ξ` and linear in `η`. -/
def coeff : H →L⋆[ℂ] H →L[ℂ] A :=
  let T := CStarMinTensor (H →L[ℂ] H) A
  let G : H →L[ℂ] T := (compactSubmodule H A).subtypeL.comp (v.fst.comp (colCLM A e))
  let F : T →L[ℂ] H →L[ℂ] A :=
    (ContinuousLinearMap.compL ℂ H T A ((vectorSlice (StarAlgHom.id ℂ (H →L[ℂ] H)) e).comp
      ((ContinuousLinearMap.mul ℂ T).flip (tmul (rankOne ℂ e e) 1)))).comp
      (((ContinuousLinearMap.compL ℂ H T T).flip G).comp (ContinuousLinearMap.mul ℂ T))
  F.comp ((tmulLeftCLM A (1 : A)).comp (rankOne ℂ e))

/-- The coefficient is an entry of a column of `v`. -/
theorem coeff_apply (ξ η : H) :
    coeff e v ξ η = entry e ξ e (v.fst (rankOneTmul η e 1) : CStarMinTensor (H →L[ℂ] H) A) := rfl

variable {e} (he : ‖e‖ = 1) {v}
include he

/-- A column carries `|e⟩⟨e| ⊗ 1` on the right. -/
theorem rankOneTmul_mul_e (η : H) (a : A) :
    rankOneTmul η e a * rankOneTmul e e 1 = rankOneTmul η e a := by
  apply Subtype.ext
  simp [rankOneTmul, tmul_mul_rankOne, he]

/-- A row carries `|e⟩⟨e| ⊗ 1` on the left. -/
theorem e_mul_rankOneTmul (η : H) (a : A) :
    rankOneTmul e e 1 * rankOneTmul e η a = rankOneTmul e η a := by
  apply Subtype.ext
  simp [rankOneTmul, tmul_mul_rankOne, he]

/-- All entries of a column of `v`. -/
theorem entry_fst_col (x y η : H) :
    entry e x y (v.fst (rankOneTmul η e 1) : CStarMinTensor (H →L[ℂ] H) A) =
      ⟪e, y⟫_ℂ • coeff e v x η := by
  conv_lhs => rw [← rankOneTmul_mul_e he η (1 : A), v.fst_mul_right]
  rw [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, entry_mul_rankOne _ _ he, coeff_apply,
    mul_one]

/-- The coefficient is an entry of a row of `v`. -/
theorem coeff_eq_entry_snd (ξ η : H) :
    coeff e v ξ η = entry e e η (v.snd (rankOneTmul e ξ 1) : CStarMinTensor (H →L[ℂ] H) A) := by
  have h := congrArg (fun Z : compactTensor H A => entry e e e (Z : CStarMinTensor (H →L[ℂ] H) A))
    (v.central (rankOneTmul e ξ 1) (rankOneTmul η e 1))
  simp only [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, entry_rankOne_mul _ _ he,
    entry_mul_rankOne _ _ he] at h
  simpa [coeff_apply, he] using h.symm

/-- All entries of a row of `v`. -/
theorem entry_snd_row (x y ξ : H) :
    entry e x y (v.snd (rankOneTmul e ξ 1) : CStarMinTensor (H →L[ℂ] H) A) =
      ⟪x, e⟫_ℂ • coeff e v ξ y := by
  conv_lhs => rw [← e_mul_rankOneTmul he ξ (1 : A), v.snd_mul_left]
  rw [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, entry_rankOne_mul _ _ he,
    coeff_eq_entry_snd he, one_mul]

/-- A multiplier coefficient in the sense of the corepresentation notion. -/
theorem isMatrixCoefficient_coeff (ξ η : H) : IsMatrixCoefficient v ξ η (coeff e v ξ η) := by
  refine ⟨fun x => ?_, fun hξ => by simp [hξ]⟩
  have hx : rankOneTmul η x (1 : A) = rankOneTmul η e 1 * rankOneTmul e x 1 := by
    apply Subtype.ext
    simp [rankOneTmul, tmul_mul_rankOne, he]
  rw [hx, v.fst_mul_right]
  apply Subtype.ext
  simp only [NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, ← mul_assoc]
  rw [rankOne_mul_mul_rankOne he, entry_fst_col he]
  simp [he]

/-- Two elements of `K(H) ⊗ A` with equal entries are equal. -/
theorem eq_of_entry {Z W : compactTensor H A} (h : ∀ x y,
    entry e x y (Z : CStarMinTensor (H →L[ℂ] H) A) =
      entry e x y (W : CStarMinTensor (H →L[ℂ] H) A)) :
    Z = W :=
  Subtype.ext <| sub_eq_zero.1 <| eq_zero_of_forall_entry he (sub_mem Z.2 W.2) fun x y => by
    rw [map_sub, h, sub_self]

/-- Rank-one tensors factor through a column. -/
theorem rankOneTmul_eq_mul (x y : H) (a : A) :
    rankOneTmul x y a = rankOneTmul x e 1 * rankOneTmul e y a := by
  apply Subtype.ext
  simp [rankOneTmul, tmul_mul_rankOne, he]

/-- A matrix coefficient is the coefficient read with the unit vector `e`. -/
theorem eq_coeff_of_isMatrixCoefficient {ξ η : H} {c : A} (h : IsMatrixCoefficient v ξ η c) :
    c = coeff e v ξ η := by
  have h1 := congrArg (fun Z : compactTensor H A => entry e e e (Z : CStarMinTensor (H →L[ℂ] H) A))
    ((h.1 e).symm.trans ((isMatrixCoefficient_coeff he ξ η).1 e))
  simpa [coe_rankOneTmul, entry_tmul _ _ he, he] using h1

omit e v he in
/-- Two vectors have exactly one matrix coefficient. -/
theorem existsUnique_isMatrixCoefficient (v : 𝓜(ℂ, compactTensor H A)) (ξ η : H) :
    ∃! c, IsMatrixCoefficient v ξ η c := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨0, ⟨fun x => ?_, fun _ => rfl⟩, fun c hc => hc.2 (Subsingleton.elim _ _)⟩
    rw [Subsingleton.elim x 0]
    apply Subtype.ext
    simp [rankOneTmul, CStarMinTensor.tmul]
  · obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
    exact ⟨_, isMatrixCoefficient_coeff he ξ η, fun c hc => eq_coeff_of_isMatrixCoefficient he hc⟩

/-- An operator intertwines `v` with itself when the coefficients let it pass from one vector to the
other as its adjoint. -/
theorem isIntertwiner_self_of_coeff {S : H →L[ℂ] H}
    (h : ∀ ξ η, coeff e v ξ (S η) = coeff e v (ContinuousLinearMap.adjoint S ξ) η) :
    IsIntertwiner v v S := fun ξ η c =>
  ⟨fun hc => by
    rw [eq_coeff_of_isMatrixCoefficient he hc, ← h]
    exact isMatrixCoefficient_coeff he _ _,
  fun hc => by
    rw [eq_coeff_of_isMatrixCoefficient he hc, h]
    exact isMatrixCoefficient_coeff he _ _⟩

/-- An operator tensored with one commutes with `v` when the coefficients let it pass from one
vector to the other as its adjoint. -/
theorem opMultiplier_mul_comm_of_coeff {S : H →L[ℂ] H}
    (h : ∀ ξ η, coeff e v ξ (S η) = coeff e v (ContinuousLinearMap.adjoint S ξ) η) :
    opMultiplier A S * v = v * opMultiplier A S := by
  have hval : ∀ Z : compactTensor H A, ((opMultiplier A S).fst Z : CStarMinTensor (H →L[ℂ] H) A) =
      tmul S (1 : A) * (Z : CStarMinTensor (H →L[ℂ] H) A) := fun Z => rfl
  refine DoubleCentralizer.ext_fst fun x => Subtype.ext ?_
  rw [DoubleCentralizer.mul_fst, DoubleCentralizer.mul_fst]
  change tmul S (1 : A) * (v.fst x : CStarMinTensor (H →L[ℂ] H) A) =
    (v.fst ((opMultiplier A S).fst x) : CStarMinTensor (H →L[ℂ] H) A)
  refine DFunLike.congr_fun (compactTensor_clm_ext
    (S := (ContinuousLinearMap.mul ℂ _ (tmul S (1 : A))).comp
      ((compactSubmodule H A).subtypeL.comp v.fst))
    (T := (compactSubmodule H A).subtypeL.comp (v.fst.comp (opMultiplier A S).fst))
    fun x y a => ?_) x
  change tmul S (1 : A) * (v.fst (rankOneTmul x y a) : CStarMinTensor (H →L[ℂ] H) A) =
    (v.fst ((opMultiplier A S).fst (rankOneTmul x y a)) : CStarMinTensor (H →L[ℂ] H) A)
  have hS : (opMultiplier A S).fst (rankOneTmul x y a) =
      rankOneTmul (S x) e 1 * rankOneTmul e y a := by
    rw [← rankOneTmul_eq_mul he]
    apply Subtype.ext
    rw [hval, coe_rankOneTmul, coe_rankOneTmul, tmul_mul_rankOne, one_mul]
  rw [hS, v.fst_mul_right, rankOneTmul_eq_mul he x y a, v.fst_mul_right]
  simp only [NonUnitalStarSubalgebra.coe_mul, ← mul_assoc]
  congr 1
  refine congrArg Subtype.val (eq_of_entry he
    (Z := ⟨_, tmul_mul_mem H A S 1 (v.fst (rankOneTmul x e 1)).2⟩) fun p q => ?_)
  simp only [entry_op_mul _ _ he, entry_fst_col he, h]


omit he in
/-- The left action of a unitary multiplier preserves the inner products of columns. -/
theorem star_fst_col_mul (hv : v ∈ unitary (𝓜(ℂ, compactTensor H A))) (ξ η : H) :
    star (v.fst (rankOneTmul ξ e 1)) * v.fst (rankOneTmul η e 1) =
      rankOneTmul e e (⟪ξ, η⟫_ℂ • 1) := by
  rw [DoubleCentralizer.star_fst_mul_fst hv]
  apply Subtype.ext
  simp only [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, coe_rankOneTmul,
    star_tmul, star_rankOne, star_one, tmul_mul_rankOne, rankOne_apply, one_mul, tmul_smul]
  rw [← smul_tmul]
  simp

omit he in
/-- The right action of a unitary multiplier preserves the inner products of rows. -/
theorem snd_row_mul_star (hv : v ∈ unitary (𝓜(ℂ, compactTensor H A))) (ξ η : H) :
    v.snd (rankOneTmul e ξ 1) * star (v.snd (rankOneTmul e η 1)) =
      rankOneTmul e e (⟪ξ, η⟫_ℂ • 1) := by
  rw [DoubleCentralizer.snd_mul_star_snd hv]
  apply Subtype.ext
  simp only [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, coe_rankOneTmul,
    star_tmul, star_rankOne, star_one, tmul_mul_rankOne, rankOne_apply, one_mul, tmul_smul]
  rw [← smul_tmul]
  simp

section Matrix

variable {ι : Type*} [Fintype ι] {b : ι → H} (hb : Orthonormal ℂ b)
include hb

omit he [CompleteSpace H] in
/-- A vector less its expansion in an orthonormal family is orthogonal to the family. -/
theorem inner_sub_expansion (p : H) (k : ι) : ⟪b k, p - ∑ l, ⟪b l, p⟫_ℂ • b l⟫_ℂ = 0 := by
  rw [inner_sub_right, hb.inner_right_fintype, sub_self]

/-- A column at a vector of the family is the sum of its coefficients over the family. -/
theorem fst_col_eq_sum {η : H} (h : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → coeff e v x η = 0) :
    v.fst (rankOneTmul η e 1) = ∑ k, rankOneTmul (b k) e (coeff e v (b k) η) := by
  refine eq_of_entry he fun x y => ?_
  have hx := h _ (inner_sub_expansion hb x)
  rw [map_sub, sub_apply, sub_eq_zero, map_sum, sum_apply] at hx
  rw [entry_fst_col he, hx, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_rankOneTmul, entry_tmul _ _ he]
  simp [inner_smul_right, smul_smul]

/-- A row at a vector of the family is the sum of its coefficients over the family. -/
theorem snd_row_eq_sum {ξ : H} (h : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → coeff e v ξ x = 0) :
    v.snd (rankOneTmul e ξ 1) = ∑ k, rankOneTmul e (b k) (coeff e v ξ (b k)) := by
  refine eq_of_entry he fun x y => ?_
  have hy := h _ (inner_sub_expansion hb y)
  rw [map_sub, sub_eq_zero, map_sum] at hy
  rw [entry_snd_row he, hy, AddSubmonoidClass.coe_finsetSum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_rankOneTmul, entry_tmul _ _ he, map_smul]
  simp [inner_smul_right, smul_smul, mul_comm]

variable [DecidableEq ι] (hcol : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → ∀ k, coeff e v x (b k) = 0)
  (hrow : ∀ x, (∀ k, ⟪b k, x⟫_ℂ = 0) → ∀ k, coeff e v (b k) x = 0)
include hcol hrow

/-- The coefficient matrix of a family that `v` does not connect with its complement is unitary. -/
theorem coeffMatrix_mem_unitary (hv : v ∈ unitary (𝓜(ℂ, compactTensor H A))) :
    Matrix.of (fun k l => coeff e v (b k) (b l)) ∈ unitary (Matrix ι ι A) := by
  rw [Unitary.mem_iff]
  constructor <;> ext i j
  · have h := congrArg (fun Z : compactTensor H A => entry e e e (Z : CStarMinTensor (H →L[ℂ] H) A))
      (star_fst_col_mul (e := e) hv (b i) (b j))
    rw [fst_col_eq_sum he hb fun x hx => hcol x hx j] at h
    simp only [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, coe_rankOneTmul,
      AddSubmonoidClass.coe_finsetSum, Finset.mul_sum, map_sum, entry_mul_rankOne _ _ he,
      entry_star _ _ he, entry_fst_col he, entry_tmul _ _ he] at h
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, he, orthonormal_iff_ite.mp hb]
      using h
  · have h := congrArg (fun Z : compactTensor H A => entry e e e (Z : CStarMinTensor (H →L[ℂ] H) A))
      (snd_row_mul_star (e := e) hv (b i) (b j))
    rw [snd_row_eq_sum he hb fun x hx => hrow x hx i] at h
    simp only [NonUnitalStarSubalgebra.coe_mul, StarMemClass.coe_star, coe_rankOneTmul,
      AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, map_sum, entry_rankOne_mul _ _ he,
      entry_star _ _ he, entry_snd_row he, entry_tmul _ _ he] at h
    simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, he, orthonormal_iff_ite.mp hb]
      using h

omit hrow in
/-- The coefficient matrix of such a family is comultiplicative. -/
theorem comul_coeff {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} (hv : IsUnitaryCorepresentation Δ v)
    (i j : ι) :
    Δ (coeff e v (b i) (b j)) =
      ∑ k, CStarMinTensor.tmul (coeff e v (b i) (b k)) (coeff e v (b k) (b j)) := by
  obtain ⟨-, v₁₂, v₁₃, h₁₂, h₁₃, hΔ⟩ := hv
  have hmap : ∀ (φ : A →⋆ₐ[ℂ] CStarMinTensor A A) (x y : H) (a : A),
      mapCompact φ (rankOneTmul x y a) = rankOneTmul x y (φ a) := fun φ x y a =>
    Subtype.ext (mapRight_tmul _ φ _ a)
  have hone : ∀ (φ : A →⋆ₐ[ℂ] CStarMinTensor A A) (η : H),
      mapCompact φ (rankOneTmul η e 1) = rankOneTmul η e 1 := fun φ η => by
    rw [hmap, map_one]
  have h := (hΔ (rankOneTmul (b j) e 1)).1
  rw [hone, DoubleCentralizer.mul_fst, ← hone (CStarMinTensor.inr A A)] at h
  change v₁₂.fst (v₁₃.fst (mapCompact (CStarMinTensor.inr A A) (rankOneTmul (b j) e 1))) = _ at h
  rw [(h₁₃ _).1, fst_col_eq_sum he hb fun x hx => hcol x hx j] at h
  have hsum : mapCompact (CStarMinTensor.inr A A)
      (∑ k, rankOneTmul (b k) e (coeff e v (b k) (b j))) =
        ∑ k, rankOneTmul (b k) e (1 : CStarMinTensor A A) *
          rankOneTmul e e (CStarMinTensor.inr A A (coeff e v (b k) (b j))) := by
    apply Subtype.ext
    simp only [mapCompact, AddSubmonoidClass.coe_finsetSum, map_sum,
      NonUnitalStarSubalgebra.coe_mul, coe_rankOneTmul, mapRight_tmul, tmul_mul_rankOne]
    simp [he]
  rw [hsum, map_sum] at h
  simp only [v₁₂.fst_mul_right, ← hone (CStarMinTensor.inl A A), (h₁₂ _).1] at h
  have h' := congrArg (fun Z : compactTensor H (CStarMinTensor A A) =>
    entry e (b i) e (Z : CStarMinTensor (H →L[ℂ] H) (CStarMinTensor A A))) h
  simp only [mapCompact, AddSubmonoidClass.coe_finsetSum, map_sum, NonUnitalStarSubalgebra.coe_mul,
    coe_rankOneTmul, entry_mul_rankOne _ _ he, entry_mapRight _ _ he] at h'
  simp only [entry_fst_col he, entry_tmul _ _ he] at h'
  simpa [inl_mul_inr, he, orthonormal_iff_ite.mp hb, ← map_sum] using h'.symm

end Matrix

end QuantumCorep

end

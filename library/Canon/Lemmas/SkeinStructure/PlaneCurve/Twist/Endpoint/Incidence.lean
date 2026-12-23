/-
The incidence of the strict flags with the pairs of value one at a given pair.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.CutFlagsCoord
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.PairCoord
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The incidence of the strict flags

The pairs strictly lowering a given flag form a linear space, orthogonal to a pair exactly when
the transpose of its operator keeps the flag and its covector, read as a vector, lies in the
member at the cut.  So the strict flags of the pairs with value one at a given pair count all
flags less those, and the complements for the dot product of the latter are the invariant flags
of the given pair.

## Main definitions

* `SkeinStructure.PlaneCurve.dotComplement`: the complement for the dot product.
* `SkeinStructure.PlaneCurve.reversedFlag`: the flag of the complements.

## Main results

* `SkeinStructure.PlaneCurve.exists_cutFlags_incidence`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι : Type}

/-- Membership of a tuple in the flags with a cut. -/
theorem tupleSubspace_mem_cutFlags {strict : Bool} {m : ℕ} {d : Fin (m + 1) → ℕ} {r : Fin (m + 1)}
    {a : End ℂ (ι → ℂ)} {η : Dual ℂ (ι → ℂ)} {F : Fin (m + 1) → Submodule ℂ (ι → ℂ)} :
    tupleSubspace F ∈ cutFlags strict d r a η ↔ Monotone F ∧ F (Fin.last m) = ⊤ ∧
      (∀ i, finrank ℂ (F i) = d i) ∧ (∀ i, (F i).map a ≤ cutBound strict F i) ∧
      F r ≤ LinearMap.ker η := by
  refine ⟨fun ⟨F', hP, h⟩ => ?_, fun h => ⟨F, rfl, h⟩⟩
  obtain rfl : F = F' := funext fun i => by
    rw [← flagMember_tupleSubspace F i, hP, flagMember_tupleSubspace]
  exact h

variable [Fintype ι] [DecidableEq ι]

/-- The complement of a subspace for the dot product. -/
def dotComplement (W : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) :=
  LinearMap.ker (toMatrix (subspaceCoord W))ᵀ.mulVecLin

/-- The complement is the left kernel of the projector. -/
theorem mem_dotComplement_iff_vecMul {W : Submodule ℂ (ι → ℂ)} {v : ι → ℂ} :
    v ∈ dotComplement W ↔ v ᵥ* toMatrix (subspaceCoord W) = 0 := by
  rw [dotComplement, LinearMap.mem_ker, mulVecLin_apply, mulVec_transpose]

/-- The complement consists of the vectors of zero dot product with the subspace. -/
theorem mem_dotComplement {W : Submodule ℂ (ι → ℂ)} {v : ι → ℂ} :
    v ∈ dotComplement W ↔ ∀ x ∈ W, v ⬝ᵥ x = 0 := by
  rw [mem_dotComplement_iff_vecMul]
  refine ⟨fun h x hx => ?_, fun h => dotProduct_eq_zero _ fun w => ?_⟩
  · rw [← (toMatrix_subspaceCoord_mulVec_eq_self_iff W x).2 hx, dotProduct_mulVec, h,
      zero_dotProduct]
  · rw [← dotProduct_mulVec]
    exact h _ (toMatrix_subspaceCoord_mulVec_mem W w)

/-- The projector of the complement. -/
theorem toMatrix_subspaceCoord_dotComplement (W : Submodule ℂ (ι → ℂ)) :
    toMatrix (subspaceCoord (dotComplement W)) = 1 - (toMatrix (subspaceCoord W))ᵀ := by
  rw [subspaceCoord_eq_matrixCoord (dotComplement W)
    (q := 1 - (toMatrix (subspaceCoord W))ᵀ) ?_ ?_ fun v => ?_, toMatrix_matrixCoord]
  · rw [mul_sub, mul_one, sub_mul, one_mul, ← transpose_mul, toMatrix_subspaceCoord_mul_self,
      sub_self, sub_zero]
  · rw [conjTranspose_sub, conjTranspose_one]
    exact congrArg (1 - ·) (congrArg transpose (conjTranspose_toMatrix_subspaceCoord W))
  · rw [mem_dotComplement_iff_vecMul, sub_mulVec, one_mulVec, sub_eq_self, mulVec_transpose]

/-- The complement is an involution. -/
theorem dotComplement_dotComplement (W : Submodule ℂ (ι → ℂ)) :
    dotComplement (dotComplement W) = W := subspaceCoord_injective <| by
  rw [← matrixCoord_toMatrix (subspaceCoord (dotComplement _)),
    toMatrix_subspaceCoord_dotComplement, toMatrix_subspaceCoord_dotComplement, transpose_sub,
    transpose_one, transpose_transpose, sub_sub_cancel, matrixCoord_toMatrix]

/-- The complement reverses inclusions. -/
theorem dotComplement_antitone {W W' : Submodule ℂ (ι → ℂ)} (h : W ≤ W') :
    dotComplement W' ≤ dotComplement W :=
  fun _ hv => mem_dotComplement.2 fun x hx => mem_dotComplement.1 hv x (h hx)

/-- The dimension of the complement. -/
theorem finrank_dotComplement (W : Submodule ℂ (ι → ℂ)) :
    finrank ℂ (dotComplement W) = Fintype.card ι - finrank ℂ W := by
  have h := trace_toMatrix_subspaceCoord (dotComplement W)
  rw [toMatrix_subspaceCoord_dotComplement, trace_sub, trace_one, trace_transpose,
    trace_toMatrix_subspaceCoord, sub_eq_iff_eq_add] at h
  have h' : Fintype.card ι = finrank ℂ (dotComplement W) + finrank ℂ W := by exact_mod_cast h
  omega

/-- The complement of a subspace kept by the transpose of a matrix is kept by it. -/
theorem map_dotComplement_le {A : Matrix ι ι ℂ} {W : Submodule ℂ (ι → ℂ)}
    (h : W.map Aᵀ.mulVecLin ≤ W) : (dotComplement W).map A.mulVecLin ≤ dotComplement W := by
  rintro _ ⟨y, hy, rfl⟩
  refine mem_dotComplement.2 fun x hx => ?_
  rw [mulVecLin_apply, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  exact mem_dotComplement.1 hy _ (h ⟨x, hx, rfl⟩)

omit [DecidableEq ι] in
/-- The dot product of two pairs splits over their matrices and their covectors. -/
theorem dotProduct_eq_trace_add (u u' : (ι × ι) ⊕ ι → ℂ) :
    u ⬝ᵥ u' = (vecMatrix u * (vecMatrix u')ᵀ).trace + (u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Matrix.trace, diag,
    Matrix.mul_apply, transpose_apply, Function.comp_apply]
  rfl

/-- A matrix strictly lowering a flag of the whole space is nilpotent. -/
theorem trace_eq_zero_of_lowering {m : ℕ} {F : Fin (m + 1) → Submodule ℂ (ι → ℂ)}
    (htop : F (Fin.last m) = ⊤) (hF : Monotone F) {N : Matrix ι ι ℂ}
    (h : ∀ i, (F i).map N.mulVecLin ≤ cutBound true F i) : N.trace = 0 := by
  have hk : ∀ i : Fin (m + 1), ∀ v ∈ F i, (N ^ ((i : ℕ) + 1)) *ᵥ v = 0 := fun i => by
    obtain ⟨k, hk⟩ := i
    induction k with
    | zero =>
      intro v hv
      have := h _ ⟨v, hv, rfl⟩
      rw [cutBound, if_pos rfl, iSup_lt_eq hF, if_pos rfl, Submodule.mem_bot,
        mulVecLin_apply] at this
      simpa using this
    | succ k ih =>
      intro v hv
      have := h _ ⟨v, hv, rfl⟩
      rw [cutBound, if_pos rfl, iSup_lt_eq hF, if_neg (Nat.succ_ne_zero k),
        mulVecLin_apply] at this
      rw [pow_succ, ← mulVec_mulVec]
      exact ih (by omega) _ (by simpa using this)
  refine (isNilpotent_trace_of_isNilpotent ⟨m + 1, ?_⟩).eq_zero
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by
    rw [Matrix.toLin'_apply, map_zero, LinearMap.zero_apply]
    exact hk (Fin.last m) v (htop ▸ Submodule.mem_top))

/-- The flag of the complements, read backwards, with the whole space at the end. -/
def reversedFlag {m : ℕ} (F : Fin (m + 1) → Submodule ℂ (ι → ℂ)) :
    Fin (m + 1 + 1) → Submodule ℂ (ι → ℂ) :=
  fun i => if (i : ℕ) ≤ m then dotComplement (F ⟨m - i, by omega⟩) else ⊤

/-- The member `m - i` of the reversed flag. -/
theorem reversedFlag_castSucc_sub {m : ℕ} (F : Fin (m + 1) → Submodule ℂ (ι → ℂ))
    (i : Fin (m + 1)) : reversedFlag F ⟨m - i, by omega⟩ = dotComplement (F i) := by
  rw [reversedFlag, if_pos (by dsimp only; omega)]
  congr 2
  exact Fin.ext (by have := i.isLt; dsimp only; omega)

/-- The dimensions of the flag of the complements. -/
def reversedDims (n : ℕ) {m : ℕ} (d : Fin (m + 1) → ℕ) : Fin (m + 1 + 1) → ℕ :=
  fun i => if (i : ℕ) ≤ m then n - d ⟨m - i, by omega⟩ else n

/-- The reversed flag is an invariant flag of the pair exactly when the transposed
operator keeps the flag and the covector lies in the member at the cut. -/
theorem reversedFlag_mem_iff {n m : ℕ} {d : Fin (m + 1) → ℕ} (hd : ∀ i, d i ≤ n)
    (hlast : d (Fin.last m) = n) (r : Fin (m + 1)) (a₀ : End ℂ (Fin n → ℂ))
    (η₀ : Dual ℂ (Fin n → ℂ)) (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)) :
    tupleSubspace (reversedFlag F) ∈
        cutFlags false (reversedDims n d) ⟨m - r, by omega⟩ a₀ η₀ ↔
      tupleSubspace F ∈ cutFlags true d r 0 0 ∧
        (∀ i, (F i).map (LinearMap.toMatrix' a₀)ᵀ.mulVecLin ≤ F i) ∧
        pairVec a₀ η₀ ∘ Sum.inr ∈ F r := by
  set A := LinearMap.toMatrix' a₀
  have ha : A.mulVecLin = a₀ := Matrix.toLin'_toMatrix' a₀
  have hη : ∀ W : Submodule ℂ (Fin n → ℂ),
      dotComplement W ≤ LinearMap.ker η₀ ↔ pairVec a₀ η₀ ∘ Sum.inr ∈ W := fun W => by
    conv_rhs => rw [← dotComplement_dotComplement W, mem_dotComplement]
    simp only [SetLike.le_def, LinearMap.mem_ker, ← pairVec_inr_dotProduct a₀]
  rw [tupleSubspace_mem_cutFlags, tupleSubspace_mem_cutFlags, reversedFlag_castSucc_sub, hη]
  simp only [cutBound, Bool.false_eq_true, if_false, if_true, LinearMap.ker_zero, le_top,
    Submodule.map_zero, bot_le, and_true, implies_true]
  constructor
  · rintro ⟨hmono, -, hdim, hinv, hcut⟩
    have hdimF : ∀ i, finrank ℂ (F i) = d i := fun i => by
      have h := hdim ⟨m - i, by omega⟩
      rw [reversedFlag_castSucc_sub, finrank_dotComplement, reversedDims,
        if_pos (by dsimp only; omega), Fintype.card_fin] at h
      have hi : (⟨m - (m - (i : ℕ)), by omega⟩ : Fin (m + 1)) = i :=
        Fin.ext (by have := i.isLt; dsimp only; omega)
      rw [hi] at h
      have := hd i
      have := (Submodule.finrank_le (F i)).trans_eq (finrank_fin_fun ℂ)
      omega
    refine ⟨⟨fun i j hij => ?_, ?_, hdimF⟩, fun i => ?_, hcut⟩
    · have h := hmono (a := ⟨m - j, by omega⟩) (b := ⟨m - i, by omega⟩)
        (by have : (i : ℕ) ≤ j := hij; rw [Fin.mk_le_mk]; omega)
      rw [reversedFlag_castSucc_sub, reversedFlag_castSucc_sub] at h
      simpa only [dotComplement_dotComplement] using dotComplement_antitone h
    · exact Submodule.eq_top_of_finrank_eq (by rw [hdimF, hlast, finrank_fin_fun])
    · have h := hinv ⟨m - i, by omega⟩
      rw [reversedFlag_castSucc_sub, ← ha, ← transpose_transpose A] at h
      simpa only [dotComplement_dotComplement] using map_dotComplement_le h
  · rintro ⟨⟨hmono, -, hdimF⟩, hinv, hcut⟩
    refine ⟨fun i j hij => ?_, ?_, fun i => ?_, fun i => ?_, hcut⟩
    · have hij' : (i : ℕ) ≤ j := hij
      unfold reversedFlag
      split_ifs with h1 h2
      · exact dotComplement_antitone (hmono (by rw [Fin.mk_le_mk]; omega))
      · exact le_top
      · omega
      · exact le_rfl
    · rw [reversedFlag, if_neg (by simp)]
    · by_cases hi : (i : ℕ) ≤ m
      · rw [show reversedFlag F i = dotComplement (F ⟨m - i, by omega⟩) from if_pos hi,
          show reversedDims n d i = n - d ⟨m - i, by omega⟩ from if_pos hi,
          finrank_dotComplement, hdimF, Fintype.card_fin]
      · rw [show reversedFlag F i = ⊤ from if_neg hi, show reversedDims n d i = n from if_neg hi,
          finrank_top, finrank_fin_fun]
    · unfold reversedFlag
      split_ifs
      · rw [← ha]
        exact map_dotComplement_le (hinv _)
      · exact le_top

/-- A flag has a strict pair of value one at a given pair unless the transposed operator keeps
the flag and the covector lies in the member at the cut. -/
theorem exists_strict_pair_iff {n m : ℕ} {d : Fin (m + 1) → ℕ} {r : Fin (m + 1)}
    (ξ₀ : (Fin n × Fin n) ⊕ Fin n → ℂ) {F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)}
    (hF : tupleSubspace F ∈ cutFlags true d r 0 0) :
    (∃ ξ : (Fin n × Fin n) ⊕ Fin n → ℂ, (∀ i, (F i).map (vecMatrix ξ).mulVecLin ≤ cutBound true F i)
        ∧ ξ ∘ Sum.inr ∈ dotComplement (F r) ∧ ξ ⬝ᵥ ξ₀ = 1) ↔
      ¬((∀ i, (F i).map (vecMatrix ξ₀)ᵀ.mulVecLin ≤ F i) ∧ ξ₀ ∘ Sum.inr ∈ F r) := by
  obtain ⟨hmono, htop, -, -, -⟩ := tupleSubspace_mem_cutFlags.1 hF
  constructor
  · rintro ⟨ξ, hξ, hw, h1⟩ ⟨hinv, hv⟩
    refine one_ne_zero (α := ℂ) (h1.symm.trans ?_)
    rw [dotProduct_eq_trace_add, mem_dotComplement.1 hw _ hv, add_zero]
    refine trace_eq_zero_of_lowering htop hmono fun i => ?_
    rw [mulVecLin_mul, Submodule.map_comp]
    exact (Submodule.map_mono (hinv i)).trans (hξ i)
  · intro h
    by_cases hv : ξ₀ ∘ Sum.inr ∈ F r
    · obtain ⟨i, hi⟩ := not_forall.1 fun h' => h ⟨h', hv⟩
      obtain ⟨_, ⟨x, hx, rfl⟩, hx'⟩ := SetLike.not_le_iff_exists.1 hi
      rw [← dotComplement_dotComplement (F i), mem_dotComplement] at hx'
      push Not at hx'
      obtain ⟨φ, hφ, hne⟩ := hx'
      rw [mulVecLin_apply] at hne
      set s := (vecMatrix ξ₀)ᵀ *ᵥ x ⬝ᵥ φ
      refine ⟨Sum.elim (fun t => x t.1 * (s⁻¹ * φ t.2)) 0, fun j => ?_,
        (dotComplement (F r)).zero_mem, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        have he : vecMatrix (Sum.elim (fun t : Fin n × Fin n => x t.1 * (s⁻¹ * φ t.2)) 0) =
            vecMulVec x (s⁻¹ • φ) := rfl
        rw [mulVecLin_apply, he, vecMulVec_mulVec, op_smul_eq_smul]
        rcases le_or_gt j i with hji | hij
        · rw [smul_dotProduct, mem_dotComplement.1 hφ _ (hmono hji hv), smul_zero, zero_smul]
          exact zero_mem _
        · refine Submodule.smul_mem _ _ ?_
          rw [cutBound, if_pos rfl]
          exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hij hx)
      · refine Eq.trans ?_ (inv_mul_cancel₀ hne)
        simp only [s, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl,
          Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, mulVec,
          transpose_apply, vecMatrix, of_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · rw [← dotComplement_dotComplement (F r), mem_dotComplement] at hv
      push Not at hv
      obtain ⟨φ, hφ, hne⟩ := hv
      refine ⟨Sum.elim 0 (((ξ₀ ∘ Sum.inr) ⬝ᵥ φ)⁻¹ • φ), fun j => ?_,
        Submodule.smul_mem _ _ hφ, ?_⟩
      · rintro _ ⟨v, -, rfl⟩
        have he : vecMatrix (Sum.elim (0 : Fin n × Fin n → ℂ)
          (((ξ₀ ∘ Sum.inr) ⬝ᵥ φ)⁻¹ • φ)) = 0 := rfl
        rw [mulVecLin_apply, he, zero_mulVec]
        exact zero_mem _
      · rw [dotProduct_eq_trace_add, show vecMatrix (Sum.elim (0 : Fin n × Fin n → ℂ)
          (((ξ₀ ∘ Sum.inr) ⬝ᵥ φ)⁻¹ • φ)) = 0 from rfl, zero_mul, trace_zero, zero_add,
          Sum.elim_comp_inr, smul_dotProduct, dotProduct_comm φ, smul_eq_mul, inv_mul_cancel₀ hne]

/-- There is one flag of the whole space alone. -/
theorem subspaceChi_cutFlags_single (n : ℕ) (a₀ : End ℂ (Fin n → ℂ)) (η₀ : Dual ℂ (Fin n → ℂ)) :
    subspaceChi (cutFlags false ![0, n] (0 : Fin (1 + 1)) a₀ η₀) = 1 := by
  have h : cutFlags false ![0, n] (0 : Fin (1 + 1)) a₀ η₀ = {tupleSubspace ![⊥, ⊤]} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun P ⟨F, hP, _, htop, hdim, _⟩ => ?_⟩
    · refine tupleSubspace_mem_cutFlags.2 ⟨fun i j hij => ?_, rfl, fun i => ?_, fun i => ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all
      · fin_cases i
        exacts [finrank_bot ℂ _, (finrank_top ℂ _).trans (finrank_fin_fun ℂ)]
      · fin_cases i <;> simp [cutBound]
      · simp
    · rw [hP]
      refine congrArg tupleSubspace (funext fun i => ?_)
      fin_cases i
      · exact Submodule.finrank_eq_zero.1 (hdim 0)
      · exact htop
  rw [h, subspaceChi, image_singleton, chi_singleton]

/-- **Incidence with the strict flags.**  The strict flags of the pairs with value one at a given
pair count, with constant coefficients, the invariant flags of that pair. -/
theorem exists_cutFlags_incidence (n : ℕ) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1)) :
    ∃ c : (Σ k : ℕ, (Fin (k + 1) → ℕ) × Fin (k + 1)) →₀ ℤ,
      ∀ (a₀ : End ℂ (Fin n → ℂ)) (η₀ : Dual ℂ (Fin n → ℂ)),
        IsConstructible (complexCoord ⁻¹'
          {z : (Fin (m + 1) × Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n) → ℂ |
            ∃ (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)) (a : End ℂ (Fin n → ℂ))
              (η : Dual ℂ (Fin n → ℂ)), z ∘ Sum.inl = flagVec F ∧ z ∘ Sum.inr = pairVec a η ∧
              tupleSubspace F ∈ cutFlags true d r a η ∧
              pairVec a η ⬝ᵥ pairVec a₀ η₀ = 1}) ∧
        chi (complexCoord ⁻¹'
          {z : (Fin (m + 1) × Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n) → ℂ |
            ∃ (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)) (a : End ℂ (Fin n → ℂ))
              (η : Dual ℂ (Fin n → ℂ)), z ∘ Sum.inl = flagVec F ∧ z ∘ Sum.inr = pairVec a η ∧
              tupleSubspace F ∈ cutFlags true d r a η ∧
              pairVec a η ⬝ᵥ pairVec a₀ η₀ = 1}) =
          c.sum fun q k => k * subspaceChi (cutFlags false q.2.1 q.2.2 a₀ η₀) := by
  classical
  by_cases hd : (∀ i, d i ≤ n) ∧ d (Fin.last m) = n
  case neg =>
    refine ⟨0, fun a₀ η₀ => ?_⟩
    have hE : {z : (Fin (m + 1) × Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n) → ℂ |
        ∃ (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)) (a : End ℂ (Fin n → ℂ))
          (η : Dual ℂ (Fin n → ℂ)), z ∘ Sum.inl = flagVec F ∧ z ∘ Sum.inr = pairVec a η ∧
          tupleSubspace F ∈ cutFlags true d r a η ∧ pairVec a η ⬝ᵥ pairVec a₀ η₀ = 1} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun z ⟨F, a, η, _, _, hF, _⟩ => hd ?_
      obtain ⟨-, htop, hdim, -, -⟩ := tupleSubspace_mem_cutFlags.1 hF
      exact ⟨fun i => (hdim i).symm.le.trans
          ((Submodule.finrank_le _).trans_eq (finrank_fin_fun ℂ)),
        by rw [← hdim, htop, finrank_top, finrank_fin_fun]⟩
    rw [hE, preimage_empty, Finsupp.sum_zero_index, chi_empty]
    exact ⟨isConstructible_empty, rfl⟩
  obtain ⟨hd, hlast⟩ := hd
  refine ⟨Finsupp.single ⟨1, (![0, n], 0)⟩ (subspaceChi (cutFlags true d r
      (0 : End ℂ (Fin n → ℂ)) (0 : Dual ℂ (Fin n → ℂ)))) +
    Finsupp.single ⟨m + 1, (reversedDims n d, ⟨m - r, by omega⟩)⟩ (-1), fun a₀ η₀ => ?_⟩
  rw [Finsupp.sum_add_index' (fun q => zero_mul _) (fun q b b' => add_mul b b' _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _),
    subspaceChi_cutFlags_single, mul_one, neg_one_mul, ← sub_eq_add_neg]
  set ξ₀ := pairVec a₀ η₀
  -- the flags, as vectors
  set S := flagVec '' {F | tupleSubspace F ∈ cutFlags true d r (0 : End ℂ (Fin n → ℂ)) 0}
  obtain ⟨hSc, hSchi⟩ := subspaceChi_eq_chi_flagVec (ι := Fin n)
    (isConstructible_cutFlags true d r (0 : End ℂ (Fin n → ℂ)) 0)
    fun P ⟨F, hP, _⟩ => ⟨F, hP⟩
  -- the system on the pairs
  let Q : (Fin (m + 1) × Fin n × Fin n → ℂ) → Fin (m + 1) → Matrix (Fin n) (Fin n) ℂ :=
    fun z i => if (i : ℕ) = 0 then 0 else memberMatrix z ⟨(i : ℕ) - 1, by omega⟩
  let M : (Fin (m + 1) × Fin n × Fin n → ℂ) →
      Matrix ((Fin (m + 1) × Fin n × Fin n) ⊕ Fin n ⊕ Unit) ((Fin n × Fin n) ⊕ Fin n) ℂ :=
    fun z => Matrix.of (Sum.elim
      (fun s => Sum.elim (fun t => (1 - Q z s.1) s.2.1 t.1 * memberMatrix z s.1 t.2 s.2.2) 0)
      (Sum.elim (fun q => Sum.elim 0 fun b => memberMatrix z r b q) fun _ => ξ₀))
  let b : (Fin (m + 1) × Fin n × Fin n) ⊕ Fin n ⊕ Unit → ℂ := Sum.elim 0 (Sum.elim 0 1)
  have hrat : ∀ s t, IsRationalOn (fun x => M (complexCoord x) s t) (complexCoord ⁻¹' S) := by
    intro s t
    have hz : ∀ i p q, IsRationalOn (fun x => memberMatrix (complexCoord x) i p q)
        (complexCoord ⁻¹' S) := fun i p q => isRationalOn_complexCoord _ (i, p, q)
    rcases s with ⟨i, p, q⟩ | q | u <;> rcases t with ⟨a, c⟩ | c
    · refine IsRationalOn.mul ((IsRationalOn.const _ _).sub ?_) (hz i c q)
      simp only [Q]
      split_ifs
      exacts [IsRationalOn.const 0 _, hz _ p a]
    · exact IsRationalOn.const 0 _
    · exact IsRationalOn.const 0 _
    · exact hz r c q
    · exact IsRationalOn.const _ _
    · exact IsRationalOn.const _ _
  have hsys : ∀ (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)), Monotone F →
      ∀ ξ : (Fin n × Fin n) ⊕ Fin n → ℂ, M (flagVec F) *ᵥ ξ = b ↔
        (∀ i, (F i).map (vecMatrix ξ).mulVecLin ≤ cutBound true F i) ∧
          ξ ∘ Sum.inr ∈ dotComplement (F r) ∧ ξ ⬝ᵥ ξ₀ = 1 := by
    intro F hF ξ
    have hQ : ∀ i, Q (flagVec F) i = toMatrix (subspaceCoord (cutBound true F i)) := fun i => by
      simp only [Q, cutBound, if_true, iSup_lt_eq hF, memberMatrix_flagVec]
      split_ifs
      · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
        simp [(Submodule.mem_bot ℂ).1 (toMatrix_subspaceCoord_mulVec_mem
          (⊥ : Submodule ℂ (Fin n → ℂ)) v)]
      · rfl
    have hrank : ∀ B : Matrix (Fin n) (Fin n) ℂ, B.rank = 0 ↔ B = 0 := fun B => by
      rw [rank_eq_zero_iff]
      exact ⟨fun h => Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using h v),
        fun h v => by simp [h]⟩
    simp only [map_mulVecLin_le_iff_rank, hrank, mem_dotComplement_iff_vecMul, ← hQ,
      ← memberMatrix_flagVec]
    set z := flagVec F
    have h1 : ∀ i p q, (M z *ᵥ ξ) (Sum.inl (i, p, q)) =
        ((1 - Q z i) * (vecMatrix ξ * memberMatrix z i)) p q := fun i p q => by
      simp only [M, mulVec, dotProduct, of_apply, Sum.elim_inl, Fintype.sum_sum_type,
        Fintype.sum_prod_type, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        Matrix.mul_apply, Finset.mul_sum, vecMatrix, Sum.elim_inr]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h2 : ∀ q, (M z *ᵥ ξ) (Sum.inr (Sum.inl q)) =
        ((ξ ∘ Sum.inr) ᵥ* memberMatrix z r) q := fun q => by
      simp [M, mulVec, vecMul, dotProduct, mul_comm]
    have h3 : (M z *ᵥ ξ) (Sum.inr (Sum.inr ())) = ξ ⬝ᵥ ξ₀ := dotProduct_comm ξ₀ ξ
    simp only [funext_iff (f := M z *ᵥ ξ), Sum.forall, Prod.forall, h1, h2, h3, b, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, Pi.one_apply, forall_const, ← Matrix.ext_iff, Matrix.zero_apply,
      funext_iff (f := (ξ ∘ Sum.inr) ᵥ* memberMatrix z r)]
  have hflag : ∀ {F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)} {a : End ℂ (Fin n → ℂ)}
      {η : Dual ℂ (Fin n → ℂ)}, tupleSubspace F ∈ cutFlags true d r a η ↔
        tupleSubspace F ∈ cutFlags true d r 0 0 ∧
        (∀ i, (F i).map (vecMatrix (pairVec a η)).mulVecLin ≤ cutBound true F i) ∧
          pairVec a η ∘ Sum.inr ∈ dotComplement (F r) := by
    intro F a η
    have ha : (vecMatrix (pairVec a η)).mulVecLin = a := Matrix.toLin'_toMatrix' a
    simp only [tupleSubspace_mem_cutFlags, ha, mem_dotComplement, pairVec_inr_dotProduct,
      LinearMap.ker_zero, Submodule.map_zero, bot_le, implies_true,
      SetLike.le_def (S := F r), LinearMap.mem_ker]
    tauto
  have hE : {z : (Fin (m + 1) × Fin n × Fin n) ⊕ ((Fin n × Fin n) ⊕ Fin n) → ℂ |
      ∃ (F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ)) (a : End ℂ (Fin n → ℂ))
        (η : Dual ℂ (Fin n → ℂ)), z ∘ Sum.inl = flagVec F ∧ z ∘ Sum.inr = pairVec a η ∧
        tupleSubspace F ∈ cutFlags true d r a η ∧ pairVec a η ⬝ᵥ ξ₀ = 1} =
      {z | z ∘ Sum.inl ∈ S ∧ M (z ∘ Sum.inl) *ᵥ (z ∘ Sum.inr) = b} := by
    ext z
    constructor
    · rintro ⟨F, a, η, hl, hr, hF, h1⟩
      obtain ⟨hF0, hlow, hcut⟩ := hflag.1 hF
      refine ⟨⟨F, hF0, hl.symm⟩, ?_⟩
      rw [hl, hr]
      exact (hsys F (tupleSubspace_mem_cutFlags.1 hF).1 _).2 ⟨hlow, hcut, h1⟩
    · rintro ⟨⟨F, hF, hl⟩, hM⟩
      rw [← hl] at hM
      obtain ⟨hlow, hcut, h1⟩ := (hsys F (tupleSubspace_mem_cutFlags.1 hF).1 _).1 hM
      rw [← pairVec_vecMatrix (z ∘ Sum.inr)] at hlow hcut h1
      exact ⟨F, _, _, hl.symm, (pairVec_vecMatrix _).symm, hflag.2 ⟨hF, hlow, hcut⟩, h1⟩
  obtain ⟨hEc, hLc, hEchi⟩ := chi_affineFamily hSc M (fun _ => b) hrat
    fun s => IsRationalOn.const _ _
  rw [hE]
  refine ⟨hEc, hEchi.trans ?_⟩
  -- the flags without such a pair
  set L := {x ∈ S | ∃ u, M x *ᵥ u = b}
  set T := flagVec '' {F | tupleSubspace F ∈ cutFlags true d r (0 : End ℂ (Fin n → ℂ)) 0 ∧
    (∀ i, (F i).map (vecMatrix ξ₀)ᵀ.mulVecLin ≤ F i) ∧ ξ₀ ∘ Sum.inr ∈ F r}
  have hdiff : complexCoord ⁻¹' T = complexCoord ⁻¹' S \ complexCoord ⁻¹' L := by
    rw [← preimage_sdiff]
    refine congrArg (complexCoord ⁻¹' ·) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨F, ⟨hF, hinv⟩, rfl⟩
      refine ⟨⟨F, hF, rfl⟩, fun ⟨_, u, hu⟩ => ?_⟩
      exact (exists_strict_pair_iff ξ₀ hF).1
        ⟨u, (hsys F (tupleSubspace_mem_cutFlags.1 hF).1 u).1 hu⟩ hinv
    · rintro ⟨⟨F, hF, rfl⟩, hL⟩
      refine ⟨F, ⟨hF, not_not.1 fun h => hL ⟨⟨F, hF, rfl⟩, ?_⟩⟩, rfl⟩
      obtain ⟨u, hu⟩ := (exists_strict_pair_iff ξ₀ hF).2 h
      exact ⟨u, (hsys F (tupleSubspace_mem_cutFlags.1 hF).1 u).2 hu⟩
  have hTc : IsConstructible (complexCoord ⁻¹' T) := hdiff ▸ hSc.diff hLc
  -- their complements are the invariant flags
  obtain ⟨hGc, hGchi⟩ := subspaceChi_eq_chi_flagVec (ι := Fin n)
    (isConstructible_cutFlags false (reversedDims n d) ⟨m - r, by omega⟩ a₀ η₀)
    fun P ⟨F, hP, _⟩ => ⟨F, hP⟩
  let f : (Fin (m + 1) × Fin n × Fin n → ℂ) → Fin (m + 1 + 1) × Fin n × Fin n → ℂ := fun z t =>
    (1 : Matrix (Fin n) (Fin n) ℂ) t.2.1 t.2.2 -
      if (t.1 : ℕ) ≤ m then z (⟨m - t.1, by omega⟩, t.2.2, t.2.1) else 0
  let g : (Fin (m + 1 + 1) × Fin n × Fin n → ℂ) → Fin (m + 1) × Fin n × Fin n → ℂ := fun z t =>
    (1 : Matrix (Fin n) (Fin n) ℂ) t.2.1 t.2.2 - z (⟨m - t.1, by omega⟩, t.2.2, t.2.1)
  have hfF : ∀ F : Fin (m + 1) → Submodule ℂ (Fin n → ℂ),
      f (flagVec F) = flagVec (reversedFlag F) := fun F => by
    funext ⟨i, p, q⟩
    simp only [f, flagVec, reversedFlag]
    split_ifs
    · rw [toMatrix_subspaceCoord_dotComplement, Matrix.sub_apply, transpose_apply]
    · have h1 : toMatrix (subspaceCoord (⊤ : Submodule ℂ (Fin n → ℂ))) = 1 :=
        Matrix.toLin'.injective (LinearMap.ext fun v => by
          simpa using (toMatrix_subspaceCoord_mulVec_eq_self_iff ⊤ v).2 trivial)
      rw [h1, sub_zero]
  have hgG : ∀ G : Fin (m + 1 + 1) → Submodule ℂ (Fin n → ℂ),
      g (flagVec G) = flagVec fun i : Fin (m + 1) => dotComplement (G ⟨m - i, by omega⟩) :=
    fun G => by
      funext ⟨i, p, q⟩
      simp only [g, flagVec, toMatrix_subspaceCoord_dotComplement, Matrix.sub_apply,
        transpose_apply]
  have hrev : ∀ G : Fin (m + 1 + 1) → Submodule ℂ (Fin n → ℂ), G (Fin.last (m + 1)) = ⊤ →
      reversedFlag (fun i : Fin (m + 1) => dotComplement (G ⟨m - i, by omega⟩)) = G := by
    intro G hG
    funext i
    unfold reversedFlag
    split_ifs with hi
    · rw [dotComplement_dotComplement]
      exact congrArg G (Fin.ext (by dsimp only; omega))
    · rw [← hG]
      exact congrArg G (Fin.ext (by simp only [Fin.val_last]; omega))
  have hchiT : chi (complexCoord ⁻¹' T) =
      subspaceChi (cutFlags false (reversedDims n d) ⟨m - r, by omega⟩ a₀ η₀) := by
    rw [← hGchi]
    refine chi_eq_of_rational_bijOn hTc hGc (f := f) (g := g) (fun t => ?_) (fun t => ?_)
      ?_ ?_ ?_ ?_
    · refine (IsRationalOn.const _ _).sub ?_
      by_cases h : (t.1 : ℕ) ≤ m
      · simpa only [if_pos h] using isRationalOn_complexCoord _ _
      · simpa only [if_neg h] using IsRationalOn.const 0 _
    · exact (IsRationalOn.const _ _).sub (isRationalOn_complexCoord _ _)
    · rintro x ⟨F, hF, hx⟩
      refine ⟨reversedFlag F, (reversedFlag_mem_iff hd hlast r a₀ η₀ F).2 hF, ?_⟩
      rw [complexCoord_realCoord, ← hx, hfF]
    · rintro y ⟨G, hG, hy⟩
      refine ⟨fun i => dotComplement (G ⟨m - i, by omega⟩),
        (reversedFlag_mem_iff hd hlast r a₀ η₀ _).1 ?_, ?_⟩
      · rwa [hrev G (tupleSubspace_mem_cutFlags.1 hG).2.1]
      · rw [complexCoord_realCoord, ← hy, hgG]
    · rintro x ⟨F, -, hx⟩
      rw [← hx, hfF, hgG]
      refine congrArg flagVec (funext fun i => ?_)
      rw [reversedFlag_castSucc_sub, dotComplement_dotComplement]
    · rintro y ⟨G, hG, hy⟩
      rw [← hy, hgG, hfF, hrev G (tupleSubspace_mem_cutFlags.1 hG).2.1]
  rw [← hchiT, ← hSchi, hdiff, chi_diff hSc hLc (preimage_mono fun x hx => hx.1)]
  ring

end SkeinStructure.PlaneCurve

end

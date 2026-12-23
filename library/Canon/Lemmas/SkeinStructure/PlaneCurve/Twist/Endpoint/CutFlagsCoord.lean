/-
The coordinates of flags with a cut.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Endpoint.CutFlags
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleComponent
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleRange
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted

/-!
# The coordinates of flags with a cut

A member of a tuple of subspaces is read off its coordinates as a block.  Invariance,
monotonicity, dimensions and the covector at the cut are conditions on ranks of products of these
blocks, so the flags with a cut form a constructible set, and so do those with a given member at
the cut.

## Main definitions

* `SkeinStructure.PlaneCurve.fibreFlags`: the flags with a given member at the cut.

## Main results

* `SkeinStructure.PlaneCurve.isConstructible_cutFlags`,
  `SkeinStructure.PlaneCurve.isConstructible_fibreFlags`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β ι : Type}

/-- The flags with a cut whose member at the cut is `U`, before the condition of the covector. -/
def fibreFlags (strict : Bool) {m : ℕ} (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (a : End ℂ (ι → ℂ)) (U : Submodule ℂ (ι → ℂ)) :
    Set (Submodule ℂ (Fin (m + 1) × ι → ℂ)) :=
  {P ∈ cutFlags strict d r a 0 | flagMember r P = U}

/-- The bound of an invariant or strict flag at the member `i`. -/
def cutBound (strict : Bool) {m : ℕ} (F : Fin (m + 1) → Submodule ℂ (ι → ℂ)) (i : Fin (m + 1)) :
    Submodule ℂ (ι → ℂ) :=
  if strict then ⨆ j : Fin (m + 1), ⨆ _ : j < i, F j else F i

variable [Fintype ι] [DecidableEq ι] {m : ℕ}

omit [DecidableEq ι] in
/-- A matrix has rank `0` exactly when it kills every vector. -/
theorem rank_eq_zero_iff {κ : Type} (M : Matrix κ ι ℂ) : M.rank = 0 ↔ ∀ v, M *ᵥ v = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  exact ⟨fun h v => LinearMap.congr_fun h v, fun h => LinearMap.ext h⟩

/-- A matrix maps one subspace into another when the projectors say so. -/
theorem map_mulVecLin_le_iff_rank (T : Matrix ι ι ℂ) (W W' : Submodule ℂ (ι → ℂ)) :
    W.map T.mulVecLin ≤ W' ↔
      ((1 - toMatrix (subspaceCoord W')) * (T * toMatrix (subspaceCoord W))).rank = 0 := by
  have hfix : ∀ v, (1 - toMatrix (subspaceCoord W')) *ᵥ v = 0 ↔ v ∈ W' := fun v => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm,
      toMatrix_subspaceCoord_mulVec_eq_self_iff]
  rw [rank_eq_zero_iff, Submodule.map_le_iff_le_comap]
  simp only [← Matrix.mulVec_mulVec, hfix]
  exact ⟨fun h v => h (toMatrix_subspaceCoord_mulVec_mem W v), fun h v hv => by
    have := h v
    rwa [(toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2 hv] at this⟩

omit [Fintype ι] [DecidableEq ι] in
/-- Before a member of a strict flag is the previous one, or nothing. -/
theorem iSup_lt_eq {F : Fin (m + 1) → Submodule ℂ (ι → ℂ)} (hF : Monotone F) (i : Fin (m + 1)) :
    (⨆ j : Fin (m + 1), ⨆ _ : j < i, F j) =
      if (i : ℕ) = 0 then ⊥ else F ⟨(i : ℕ) - 1, by omega⟩ := by
  split_ifs with h
  · refine le_antisymm (iSup₂_le fun j hj => absurd hj ?_) bot_le
    rw [Fin.lt_def]
    omega
  · refine le_antisymm (iSup₂_le fun j hj => hF ?_)
      (le_iSup₂_of_le ⟨(i : ℕ) - 1, by omega⟩ ?_ le_rfl)
    · rw [Fin.le_def]
      rw [Fin.lt_def] at hj
      dsimp only
      omega
    · rw [Fin.lt_def]
      dsimp only
      omega

omit [DecidableEq ι] in
/-- The points where finitely many rational matrices have the rank `0`. -/
theorem isConstructible_setOf_forall_rank_eq_zero {σ ρ : Type} [Fintype ρ] {Y : Set (σ → ℝ)}
    (hY : IsConstructible Y) (M : ρ → (σ → ℝ) → Matrix ι ι ℂ)
    (hM : ∀ j i k, IsRationalOn (fun x => M j x i k) Y) :
    IsConstructible {x ∈ Y | ∀ j, (M j x).rank = 0} :=
  isConstructible_setOf_ranks hY M hM fun r => ∀ j, r j = 0

/-- The flags with a cut and a condition on the member at the cut form a constructible set, if
the condition is that of a constructible set of subspaces. -/
theorem isConstructible_cutFlags_member (strict : Bool) (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) {X : Set (Submodule ℂ (ι → ℂ))}
    (hX : IsConstructible (subspaceCoord '' X)) :
    IsConstructible (subspaceCoord '' {P ∈ cutFlags strict d r a η | flagMember r P ∈ X}) := by
  classical
  set Y := range fun F : Fin (m + 1) → Submodule ℂ (ι → ℂ) => subspaceCoord (tupleSubspace F)
  let C : Fin (m + 1) → ((Fin (m + 1) × ι) × (Fin (m + 1) × ι) × Bool → ℝ) → Matrix ι ι ℂ :=
    componentMatrix
  have hC : ∀ i j k, IsRationalOn (fun x => C i x j k) Y := fun i j k =>
    isRationalOn_componentMatrix i j k
  have hconst : ∀ (A : Matrix ι ι ℂ) j k, IsRationalOn (fun _ => A j k) Y := fun A j k =>
    IsRationalOn.const _ Y
  -- the projector of the bound
  let Q : Fin (m + 1) → ((Fin (m + 1) × ι) × (Fin (m + 1) × ι) × Bool → ℝ) → Matrix ι ι ℂ :=
    fun i x => if strict then (if (i : ℕ) = 0 then 0 else C ⟨(i : ℕ) - 1, by omega⟩ x) else C i x
  have hQ : ∀ i j k, IsRationalOn (fun x => Q i x j k) Y := fun i j k => by
    simp only [Q]
    split_ifs
    exacts [IsRationalOn.const 0 Y, hC _ j k, hC _ j k]
  set Tη : Matrix ι ι ℂ := Matrix.of fun (_ : ι) j => η (Pi.single j 1)
  set Ta : Matrix ι ι ℂ := LinearMap.toMatrix' a
  have hdim := isConstructible_setOf_ranks isConstructible_range_tupleSubspace C hC
    fun ρ => ∀ i, ρ i = d i
  have hmono := isConstructible_setOf_forall_rank_eq_zero isConstructible_range_tupleSubspace
    (fun (t : {t : Fin (m + 1) × Fin (m + 1) // t.1 ≤ t.2}) x => (1 - C t.1.2 x) * C t.1.1 x)
    fun t j k => IsRationalOn.matrix_mul (fun p q => (hconst 1 p q).sub (hC _ p q)) (hC _) j k
  have hbound := isConstructible_setOf_forall_rank_eq_zero isConstructible_range_tupleSubspace
    (fun i x => (1 - Q i x) * (Ta * C i x))
    fun i j k => IsRationalOn.matrix_mul (fun p q => (hconst 1 p q).sub (hQ i p q))
      (IsRationalOn.matrix_mul (hconst Ta) (hC i)) j k
  have hlast := isConstructible_setOf_forall_rank_eq_zero isConstructible_range_tupleSubspace
    (fun (_ : Unit) x => 1 - C (Fin.last m) x)
    fun _ j k => (hconst 1 j k).sub (hC _ j k)
  have hcut := isConstructible_setOf_forall_rank_eq_zero isConstructible_range_tupleSubspace
    (fun (_ : Unit) x => Tη * C r x)
    fun _ j k => IsRationalOn.matrix_mul (hconst Tη) (hC r) j k
  have hmem := IsRegularOn.isConstructible_preimage (isRegularOn_matrixCoord (hC r))
    isConstructible_range_tupleSubspace hX
  convert ((((hdim.inter hmono).inter hbound).inter hlast).inter hcut).inter hmem using 1
  have hCF : ∀ F i, C i (subspaceCoord (tupleSubspace F)) = toMatrix (subspaceCoord (F i)) :=
    componentMatrix_subspaceCoord
  have hfix : ∀ (W : Submodule ℂ (ι → ℂ)) v, (1 - toMatrix (subspaceCoord W)) *ᵥ v = 0 ↔ v ∈ W :=
    fun W v => by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm,
        toMatrix_subspaceCoord_mulVec_eq_self_iff]
  have hlast' : ∀ W : Submodule ℂ (ι → ℂ),
      (1 - toMatrix (subspaceCoord W)).rank = 0 ↔ W = ⊤ := fun W => by
    simp only [rank_eq_zero_iff, hfix, Submodule.eq_top_iff']
  have hrow : ∀ v, Tη *ᵥ v = fun _ => η v := fun v => funext fun _ => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum]
    simp only [Tη, Matrix.mulVec, dotProduct, Matrix.of_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hη : ∀ W : Submodule ℂ (ι → ℂ),
      (Tη * toMatrix (subspaceCoord W)).rank = 0 ↔ W ≤ LinearMap.ker η := fun W => by
    simp only [rank_eq_zero_iff, ← Matrix.mulVec_mulVec, hrow]
    refine ⟨fun h v hv => ?_, fun h v => funext fun _ =>
      h (toMatrix_subspaceCoord_mulVec_mem W v)⟩
    rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
    · simp [Subsingleton.elim v 0]
    · have := congrFun (h v) i
      rwa [(toMatrix_subspaceCoord_mulVec_eq_self_iff W v).2 hv] at this
  have hdim' : ∀ W : Submodule ℂ (ι → ℂ), (toMatrix (subspaceCoord W)).rank = finrank ℂ W :=
    fun W => by rw [Matrix.rank, ← Matrix.toLin'_apply', range_toMatrix_subspaceCoord]
  have hmono' : ∀ F : Fin (m + 1) → Submodule ℂ (ι → ℂ),
      (∀ t : {t : Fin (m + 1) × Fin (m + 1) // t.1 ≤ t.2},
        ((1 - toMatrix (subspaceCoord (F t.1.2))) * toMatrix (subspaceCoord (F t.1.1))).rank = 0) ↔
      Monotone F := fun F => by
    refine ⟨fun h i j hij => ?_, fun h t => ?_⟩
    · have h' := h ⟨(i, j), hij⟩
      rw [← one_mul (toMatrix (subspaceCoord (F i))), ← map_mulVecLin_le_iff_rank] at h'
      simpa using h'
    · rw [← one_mul (toMatrix (subspaceCoord (F t.1.1))), ← map_mulVecLin_le_iff_rank]
      simpa using h t.2
  have hbound' : ∀ F : Fin (m + 1) → Submodule ℂ (ι → ℂ), Monotone F → ∀ i,
      ((1 - Q i (subspaceCoord (tupleSubspace F))) * (Ta * toMatrix (subspaceCoord (F i)))).rank
        = 0 ↔ (F i).map a ≤ cutBound strict F i := fun F hF i => by
    have hQF : Q i (subspaceCoord (tupleSubspace F)) =
        toMatrix (subspaceCoord (cutBound strict F i)) := by
      simp only [Q, cutBound, hCF, iSup_lt_eq hF]
      split_ifs
      · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
        simp [(Submodule.mem_bot ℂ).1 (toMatrix_subspaceCoord_mulVec_mem
          (⊥ : Submodule ℂ (ι → ℂ)) v)]
      · rfl
      · rfl
    rw [hQF, ← map_mulVecLin_le_iff_rank, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  ext x
  simp only [mem_image, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  constructor
  · rintro ⟨P, ⟨⟨F, rfl, hF1, hF2, hF3, hF4, hF5⟩, hPX⟩, rfl⟩
    rw [flagMember_tupleSubspace] at hPX
    have hx : subspaceCoord (tupleSubspace F) ∈ Y := ⟨F, rfl⟩
    refine ⟨⟨⟨⟨⟨⟨hx, fun i => ?_⟩, hx, fun t => ?_⟩, hx, fun i => ?_⟩, hx, fun _ => ?_⟩,
      hx, fun _ => ?_⟩, hx, F r, hPX, ?_⟩ <;> simp only [hCF]
    · rw [hdim', hF3]
    · exact (hmono' F).2 hF1 t
    · exact (hbound' F hF1 i).2 (hF4 i)
    · exact (hlast' _).2 hF2
    · exact (hη _).2 hF5
    · exact (matrixCoord_toMatrix _).symm
  · rintro ⟨⟨⟨⟨⟨⟨⟨F, rfl⟩, h1⟩, -, h2⟩, -, h3⟩, -, h4⟩, -, h5⟩, -, U, hU, hUe⟩
    simp only [hCF] at h1 h2 h3 h4 h5 hUe
    have hF := (hmono' F).1 h2
    refine ⟨_, ⟨⟨F, rfl, hF, (hlast' _).1 (h4 ()), fun i => (hdim' _).symm.trans (h1 i),
      fun i => (hbound' F hF i).1 (h3 i), (hη _).1 (h5 ())⟩, ?_⟩, rfl⟩
    rw [matrixCoord_toMatrix] at hUe
    rwa [flagMember_tupleSubspace, ← subspaceCoord_injective hUe]

/-- **Flags with a cut form a constructible set.** -/
theorem isConstructible_cutFlags (strict : Bool) (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    IsConstructible (subspaceCoord '' cutFlags strict d r a η) := by
  convert isConstructible_cutFlags_member strict d r a η (X := univ)
    (by rw [image_univ]; exact isAlgebraic_range_subspaceCoord.isConstructible) using 2
  exact Set.ext fun P => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩

/-- The flags with a given member at the cut form a constructible set. -/
theorem isConstructible_fibreFlags (strict : Bool) (d : Fin (m + 1) → ℕ) (r : Fin (m + 1))
    (a : End ℂ (ι → ℂ)) (U : Submodule ℂ (ι → ℂ)) :
    IsConstructible (subspaceCoord '' fibreFlags strict d r a U) :=
  isConstructible_cutFlags_member strict d r a 0 (X := {U})
    (by rw [image_singleton]; exact (isAlgebraic_singleton _).isConstructible)

end SkeinStructure.PlaneCurve

end

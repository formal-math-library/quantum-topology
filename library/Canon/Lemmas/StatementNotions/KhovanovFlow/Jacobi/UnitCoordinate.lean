/-
Normalised coordinates of a flag for every point of a permutohedron.
-/
import Canon.Lemmas.StatementNotions.KhovanovFlow.Jacobi.FlagCoordinate

/-!
# Normalised coordinates of a flag for every point of a permutohedron

The coordinates of `StatementNotions.KhovanovFlow.flagCoord` are not all zero in any degree, so they
can be normalised. On a face of the permutohedron the normalised coordinates, the rows that are made
of them and the matrix of `lam` in the basis of the rows split into two blocks.

## Main results

* `StatementNotions.KhovanovFlow.exists_flagCoord_pos`: in every degree some coordinate is positive.
* `StatementNotions.KhovanovFlow.row_lower`, `StatementNotions.KhovanovFlow.row_upper`: the rows on a
  face.
* `StatementNotions.KhovanovFlow.jacobi_lower`, `StatementNotions.KhovanovFlow.jacobi_upper`: the matrix
  on a face.
-/

open Finset

namespace StatementNotions.KhovanovFlow

variable {ι : Type*} [LinearOrder ι] {lam p q x : ι → ℝ} {B S T U : Finset ι} {c : ι} {i j : ℕ}

theorem flagCoord_pos_of_interior (hlam : StrictMonoOn lam S)
    (h : ∀ T ⊂ S, T.Nonempty → 0 < slack p T) (hU : U ⊆ S) : 0 < flagCoord lam S p U := by
  refine mul_pos (plucker_pos (hlam.mono hU) fun _ _ => weight_pos) (prod_pos fun T hT => ?_)
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  · rcases eq_or_ne T S with rfl | hTS
    · simp [sdiff_eq_empty_iff_subset.mpr hU]
    · exact pow_pos (ramp_pos (h T (ssubset_of_subset_of_ne (mem_powerset.mp hT) hTS) hne)) _

/-- In every degree some coordinate is positive. -/
theorem exists_flagCoord_pos (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S) (hi : i ≤
    S.card) :
    ∃ U ∈ S.powersetCard i, 0 < flagCoord lam S p U := by
  induction hp using IsPermutohedral.induction generalizing i with
  | interior p S hp h =>
    obtain ⟨U, hU⟩ := powersetCard_nonempty.mpr hi
    exact ⟨U, hU, flagCoord_pos_of_interior hlam h (mem_powersetCard.mp hU).1⟩
  | face p S B hp hBS h0 _ ih₁ ih₂ =>
    have hB := hBS.subset
    have hp := hp.isNearFace hB h0
    rcases le_total i B.card with h | h
    · obtain ⟨U, hU, hpos⟩ := ih₁ (hlam.mono hB) h
      rw [mem_powersetCard] at hU
      exact ⟨U, mem_powersetCard.mpr ⟨hU.1.trans hB, hU.2⟩,
        hpos.trans_eq (flagCoord_lower hp hB hU.1).symm⟩
    · obtain ⟨V, hV, hpos⟩ := ih₂ (i := i - B.card) (hlam.mono (coe_subset.mpr sdiff_subset)) (by
        rw [card_sdiff_of_subset hB]
        omega)
      rw [mem_powersetCard] at hV
      have hd : Disjoint B V := disjoint_sdiff.mono_right hV.1
      refine ⟨B ∪ V, mem_powersetCard.mpr ⟨union_subset hB (hV.1.trans sdiff_subset), ?_⟩, ?_⟩
      · rw [card_union_of_disjoint hd, hV.2]
        omega
      · rw [flagCoord_upper hp hB h0 hlam subset_union_left
          (union_subset hB (hV.1.trans sdiff_subset)), union_sdiff_cancel_left hd]
        exact mul_pos (mul_pos (plucker_pos (hlam.mono hB) fun _ _ => weight_pos)
          (pow_pos (Real.exp_pos _) _)) hpos

theorem degreeNorm_flagCoord_pos (hlam : StrictMonoOn lam S) (hp : IsPermutohedral p S)
    (hi : i ≤ S.card) : 0 < degreeNorm (flagCoord lam S p) S i := by
  obtain ⟨U, hU, hpos⟩ := exists_flagCoord_pos hlam hp hi
  exact Real.sqrt_pos.mpr (sum_pos' (fun _ _ => sq_nonneg _) ⟨U, hU, pow_pos hpos 2⟩)

/-- The normalised Plücker coordinates of the flag at the point `p`. -/
noncomputable def unitCoord (lam : ι → ℝ) (S : Finset ι) (p : ι → ℝ) : Finset ι → ℝ :=
  normalized (flagCoord lam S p) S

/-- The normalised coordinates depend on the coordinates of the point in `S` only. -/
theorem unitCoord_congr (h : ∀ i ∈ S, p i = q i) (hU : U ⊆ S) :
    unitCoord lam S p U = unitCoord lam S q U := by
  have h' : degreeNorm (flagCoord lam S p) S U.card = degreeNorm (flagCoord lam S q) S U.card :=
    congrArg _ (sum_congr rfl fun V hV => by rw [flagCoord_congr h (mem_powersetCard.mp hV).1])
  rw [unitCoord, unitCoord, normalized, normalized, flagCoord_congr h hU, h']

/-- The rows depend on the coordinates of the point in `S` only. -/
theorem row_congr (h : ∀ i ∈ S, p i = q i) (hc : c ∈ S) (i : ℕ) :
    row (unitCoord lam S p) S i c = row (unitCoord lam S q) S i c := by
  refine sum_congr rfl fun U hU => ?_
  have h' := (mem_powersetCard.mp hU).1.trans (erase_subset c S)
  rw [unitCoord_congr h h', unitCoord_congr h (insert_subset hc h')]

/-- The matrix depends on the coordinates of the point in `S` only. -/
theorem jacobi_congr (h : ∀ i ∈ S, p i = q i) (lam' : ι → ℝ) (i j : ℕ) :
    jacobi lam' (unitCoord lam S p) S i j = jacobi lam' (unitCoord lam S q) S i j :=
  sum_congr rfl fun c hc => by rw [row_congr h hc, row_congr h hc]

section Face

variable (hp : IsNearFace p S B) (hB : B ⊆ S) (h0 : slack p B = 0)
include hB h0

theorem unitCoord_mixed (h₁ : ¬ U ⊆ B) (h₂ : ¬ B ⊆ U) : unitCoord lam S p U = 0 := by
  rw [unitCoord, normalized, flagCoord_mixed hB h0 h₁ h₂, zero_div]

theorem row_lower_of_notMem (hi : i < B.card) (hc : c ∉ B) :
    row (unitCoord lam S p) S i c = 0 := by
  refine sum_eq_zero fun U hU => ?_
  rw [unitCoord_mixed (U := insert c U) hB h0 (fun h => hc (h (mem_insert_self c U))) fun h => ?_,
    mul_zero, mul_zero]
  have h₁ := card_le_card ((subset_insert_iff_of_notMem hc).mp h)
  rw [(mem_powersetCard.mp hU).2] at h₁
  omega

theorem row_upper_of_mem (hc : c ∈ B) :
    row (unitCoord lam S p) S (B.card + i) c = 0 := by
  refine sum_eq_zero fun U hU => ?_
  obtain ⟨hU, hU'⟩ := mem_powersetCard.mp hU
  have hcU : c ∉ U := fun h => notMem_erase c S (hU h)
  rw [unitCoord_mixed hB h0 (fun h => ?_) fun h => hcU (h hc), zero_mul, mul_zero]
  have h₁ := card_lt_card (ssubset_of_subset_of_ne h fun h => hcU (h ▸ hc))
  omega

/-- The entries of the matrix outside the two blocks are zero. -/
theorem jacobi_mixed (hi : i < B.card) : jacobi x (unitCoord lam S p) S i (B.card + j) = 0 := by
  refine sum_eq_zero fun c _ => ?_
  by_cases hc : c ∈ B
  · rw [row_upper_of_mem hB h0 hc, mul_zero, mul_zero]
  · rw [row_lower_of_notMem hB h0 hi hc, zero_mul, mul_zero]

include hp

theorem degreeNorm_lower (hi : i ≤ B.card) :
    degreeNorm (flagCoord lam S p) S i = degreeNorm (flagCoord lam B p) B i := by
  rw [degreeNorm, degreeNorm, ← sum_subset (powersetCard_mono hB) fun U hU hU' => ?_]
  · exact congrArg _ (sum_congr rfl fun U hU => by
      rw [flagCoord_lower hp hB (mem_powersetCard.mp hU).1])
  · rw [mem_powersetCard] at hU hU'
    rw [flagCoord_mixed hB h0 (fun h => hU' ⟨h, hU.2⟩) fun h => ?_, zero_pow two_ne_zero]
    exact hU' ⟨(eq_of_subset_of_card_le h (hU.2.trans_le hi)).symm.subset, hU.2⟩

theorem degreeNorm_upper (hlam : StrictMonoOn lam S) :
    degreeNorm (flagCoord lam S p) S (B.card + i) =
      plucker lam (weight lam B p) B * Real.exp (-B.card) ^ i *
        degreeNorm (flagCoord lam (S \ B) fun j => p j - B.card) (S \ B) i := by
  have hK : 0 ≤ plucker lam (weight lam B p) B * Real.exp (-B.card) ^ i :=
    mul_nonneg (plucker_pos (hlam.mono hB) fun _ _ => weight_pos).le
      (pow_nonneg (Real.exp_pos _).le _)
  rw [degreeNorm, degreeNorm, ← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg _), mul_sum]
  have hd {T : Finset ι} (hT : T ∈ (S \ B).powersetCard i) : Disjoint B T :=
    disjoint_sdiff.mono_right (mem_powersetCard.mp hT).1
  have hS {T : Finset ι} (hT : T ∈ (S \ B).powersetCard i) : B ∪ T ⊆ S :=
    union_subset hB ((mem_powersetCard.mp hT).1.trans sdiff_subset)
  refine congrArg _ (sum_of_injOn (fun V => B ∪ V) (fun T hT T' hT' h => ?_) (fun T hT => ?_)
      (fun T hT hT' => ?_) fun T hT => ?_).symm
  · have h' : (B ∪ T) \ B = (B ∪ T') \ B := congrArg (· \ B) h
    rwa [union_sdiff_cancel_left (hd hT), union_sdiff_cancel_left (hd hT')] at h'
  · exact mem_powersetCard.mpr ⟨hS hT, by
      rw [card_union_of_disjoint (hd hT), (mem_powersetCard.mp hT).2]⟩
  · rw [mem_powersetCard] at hT
    have h : ¬ B ⊆ T := fun h => hT' ⟨T \ B, mem_powersetCard.mpr
      ⟨sdiff_subset_sdiff hT.1 le_rfl, by rw [card_sdiff_of_subset h, hT.2,
          Nat.add_sub_cancel_left]⟩,
        union_sdiff_of_subset h⟩
    rw [flagCoord_mixed hB h0 (fun h' => h ?_) h, zero_pow two_ne_zero]
    exact (eq_of_subset_of_card_le h' (by omega)).symm.subset
  · rw [flagCoord_upper hp hB h0 hlam subset_union_left (hS hT), union_sdiff_cancel_left (hd hT),
      (mem_powersetCard.mp hT).2, ← mul_pow]

theorem unitCoord_lower (hU : U ⊆ B) : unitCoord lam S p U = unitCoord lam B p U := by
  rw [unitCoord, unitCoord, normalized, normalized, flagCoord_lower hp hB hU,
    degreeNorm_lower hp hB h0 (card_le_card hU)]

theorem unitCoord_upper (hlam : StrictMonoOn lam S) (hBU : B ⊆ U) (hU : U ⊆ S) :
    unitCoord lam S p U = unitCoord lam (S \ B) (fun i => p i - B.card) (U \ B) := by
  rw [unitCoord, unitCoord, normalized, normalized, flagCoord_upper hp hB h0 hlam hBU hU,
    ← card_sdiff_add_card_eq_card hBU, add_comm _ B.card, degreeNorm_upper hp hB h0 hlam,
        mul_div_mul_left]
  exact mul_ne_zero (plucker_pos (hlam.mono hB) fun _ _ => weight_pos).ne'
    (pow_ne_zero _ (Real.exp_ne_zero _))

theorem row_lower (hi : i < B.card) (hc : c ∈ B) :
    row (unitCoord lam S p) S i c = row (unitCoord lam B p) B i c := by
  rw [row, row, ← sum_subset (powersetCard_mono (erase_subset_erase c hB)) fun U hU hU' => ?_]
  · refine sum_congr rfl fun U hU => ?_
    have hUB := (mem_powersetCard.mp hU).1.trans (erase_subset c B)
    rw [unitCoord_lower hp hB h0 hUB, unitCoord_lower hp hB h0 (insert_subset hc hUB)]
  · rw [mem_powersetCard] at hU hU'
    rw [unitCoord_mixed hB h0 (fun h => hU' ⟨?_, hU.2⟩) fun h => ?_, zero_mul, mul_zero]
    · exact subset_erase.mpr ⟨h, fun h' => notMem_erase c S (hU.1 h')⟩
    · exact absurd (card_le_card h) (by omega)

theorem row_upper (hlam : StrictMonoOn lam S) (hc : c ∈ S \ B) :
    row (unitCoord lam S p) S (B.card + i) c = (-1) ^ {t ∈ B | c < t}.card *
      row (unitCoord lam (S \ B) fun j => p j - B.card) (S \ B) i c := by
  have hd {T : Finset ι} (hT : T ∈ ((S \ B).erase c).powersetCard i) : Disjoint B T :=
    disjoint_sdiff.mono_right ((mem_powersetCard.mp hT).1.trans (erase_subset _ _))
  have hS {T : Finset ι} (hT : T ∈ ((S \ B).erase c).powersetCard i) : B ∪ T ⊆ S.erase c := by
    refine union_subset (subset_erase.mpr ⟨hB, (mem_sdiff.mp hc).2⟩) ?_
    exact (mem_powersetCard.mp hT).1.trans (erase_subset_erase c sdiff_subset)
  rw [row, row, mul_sum]
  refine (sum_of_injOn (fun V => B ∪ V) (fun T hT T' hT' h => ?_) (fun T hT => ?_)
      (fun T hT hT' => ?_) fun T hT => ?_).symm
  · have h' : (B ∪ T) \ B = (B ∪ T') \ B := congrArg (· \ B) h
    rwa [union_sdiff_cancel_left (hd hT), union_sdiff_cancel_left (hd hT')] at h'
  · exact mem_powersetCard.mpr ⟨hS hT, by
      rw [card_union_of_disjoint (hd hT), (mem_powersetCard.mp hT).2]⟩
  · rw [mem_powersetCard] at hT
    have h : ¬ B ⊆ T := fun h => hT' ⟨T \ B, mem_powersetCard.mpr
      ⟨?_, by rw [card_sdiff_of_subset h, hT.2, Nat.add_sub_cancel_left]⟩, union_sdiff_of_subset h⟩
    · rw [unitCoord_mixed hB h0 (fun h' => h ?_) h, zero_mul, mul_zero]
      exact (eq_of_subset_of_card_le h' (by omega)).symm.subset
    · rw [← erase_sdiff_comm]
      exact sdiff_subset_sdiff hT.1 le_rfl
  · have hS' := (hS hT).trans (erase_subset _ _)
    rw [unitCoord_upper hp hB h0 hlam subset_union_left hS', union_sdiff_cancel_left (hd hT),
      unitCoord_upper hp hB h0 hlam (subset_union_left.trans (subset_insert c (B ∪ T)))
        (insert_subset (mem_sdiff.mp hc).1 hS'), insert_sdiff_of_notMem _ (mem_sdiff.mp hc).2,
      union_sdiff_cancel_left (hd hT), filter_union,
      card_union_of_disjoint (disjoint_filter_filter (hd hT)), pow_add, mul_assoc]

theorem jacobi_lower (hi : i < B.card) (hj : j < B.card) :
    jacobi x (unitCoord lam S p) S i j = jacobi x (unitCoord lam B p) B i j := by
  rw [jacobi, jacobi, ← sum_subset hB fun c _ hc => by
    rw [row_lower_of_notMem hB h0 hi hc, zero_mul, mul_zero]]
  exact sum_congr rfl fun c hc => by rw [row_lower hp hB h0 hi hc, row_lower hp hB h0 hj hc]

theorem jacobi_upper (hlam : StrictMonoOn lam S) :
    jacobi x (unitCoord lam S p) S (B.card + i) (B.card + j) =
      jacobi x (unitCoord lam (S \ B) fun i => p i - B.card) (S \ B) i j := by
  rw [jacobi, jacobi, ← sum_subset sdiff_subset fun c hcS hc => by
    rw [row_upper_of_mem hB h0 (by simpa [hcS] using hc), zero_mul, mul_zero]]
  refine sum_congr rfl fun c hc => ?_
  rw [row_upper hp hB h0 hlam hc, row_upper hp hB h0 hlam hc, mul_mul_mul_comm, ← pow_add,
    Even.neg_one_pow ⟨_, rfl⟩, one_mul]

end Face

end StatementNotions.KhovanovFlow

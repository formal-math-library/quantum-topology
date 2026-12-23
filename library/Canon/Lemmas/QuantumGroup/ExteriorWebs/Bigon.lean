import Canon.Lemmas.QuantumGroup.ExteriorWebs.Duality
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Linarith

/-!
# Bigons and coassociativity on the quantum exterior algebra

## Main results

* `QuantumGroup.ExteriorWebs.sum_zpow_powersetCard`: the crossing statistic on `k`-subsets is the
  Gaussian binomial;
* `QuantumGroup.ExteriorWebs.mul_split`: merge after split is a Gaussian binomial;
* `QuantumGroup.ExteriorWebs.loop_left`, `loop_right`: the bigon with one strand turned around;
* `QuantumGroup.ExteriorWebs.split_comp_split`: the split is coassociative.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ)

/-- The powers `v ^ (k (m - k) - 2 cross T (S \ T))` over the `k`-subsets `T` of a set `S` with
`m` elements add up to the Gaussian binomial. -/
theorem sum_zpow_powersetCard (S : Finset I) (k : ℕ) :
    ∑ T ∈ S.powersetCard k,
      ((v ^ ((k : ℤ) * (S.card - k) - 2 * cross T (S \ T)) : Rˣ) : R) = qBinomial v S.card k := by
  induction S using Finset.induction_on_max generalizing k with
  | empty => cases k <;> simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    cases k with
    | zero => simp
    | succ k =>
      rw [powersetCard_succ_insert has, sum_union, sum_image, card_insert_of_notMem has,
        qBinomial, ← ih, ← ih, mul_sum, mul_sum]
      · congr 1 <;> refine sum_congr rfl fun T hT => ?_
        all_goals
          obtain ⟨hTs, hcard⟩ := mem_powersetCard.1 hT
          have haT : a ∉ T := fun h => has (hTs h)
          rw [← Units.val_mul, ← zpow_add]
          apply val_zpow_congr
        · have h₁ : insert a s \ T = insert a (s \ T) := insert_sdiff_of_notMem _ haT
          have h₂ : cross T {a} = T.card := by
            rw [cross_singleton_right, filter_true_of_mem fun i hi => ha i (hTs hi)]
          rw [h₁, cross_insert_right _ (by simp [has]), h₂, hcard]
          push_cast
          ring
        · have h₁ : insert a s \ insert a T = s \ T := by
            rw [insert_sdiff_insert, sdiff_insert_of_notMem has]
          have h₂ : cross {a} (s \ T) = 0 := by
            rw [cross_singleton_left, card_eq_zero, filter_eq_empty_iff]
            exact fun i hi h => (ha i (mem_sdiff.1 hi).1).not_gt h
          rw [h₁, cross_insert_left haT, h₂]
          push_cast
          ring
      · intro T hT T' hT' h
        have hm : ∀ U ∈ s.powersetCard k, a ∉ U := fun U hU h =>
          has ((mem_powersetCard.1 hU).1 h)
        rw [← erase_insert (hm T hT), ← erase_insert (hm T' hT'), h]
      · refine disjoint_left.2 fun T hT hT' => ?_
        obtain ⟨U, _, rfl⟩ := mem_image.1 hT'
        exact has ((mem_powersetCard.1 hT).1 (mem_insert_self a U))

/-- The inverse powers give the same Gaussian binomial. -/
theorem sum_zpow_powersetCard_inv (S : Finset I) (k : ℕ) :
    ∑ T ∈ S.powersetCard k,
      ((v ^ (2 * (cross T (S \ T) : ℤ) - (k : ℤ) * (S.card - k)) : Rˣ) : R) = qBinomial v S.card k := by
  rw [← qBinomial_inv, ← sum_zpow_powersetCard]
  refine sum_congr rfl fun T _ => ?_
  rw [inv_zpow', neg_sub]

/-- A signed power is a sign times a power. -/
theorem signPow_eq (a : ℤ) :
    signPow v a = (((-1 : Rˣ) ^ a : Rˣ) : R) * ((v ^ a : Rˣ) : R) := by
  rw [← Units.val_mul, ← mul_zpow, neg_one_mul, signPow]

/-- The sign `(-1) ^ (a + b)` cancels the sign of `(-v) ^ (a - b)`. -/
theorem neg_one_pow_mul_signPow_sub (a b : ℕ) :
    (-1 : R) ^ (a + b) * signPow v ((a : ℤ) - b) = ((v ^ ((a : ℤ) - b) : Rˣ) : R) := by
  rw [signPow_eq, ← mul_assoc,
    show (a : ℤ) - b = ((a + b : ℕ) : ℤ) + (-2) * b by push_cast; ring, zpow_add (-1 : Rˣ),
    zpow_natCast, zpow_mul]
  simp [← mul_pow]

/-- Merge after split multiplies a wedge by a Gaussian binomial (first bigon). -/
theorem mul_split (k : ℕ) (S : Finset I) :
    mul v (split v k (bas S)) = qBinomial v S.card k • bas S := by
  rw [split_bas, splitBas, map_smul, map_sum, ← sum_zpow_powersetCard_inv, sum_smul, smul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hTS, hk⟩ := mem_powersetCard.1 hT
  have hd : Disjoint T (S \ T) := disjoint_sdiff
  have hc : cross T (S \ T) + cross (S \ T) T = k * (S.card - k) := by
    rw [cross_add_cross hd, card_sdiff_of_subset hTS, hk]
  rw [map_smul, mul_bas, mulBas, if_pos hd, union_sdiff_of_subset hTS, smul_smul, smul_smul,
    mul_assoc, ← signPow_add, ← hc, neg_add_eq_sub, neg_one_pow_mul_signPow_sub]
  congr 2
  apply val_zpow_congr v ?_ |> Units.ext
  have := card_le_card hTS
  zify [hk ▸ this] at hc
  omega

section Loop

variable [Fintype I]

/-- Closing the left strand of merge followed by split with cup and cap gives a Gaussian
binomial (second bigon). -/
theorem loop_left (l : ℕ) (S : Finset I) :
    ∑ T ∈ (univ : Finset I).powersetCard l, ((v ^ (-pivotExp T) : Rˣ) : R) •
      TensorProduct.lid R (Finset I →₀ R) (TensorProduct.map (Finsupp.lapply T) LinearMap.id
        (split v l (mul v (bas T ⊗ₜ[R] bas S)))) = qBinomial v Sᶜ.card l • bas S := by
  classical
  have hterm : ∀ T ∈ (univ : Finset I).powersetCard l, ((v ^ (-pivotExp T) : Rˣ) : R) •
      TensorProduct.lid R (Finset I →₀ R) (TensorProduct.map (Finsupp.lapply T) LinearMap.id
        (split v l (mul v (bas T ⊗ₜ[R] bas S)))) =
      if T ⊆ Sᶜ then ((v ^ ((l : ℤ) * (Sᶜ.card - l) - 2 * cross T (Sᶜ \ T)) : Rˣ) : R) • bas S
      else 0 := by
    intro T hT
    have hl : T.card = l := (mem_powersetCard.1 hT).2
    rw [mul_bas, mulBas]
    by_cases hd : Disjoint T S
    · have hTS : T ⊆ Sᶜ := fun c hc => mem_compl.2 (disjoint_left.1 hd hc)
      rw [if_pos hTS, if_pos hd]
      ext A
      rw [Finsupp.smul_apply, lid_map_lapply, map_smul, map_smul, coord_split, if_pos hl,
        mulBas_apply, Finsupp.smul_apply, bas_apply]
      by_cases hA : S = A
      · subst hA
        rw [if_pos ⟨hd.symm, union_comm S T⟩, if_pos rfl, signPow_inv]
        have hU : Tᶜ = S ∪ Sᶜ \ T := by
          ext c
          have := fun (hc : c ∈ T) => disjoint_left.1 hd hc
          simp; tauto
        have hdU : Disjoint S (Sᶜ \ T) := disjoint_compl_right.mono_right sdiff_subset
        have h₁ := cross_add_cross (disjoint_sdiff (s := T) (t := Sᶜ))
        have h₂ := cross_add_cross hd
        rw [card_sdiff_of_subset hTS, hl] at h₁
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
          mul_left_comm (signPow v (cross T S : ℤ)), ← signPow_add, ← sub_eq_add_neg,
          ← h₂, neg_one_pow_mul_signPow_sub, ← Units.val_mul, ← zpow_add]
        apply val_zpow_congr
        rw [pivotExp, hU, cross_union_right T hdU, cross_union_left hdU]
        have h₃ := card_le_card hTS
        zify [hl ▸ h₃] at h₁
        push_cast
        linarith
      · rw [if_neg hA, if_neg, mul_zero, smul_zero, smul_zero, smul_zero]
        rintro ⟨h₁, h₂⟩
        apply hA
        ext c
        have h₃ := fun (hc : c ∈ A) => disjoint_left.1 h₁ hc
        have h₄ := fun (hc : c ∈ T) => disjoint_left.1 hd hc
        have h₅ := Finset.ext_iff.1 h₂ c
        simp at h₅
        tauto
    · rw [if_neg hd, if_neg fun h => hd ?_]
      · simp
      · exact disjoint_left.2 fun c hc => mem_compl.1 (h hc)
  rw [sum_congr rfl hterm, ← sum_filter, ← sum_zpow_powersetCard, sum_smul]
  refine sum_congr ?_ fun T _ => rfl
  ext T
  simp [mem_powersetCard, and_comm]

/-- Closing the right strand of merge followed by split with cup and cap gives a Gaussian
binomial (second bigon, mirrored). -/
theorem loop_right (l : ℕ) (S : Finset I) :
    ∑ T ∈ (univ : Finset I).powersetCard l,
      TensorProduct.rid R (Finset I →₀ R)
        (TensorProduct.map LinearMap.id (Finsupp.lapply T ∘ₗ pivot v)
          (split v S.card (mul v (bas S ⊗ₜ[R] bas T)))) = qBinomial v Sᶜ.card l • bas S := by
  classical
  have hterm : ∀ T ∈ (univ : Finset I).powersetCard l,
      TensorProduct.rid R (Finset I →₀ R)
        (TensorProduct.map LinearMap.id (Finsupp.lapply T ∘ₗ pivot v)
          (split v S.card (mul v (bas S ⊗ₜ[R] bas T)))) =
      if T ⊆ Sᶜ then ((v ^ (2 * (cross T (Sᶜ \ T) : ℤ) - (l : ℤ) * (Sᶜ.card - l)) : Rˣ) : R) • bas S
      else 0 := by
    intro T hT
    have hl : T.card = l := (mem_powersetCard.1 hT).2
    have hp : Finsupp.lapply T ∘ₗ pivot v =
        ((v ^ pivotExp T : Rˣ) : R) • (Finsupp.lapply T : (Finset I →₀ R) →ₗ[R] R) :=
      LinearMap.ext fun w => by simp [pivot_apply]
    rw [mul_bas, mulBas, hp, TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul]
    by_cases hd : Disjoint S T
    · have hTS : T ⊆ Sᶜ := fun c hc => mem_compl.2 (disjoint_right.1 hd hc)
      rw [if_pos hTS, if_pos hd]
      ext A
      rw [Finsupp.smul_apply, rid_map_lapply, map_smul, map_smul, coord_split, mulBas_apply,
        Finsupp.smul_apply, bas_apply]
      by_cases hA : S = A
      · subst hA
        rw [if_pos rfl, if_pos ⟨hd.symm, union_comm T S⟩, if_pos rfl, signPow_inv]
        have hU : Tᶜ = S ∪ Sᶜ \ T := by
          ext c
          have := fun (hc : c ∈ T) => disjoint_right.1 hd hc
          simp; tauto
        have hdU : Disjoint S (Sᶜ \ T) := disjoint_compl_right.mono_right sdiff_subset
        have h₁ := cross_add_cross (disjoint_sdiff (s := T) (t := Sᶜ))
        have h₂ := cross_add_cross hd
        rw [card_sdiff_of_subset hTS, hl] at h₁
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one,
          mul_left_comm (signPow v (cross S T : ℤ)), ← signPow_add, ← sub_eq_add_neg,
          ← h₂, neg_one_pow_mul_signPow_sub, ← Units.val_mul, ← zpow_add]
        apply val_zpow_congr
        rw [pivotExp, hU, cross_union_right T hdU, cross_union_left hdU]
        have h₃ := card_le_card hTS
        zify [hl ▸ h₃] at h₁
        push_cast
        linarith
      · rw [if_neg hA, smul_zero]
        by_cases hAS : A.card = S.card
        · rw [if_pos hAS, if_neg, mul_zero, smul_zero, smul_zero]
          rintro ⟨h₁, h₂⟩
          apply hA
          ext c
          have h₃ := fun (hc : c ∈ T) => disjoint_left.1 h₁ hc
          have h₄ := fun (hc : c ∈ T) => disjoint_right.1 hd hc
          have h₅ := Finset.ext_iff.1 h₂ c
          simp at h₅
          tauto
        · rw [if_neg hAS, smul_zero, smul_zero]
    · rw [if_neg hd, if_neg fun h => hd ?_]
      · simp
      · exact disjoint_right.2 fun c hc => mem_compl.1 (h hc)
  rw [sum_congr rfl hterm, ← sum_filter, ← sum_zpow_powersetCard_inv, sum_smul]
  refine sum_congr ?_ fun T _ => rfl
  ext T
  simp [mem_powersetCard, and_comm]

end Loop

/-- The coefficient functional of `x_A ⊗ (x_B ⊗ x_C)` on the tensor cube. -/
noncomputable def coord₃ (A B C : Finset I) :
    (Finset I →₀ R) ⊗[R] ((Finset I →₀ R) ⊗[R] (Finset I →₀ R)) →ₗ[R] R :=
  LinearMap.mul' R R ∘ₗ TensorProduct.map (Finsupp.lapply A) (coord B C)

omit [LinearOrder I] in
/-- A triple tensor is determined by its coefficients. -/
theorem coord₃_ext {x y : (Finset I →₀ R) ⊗[R] ((Finset I →₀ R) ⊗[R] (Finset I →₀ R))}
    (h : ∀ A B C, coord₃ A B C x = coord₃ A B C y) : x = y := by
  apply (TensorProduct.congr (LinearEquiv.refl R (Finset I →₀ R))
    (finsuppTensorFinsupp' R (Finset I) (Finset I)) ≪≫ₗ
    finsuppTensorFinsupp' R (Finset I) (Finset I × Finset I)).injective
  ext ⟨A, B, C⟩
  have key : ∀ z : (Finset I →₀ R) ⊗[R] ((Finset I →₀ R) ⊗[R] (Finset I →₀ R)),
      finsuppTensorFinsupp' R (Finset I) (Finset I × Finset I)
        (TensorProduct.congr (LinearEquiv.refl R (Finset I →₀ R))
          (finsuppTensorFinsupp' R (Finset I) (Finset I)) z) (A, B, C) = coord₃ A B C z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a w =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul b c => simp [coord₃, finsuppTensorFinsupp'_apply_apply]
      | add b c hb hc => simp only [tmul_add, map_add, Finsupp.add_apply, hb, hc]
    | add a b ha hb => simp [ha, hb]
  simpa only [LinearEquiv.trans_apply, key] using h A B C

/-- The coefficients of a split of the second factor. -/
theorem coord₃_lTensor_split (k : ℕ) (A B C : Finset I) (U : Finset I)
    (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R))
    (hU : ∀ V, coord B C (split v k (bas V)) ≠ 0 → V = U) :
    coord₃ A B C ((split v k).lTensor (Finset I →₀ R) z) =
      coord B C (split v k (bas U)) * coord A U z := by
  suffices h : coord₃ A B C ∘ₗ (split v k).lTensor (Finset I →₀ R) =
      coord B C (split v k (bas U)) • coord A U from LinearMap.congr_fun h z
  refine tensor_hom_ext fun S T => ?_
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, coord₃, TensorProduct.map_tmul,
    LinearMap.mul'_apply, LinearMap.smul_apply, coord_tmul, Finsupp.lapply_apply, smul_eq_mul]
  by_cases h : T = U
  · subst h; simp [bas_apply, mul_comm]
  · rw [show coord B C (split v k (bas T)) = 0 from of_not_not fun h' => h (hU T h')]
    simp [bas_apply, h]

/-- The coefficients of a split of the first factor. -/
theorem coord₃_rTensor_split (k : ℕ) (A B C : Finset I) (U : Finset I)
    (z : (Finset I →₀ R) ⊗[R] (Finset I →₀ R))
    (hU : ∀ V, coord A B (split v k (bas V)) ≠ 0 → V = U) :
    coord₃ A B C (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R) (Finset I →₀ R)
        ((split v k).rTensor (Finset I →₀ R) z)) =
      coord A B (split v k (bas U)) * coord U C z := by
  have hassoc : ∀ (w : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) (c : Finset I →₀ R),
      coord₃ A B C (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R) (Finset I →₀ R)
        (w ⊗ₜ c)) = coord A B w * c C := by
    intro w c
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [coord₃, mul_assoc]
    | add a b ha hb => simp [add_tmul, ha, hb, add_mul]
  suffices h : coord₃ A B C ∘ₗ (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R)
      (Finset I →₀ R)).toLinearMap ∘ₗ (split v k).rTensor (Finset I →₀ R) =
      coord A B (split v k (bas U)) • coord U C from LinearMap.congr_fun h z
  refine tensor_hom_ext fun S T => ?_
  simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe, hassoc,
    LinearMap.smul_apply, coord_tmul, smul_eq_mul]
  by_cases h : S = U
  · subst h; simp [bas_apply]
  · rw [show coord A B (split v k (bas S)) = 0 from of_not_not fun h' => h (hU S h')]
    simp [bas_apply, h]

/-- Only the union can split into two given parts. -/
theorem eq_union_of_coord_split_ne_zero {k : ℕ} {A B V : Finset I}
    (h : coord A B (split v k (bas V)) ≠ (0 : R)) : V = A ∪ B := by
  rw [coord_split, mulBas_apply] at h
  split_ifs at h with _ h'
  · rw [← h'.2, union_comm]
  all_goals simp at h

/-- The split is coassociative. -/
theorem split_comp_split (r s : ℕ) :
    (split (I := I) v r).lTensor (Finset I →₀ R) ∘ₗ split v s =
      (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R) (Finset I →₀ R)).toLinearMap ∘ₗ
        (split v s).rTensor (Finset I →₀ R) ∘ₗ split v (s + r) := by
  refine hom_ext fun S => coord₃_ext fun A B C => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [coord₃_lTensor_split v r A B C (B ∪ C) _ fun V => eq_union_of_coord_split_ne_zero v,
    coord₃_rTensor_split v s A B C (A ∪ B) _ fun V => eq_union_of_coord_split_ne_zero v,
    coord_split, coord_split, coord_split, coord_split]
  simp only [mulBas_apply, signPow_inv]
  by_cases hA : A.card = s
  swap
  · simp [hA]
  by_cases hAB : Disjoint A B
  swap
  · simp [hAB, disjoint_comm]
  by_cases hB : B.card = r
  swap
  · simp [hA, hB, card_union_of_disjoint hAB]
  rw [if_pos hA, if_pos hB, if_pos hA, card_union_of_disjoint hAB, hA, hB, if_pos rfl,
    if_pos (show Disjoint B A ∧ B ∪ A = A ∪ B from ⟨hAB.symm, union_comm B A⟩)]
  by_cases hBC : Disjoint C B
  swap
  · simp [hBC, disjoint_union_right]
  by_cases hd : Disjoint C A ∧ C ∪ B ∪ A = S
  · obtain ⟨hAC, rfl⟩ := hd
    have hu : C ∪ (A ∪ B) = C ∪ B ∪ A := by rw [union_comm A, union_assoc]
    rw [if_pos (show Disjoint C B ∧ C ∪ B = B ∪ C from ⟨hBC, union_comm C B⟩),
      if_pos (show Disjoint (B ∪ C) A ∧ B ∪ C ∪ A = C ∪ B ∪ A from
        ⟨disjoint_union_left.2 ⟨hAB.symm, hAC⟩, by rw [union_comm B C]⟩),
      if_pos (show Disjoint C (A ∪ B) ∧ C ∪ (A ∪ B) = C ∪ B ∪ A from
        ⟨disjoint_union_right.2 ⟨hAC, hBC⟩, hu⟩),
      card_union_of_disjoint hBC.symm, cross_union_left hBC.symm, cross_union_right _ hAB, hB]
    push_cast
    simp only [neg_add, signPow_add, mul_add, add_mul, pow_add]
    ring
  · rw [if_neg (fun h : Disjoint (B ∪ C) A ∧ B ∪ C ∪ A = S => hd
      ⟨(disjoint_union_left.1 h.1).2, by rw [union_comm C B]; exact h.2⟩),
      if_neg (fun h : Disjoint C (A ∪ B) ∧ C ∪ (A ∪ B) = S => hd
      ⟨(disjoint_union_right.1 h.1).1, by rw [union_assoc, union_comm B A]; exact h.2⟩)]
    simp

end QuantumGroup.ExteriorWebs

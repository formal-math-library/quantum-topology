/-
The operators of merges, splits and tags in the exterior algebra model.
-/
import Canon.Lemmas.WebCategory.CKM.Model
import Canon.Lemmas.WebCategory.CKM.Webs

/-!
# Merges, splits and tags in the model

* `Skein.CKM.modelOp_mergeWeb`: the merge web acts as the merge of the exterior algebra, also
  when a label is `0` or `n`.
* `Skein.CKM.modelOp_splitWeb`: the split web acts as the split.
* `Skein.CKM.modelOp_tagWeb`, `Skein.CKM.modelOp_tagWebRight`: the tags act as the tag and as
  its transpose after the pivot.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs TensorProduct

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- The state of a strand `a` with the subset `T`: strands `0` and `n` are erased. -/
def strandState (n a : ℕ) (T : Finset (Fin n)) : List (Finset (Fin n)) :=
  if 0 < a ∧ a < n then [T] else []

/-- Combinations of subsets as combinations of states of one strand. -/
noncomputable def toState (n a : ℕ) :
    (Finset (Fin n) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.lmapDomain K K (strandState n a)

/-- A basis vector as a state of one strand. -/
@[simp] theorem toState_bas (a : ℕ) (T : Finset (Fin n)) :
    toState n a (bas T : Finset (Fin n) →₀ K) = Finsupp.single (strandState n a T) 1 := by
  rw [toState, bas, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Tensors as combinations of states of two strands. -/
noncomputable def pairState (n a b : ℕ) :
    (Finset (Fin n) →₀ K) ⊗[K] (Finset (Fin n) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.lmapDomain K K (fun p => strandState n a p.1 ++ strandState n b p.2) ∘ₗ
    (finsuppTensorFinsupp' K (Finset (Fin n)) (Finset (Fin n))).toLinearMap

/-- A pair of basis vectors as a state of two strands. -/
@[simp] theorem pairState_bas (a b : ℕ) (T U : Finset (Fin n)) :
    pairState n a b (bas T ⊗ₜ[K] bas U) =
      Finsupp.single (strandState n a T ++ strandState n b U) 1 := by
  rw [pairState, LinearMap.comp_apply, LinearEquiv.coe_coe, bas, bas,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]

/-- The split of a wedge as a sum over the subsets of its first output. -/
theorem split_bas_eq_sum_coord {I : Type*} [LinearOrder I] (k : ℕ) (S : Finset I) :
    split v k (bas S) = ∑ T ∈ S.powersetCard k,
      coord T (S \ T) (split v k (bas S)) • bas T ⊗ₜ[K] bas (S \ T) := by
  conv_lhs => rw [split_bas, splitBas, smul_sum]
  refine sum_congr rfl fun T hT => ?_
  obtain ⟨hTS, hk⟩ := mem_powersetCard.1 hT
  rw [smul_smul, coord_split, if_pos hk, mulBas_apply,
    if_pos ⟨sdiff_disjoint, sdiff_union_of_subset hTS⟩, signPow_inv, hk,
    card_sdiff_of_subset hTS, hk]

/-- The state of a strand in range. -/
theorem strandState_of_mem {a : ℕ} (h : 0 < a ∧ a < n) (T : Finset (Fin n)) :
    strandState n a T = [T] := if_pos h

/-- An erased strand has the empty state. -/
theorem strandState_of_notMem {a : ℕ} (h : ¬(0 < a ∧ a < n)) (T : Finset (Fin n)) :
    strandState n a T = [] := if_neg h

/-- The state of a strand has the length of its word. -/
theorem length_strandState (a : ℕ) (T : Finset (Fin n)) :
    (strandState n a T).length = (strand n a).length := by
  unfold strandState strand
  split_ifs <;> rfl

/-- The vector of a vertex in its first position. -/
theorem pieceOp_vertex_zero (x : VertexKind n) (t : List (Finset (Fin n))) :
    pieceOp v (.vertex (⟨x, 0⟩ : Vertex n)) t = baseVal v x := by
  change turnVal v x.baseLegs 0 (baseVal v x) = baseVal v x
  have h : turnVal v x.baseLegs 0 = LinearMap.id := by
    refine Finsupp.lhom_ext fun s r => ?_
    simp [turnVal, turnExp]
  rw [h, LinearMap.id_apply]

/-- The vector of an incoming tag turned once. -/
theorem pieceOp_tagIn_one (k : Label n) (t : List (Finset (Fin n))) :
    pieceOp v (.vertex (⟨.tagIn k, (1 : Fin 2)⟩ : Vertex n)) t =
      ∑ T ∈ univ.powersetCard k.1, tag v (bas T) (bas Tᶜ) • Finsupp.single [Tᶜ, T] 1 := by
  change turnVal v [(k, -1), (k.compl, -1)] 1 (baseVal v (.tagIn k)) = _
  simp only [baseVal, map_sum, map_smul]
  refine sum_congr rfl fun T _ => ?_
  simp [turnVal, turnExp]
  congr 1
  rw [mul_right_comm, Units.inv_mul, one_mul]

/-- The vector of an outgoing tag turned once. -/
theorem pieceOp_tagOut_one (k : Label n) (t : List (Finset (Fin n))) :
    pieceOp v (.vertex (⟨.tagOut k, (1 : Fin 2)⟩ : Vertex n)) t =
      ∑ T ∈ univ.powersetCard k.1,
        coord Tᶜ T (split v (n - k.1) (bas univ)) • Finsupp.single [Tᶜ, T] 1 := by
  change turnVal v [(k, 1), (k.compl, 1)] 1 (baseVal v (.tagOut k)) = _
  simp only [baseVal, map_sum, map_smul]
  refine sum_congr rfl fun T _ => ?_
  simp [turnVal, turnExp]
  congr 1
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- The tag with its distinguished side on the left is the tag. -/
theorem modelOp_tagWeb (k : Label n) {T : Finset (Fin n)} (hT : T.card = k.1) :
    modelOp v (tagWeb K k) (Finsupp.single [T] 1) =
      tag v (bas T) (bas Tᶜ) • Finsupp.single [Tᶜ] 1 := by
  rw [tagWeb, vertexLayer, modelOp_mul,
    show ([T] : List (Finset (Fin n))) = [T] ++ [] ++ [] by simp,
    modelOp_layer (l := [upward k]) (r := []) v _ rfl rfl]
  rw [pieceOp_vertex_zero]
  simp only [baseVal, map_sum, map_smul, embed_single]
  rw [sum_eq_single T]
  · rw [show [T] ++ [T, Tᶜ] ++ [] = [] ++ [T, T] ++ [Tᶜ] by simp,
      modelOp_layer (l := []) (r := [downward k.compl]) v _ rfl rfl]
    simp only [pieceOp, capWeight, if_pos, map_smul, embed_single, smul_smul,
      List.nil_append]
    congr 1
    rw [mul_right_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_mul]
  · intro U _ hU
    rw [show [T] ++ [U, Uᶜ] ++ [] = [] ++ [T, U] ++ [Uᶜ] by simp,
      modelOp_layer (l := []) (r := [downward k.compl]) v _ rfl rfl]
    simp [pieceOp, Ne.symm hU]
  · intro h
    exact absurd (mem_powersetCard.2 ⟨subset_univ T, hT⟩) h

/-- The tag with its distinguished side on the right is the transposed tag after the pivot. -/
theorem modelOp_tagWebRight (k : Label n) {T : Finset (Fin n)} (hT : T.card = k.1) :
    modelOp v (tagWebRight K k) (Finsupp.single [T] 1) =
      tag v (bas Tᶜ) (pivot v (bas T)) • Finsupp.single [Tᶜ] 1 := by
  rw [tagWebRight, vertexLayer, modelOp_mul,
    show ([T] : List (Finset (Fin n))) = [T] ++ [] ++ [] by simp,
    modelOp_layer (l := [upward k]) (r := []) v _ rfl rfl]
  erw [pieceOp_tagIn_one]
  simp only [map_sum, map_smul, embed_single]
  rw [sum_eq_single Tᶜ]
  · rw [compl_compl, show [T] ++ [T, Tᶜ] ++ [] = [] ++ [T, T] ++ [Tᶜ] by simp,
      modelOp_layer (l := []) (r := [downward k.compl]) v _ rfl rfl]
    simp only [pieceOp, capWeight, if_pos, map_smul, embed_single, smul_smul,
      List.nil_append, pivot_bas, smul_eq_mul]
    congr 1
    ring
  · intro U _ hU
    have hU' : T ≠ Uᶜ := fun h => hU (by rw [h, compl_compl])
    rw [show [T] ++ [Uᶜ, U] ++ [] = [] ++ [T, Uᶜ] ++ [U] by simp,
      modelOp_layer (l := []) (r := [downward k.compl]) v _ rfl rfl]
    simp [pieceOp, hU']
  · intro h
    exact absurd (mem_powersetCard.2 ⟨subset_univ Tᶜ, by
      rw [card_compl, hT, Fintype.card_fin]; rfl⟩) h

/-- The cotag with its distinguished side on the right is a coefficient of the split of the top
wedge. -/
theorem modelOp_cotagWebRight (k : Label n) {T : Finset (Fin n)} (hT : T.card = k.1) :
    modelOp v (cotagWebRight K k) (Finsupp.single [T] 1) =
      coord T Tᶜ (split v k.1 (bas univ)) • Finsupp.single [Tᶜ] 1 := by
  rw [cotagWebRight, vertexLayer, modelOp_mul,
    show ([T] : List (Finset (Fin n))) = [T] ++ [] ++ [] by simp,
    modelOp_layer (l := [downward k]) (r := []) v _ rfl rfl]
  erw [pieceOp_tagOut_one]
  simp only [map_sum, map_smul, embed_single]
  rw [sum_eq_single Tᶜ]
  · rw [compl_compl, show [T] ++ [T, Tᶜ] ++ [] = [] ++ [T, T] ++ [Tᶜ] by simp,
      modelOp_layer (l := []) (r := [upward k.compl]) v _ rfl rfl]
    simp [pieceOp, capWeight, Label.compl, Nat.sub_sub_self k.2.2.le]
  · intro U _ hU
    have hU' : T ≠ Uᶜ := fun h => hU (by rw [h, compl_compl])
    rw [show [T] ++ [Uᶜ, U] ++ [] = [] ++ [T, Uᶜ] ++ [U] by simp,
      modelOp_layer (l := []) (r := [upward k.compl]) v _ rfl rfl]
    simp [pieceOp, hU']
  · intro h
    exact absurd (mem_powersetCard.2 ⟨subset_univ Tᶜ, by
      rw [card_compl, hT, Fintype.card_fin]; rfl⟩) h

/-- The merge web acts as the merge, also when one of its three labels is `0` or `n`. -/
theorem modelOp_mergeWeb {a b : ℕ} (h : a + b ≤ n) {T U : Finset (Fin n)} (hT : T.card = a)
    (hU : U.card = b) :
    modelOp v (mergeWeb K a b) (Finsupp.single (strandState n a T ++ strandState n b U) 1) =
      toState n (a + b) (mulBas v T U) := by
  unfold mergeWeb
  rw [if_neg (by omega)]
  by_cases h0 : 0 < a ∧ 0 < b
  swap
  · rw [dif_neg h0, modelOp, stateOp_one, LinearMap.id_apply]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · obtain rfl : T = ∅ := card_eq_zero.1 (hT.trans ha)
      subst ha
      simp [mulBas, strandState]
    · obtain rfl : b = 0 := by omega
      obtain rfl : U = ∅ := card_eq_zero.1 hU
      simp [mulBas, strandState]
  rw [dif_pos h0, strandState_of_mem ⟨h0.1, by omega⟩, strandState_of_mem ⟨h0.2, by omega⟩]
  by_cases hn : a + b < n
  · rw [dif_pos hn]
    simp only [vertexLayer]
    rw [modelOp_mul, modelOp_mul,
      show ([T] ++ [U] : List (Finset (Fin n))) = [T, U] ++ [] ++ [] by simp,
      modelOp_layer v (l := [_, _]) (r := []) _ rfl rfl]
    rw [pieceOp_vertex_zero]
    simp only [baseVal, map_sum, map_smul, embed_single]
    have key : ∀ T' U' : Finset (Fin n),
        modelOp v (PlanarWebSignature.layer K [] (.cap (upward ⟨a, h0.1, by omega⟩))
            [upward (Label.add (⟨a, h0.1, by omega⟩ : Label n) ⟨b, h0.2, by omega⟩ hn)])
          (modelOp v (PlanarWebSignature.layer K [upward ⟨a, h0.1, by omega⟩]
              (.cap (upward ⟨b, h0.2, by omega⟩))
              [downward ⟨a, h0.1, by omega⟩,
                upward (Label.add (⟨a, h0.1, by omega⟩ : Label n) ⟨b, h0.2, by omega⟩ hn)])
            (Finsupp.single ([T, U] ++ [U', T', T' ∪ U'] ++ []) 1)) =
        if U = U' ∧ T = T' then (((v ^ pivotExp U : Kˣ) : K) * ((v ^ pivotExp T : Kˣ) : K)) •
          Finsupp.single [T' ∪ U'] 1 else 0 := by
      intro T' U'
      rw [show [T, U] ++ [U', T', T' ∪ U'] ++ [] = [T] ++ [U, U'] ++ [T', T' ∪ U'] by simp,
        modelOp_layer v (l := [_]) (r := [_, _]) _ rfl rfl]
      by_cases hU' : U = U'
      swap
      · simp [pieceOp, hU']
      simp only [pieceOp, if_pos hU', capWeight, if_pos, map_smul, embed_single]
      rw [show [T] ++ [] ++ [T', T' ∪ U'] = [] ++ [T, T'] ++ [T' ∪ U'] by simp,
        modelOp_layer v (l := []) (r := [_]) _ rfl rfl]
      by_cases hT' : T = T'
      swap
      · simp [pieceOp, hT']
      simp only [pieceOp, if_pos hT', if_pos (And.intro hU' hT'), capWeight, if_pos, map_smul,
        embed_single, List.nil_append, smul_smul]
    simp only [key]
    rw [sum_eq_single T]
    · by_cases hd : Disjoint T U
      · have hUT : U ⊆ Tᶜ := fun c hc => mem_compl.2 (disjoint_right.1 hd hc)
        rw [sum_eq_single U]
        · rw [if_pos ⟨rfl, rfl⟩, mulBas_apply, if_pos ⟨hd, rfl⟩, mulBas, if_pos hd, map_smul,
            toState_bas, strandState_of_mem ⟨by omega, hn⟩, smul_smul]
          congr 1
          rw [mul_mul_mul_comm, mul_comm (signPow v _), ← mul_assoc, ← Units.val_mul,
            ← Units.val_mul, ← zpow_add, ← zpow_add]
          have hp : pivotExp (T ∪ U) = pivotExp T + pivotExp U := pivotExp_union hd
          rw [show -pivotExp (T ∪ U) + pivotExp U + pivotExp T = 0 by omega, zpow_zero,
            Units.val_one, one_mul]
        · intro U' _ hU'
          rw [if_neg fun h => hU' h.1.symm, smul_zero]
        · intro h'
          exact absurd (mem_powersetCard.2 ⟨hUT, hU⟩) h'
      · rw [mulBas, if_neg hd, map_zero, sum_eq_zero]
        intro U' hU'
        rw [if_neg, smul_zero]
        rintro ⟨rfl, -⟩
        exact hd (disjoint_compl_right.mono_right (mem_powersetCard.1 hU').1)
    · intro T' _ hT'
      refine sum_eq_zero fun U' _ => ?_
      rw [if_neg fun h => hT' h.2.symm, smul_zero]
    · intro h'
      exact absurd (mem_powersetCard.2 ⟨subset_univ T, hT⟩) h'
  · rw [dif_neg hn, dif_pos ⟨by omega, by omega⟩, modelOp_mul,
      show Finsupp.single ([T] ++ [U]) (1 : K) = embed K [T] [] (Finsupp.single [U] 1) by simp,
      modelOp_whisk v _ (l := [_]) (r := []) rfl rfl, modelOp_tagWebRight v _ hU, map_smul,
      map_smul, embed_single,
      show [T] ++ [Uᶜ] ++ [] = [] ++ [T, Uᶜ] ++ [] by simp,
      modelOp_layer v (l := []) (r := []) _ rfl rfl]
    by_cases hTU : T = Uᶜ
    · subst hTU
      have hd : Disjoint Uᶜ U := disjoint_compl_left
      simp only [pieceOp, capWeight, if_pos, map_smul, embed_single, smul_smul,
        List.nil_append]
      rw [mulBas, if_pos hd, map_smul, toState_bas, strandState_of_notMem (by omega), pivot_bas,
        map_smul, tag_bas_bas, if_pos (compl_compl U).symm, compl_compl, smul_eq_mul]
      congr 1
      rw [mul_comm _ (signPow v _), mul_assoc, ← Units.val_mul, ← zpow_add,
        ← pivotExp_union hd.symm, union_compl, pivotExp_univ, zpow_zero, Units.val_one, mul_one]
    · rw [mulBas, if_neg, map_zero]
      · simp [pieceOp, hTU]
      intro hd
      apply hTU
      refine eq_of_subset_of_card_le (fun c hc => mem_compl.2 (disjoint_left.1 hd hc)) ?_
      rw [card_compl, hU, hT, Fintype.card_fin]
      omega

/-- The split web acts as the split, also when one of its three labels is `0` or `n`. -/
theorem modelOp_splitWeb {a b : ℕ} (h : a + b ≤ n) {S : Finset (Fin n)} (hS : S.card = a + b) :
    modelOp v (splitWeb K a b) (Finsupp.single (strandState n (a + b) S) 1) =
      pairState n a b (split v a (bas S)) := by
  rw [split_bas_eq_sum_coord v a S, map_sum]
  simp only [map_smul, pairState_bas]
  unfold splitWeb
  rw [if_neg (by omega)]
  by_cases h0 : 0 < a ∧ 0 < b
  swap
  · rw [dif_neg h0, modelOp, stateOp_one, LinearMap.id_apply]
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      rw [powersetCard_zero, sum_singleton, coord_split, if_pos card_empty, mulBas_apply]
      simp [strandState]
    · obtain rfl : b = 0 := by omega
      rw [Nat.add_zero] at hS
      rw [show S.powersetCard a = {S} by rw [← hS, powersetCard_self], sum_singleton, coord_split,
        if_pos hS, mulBas_apply]
      simp [strandState]
  rw [dif_pos h0]
  simp only [strandState_of_mem (n := n) (a := a) ⟨h0.1, by omega⟩,
    strandState_of_mem (n := n) (a := b) ⟨h0.2, by omega⟩, List.singleton_append]
  by_cases hn : a + b < n
  · rw [dif_pos hn, strandState_of_mem ⟨by omega, hn⟩]
    simp only [vertexLayer]
    rw [modelOp_mul,
      show ([S] : List (Finset (Fin n))) = [S] ++ [] ++ [] by simp,
      modelOp_layer v (l := [_]) (r := []) _ rfl rfl]
    rw [pieceOp_vertex_zero]
    simp only [baseVal, map_sum, map_smul, embed_single]
    have key : ∀ T U : Finset (Fin n),
        modelOp v (PlanarWebSignature.layer K []
            (.cap (upward (Label.add (⟨a, h0.1, by omega⟩ : Label n) ⟨b, h0.2, by omega⟩ hn)))
            [upward ⟨a, h0.1, by omega⟩, upward ⟨b, h0.2, by omega⟩])
          (Finsupp.single ([S] ++ [T ∪ U, T, U] ++ []) 1) =
        if S = T ∪ U then ((v ^ pivotExp S : Kˣ) : K) • Finsupp.single [T, U] 1 else 0 := by
      intro T U
      rw [show [S] ++ [T ∪ U, T, U] ++ [] = [] ++ [S, T ∪ U] ++ [T, U] by simp,
        modelOp_layer v (l := []) (r := [_, _]) _ rfl rfl]
      by_cases hs : S = T ∪ U
      · simp [pieceOp, hs, capWeight]
      · simp [pieceOp, hs]
    simp only [key]
    rw [← sum_subset (powersetCard_mono (subset_univ S))]
    · refine sum_congr rfl fun T hT => ?_
      obtain ⟨hTS, hTa⟩ := mem_powersetCard.1 hT
      rw [sum_eq_single (S \ T)]
      · rw [union_sdiff_of_subset hTS, if_pos rfl, smul_smul]
        congr 1
        rw [mul_right_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, one_mul]
      · intro U hU hU'
        rw [if_neg, smul_zero]
        rintro rfl
        exact hU' (by rw [union_sdiff_left, sdiff_eq_self_of_disjoint
          (disjoint_compl_left.mono_left (mem_powersetCard.1 hU).1)])
      · intro h'
        refine absurd (mem_powersetCard.2 ⟨fun c hc => mem_compl.2 (mem_sdiff.1 hc).2, ?_⟩) h'
        rw [card_sdiff_of_subset hTS, hS, hTa]
        simp
    · intro T hT hT'
      refine sum_eq_zero fun U _ => ?_
      rw [if_neg, smul_zero]
      rintro rfl
      exact hT' (mem_powersetCard.2 ⟨subset_union_left, (mem_powersetCard.1 hT).2⟩)
  · obtain rfl : S = univ := (card_eq_iff_eq_univ S).1 (by rw [Fintype.card_fin]; omega)
    rw [dif_neg hn, dif_pos ⟨by omega, by omega⟩, strandState_of_notMem (by omega), modelOp_mul,
      show ([] : List (Finset (Fin n))) = [] ++ [] ++ [] by simp,
      modelOp_layer v (l := []) (r := []) _ rfl rfl]
    simp only [pieceOp, cupWeight, if_pos, map_sum, one_smul, embed_single]
    refine sum_congr rfl fun T hT => ?_
    rw [show [] ++ [T, T] ++ [] = [T] ++ [T] ++ ([] : List (Finset (Fin n))) by simp,
      ← embed_single [T] [] [T] 1, modelOp_whisk v _ (l := [_]) (r := []) rfl rfl,
      modelOp_cotagWebRight v _ (mem_powersetCard.1 hT).2, map_smul, embed_single, ← compl_eq_univ_sdiff]
    rfl

end Skein.CKM

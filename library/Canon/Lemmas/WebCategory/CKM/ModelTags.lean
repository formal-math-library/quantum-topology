/-
The relations of tags hold in the exterior algebra model.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Bigon
import Canon.Lemmas.WebCategory.CKM.ModelWebs

/-!
# The switch and the migrations of tags in the model

* `Skein.CKM.modelOp_switchTag`: moving a tag to the other side is a sign.
* `Skein.CKM.modelOp_tagMigration`, `Skein.CKM.modelOp_tagMigration'`: both migrations of tags.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs TensorProduct

namespace Skein.CKM

open PlanarWebSignature

variable {n : ℕ} {K : Type u} [CommRing K] (v : Kˣ)

/-- Switching a tag is a sign. -/
theorem modelOp_switchTag (k : Label n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk [upward k] s) :
    modelOp v (tagWeb K k - (-1 : K) ^ (k.1 * (n - k.1)) • tagWebRight K k)
      (Finsupp.single s 1) = 0 := by
  obtain ⟨T, rest, hT, hrest, rfl⟩ := List.forall₂_cons_left_iff.1 hs
  rw [List.forall₂_nil_left_iff] at hrest
  subst hrest
  have hT' : T.card = k.1 := hT
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, modelOp_tagWeb v k hT',
    modelOp_tagWebRight v k hT', tag_pivot, card_compl, hT', Fintype.card_fin, smul_smul,
    ← mul_assoc, ← pow_add]
  simp

/-- A tag migrates from the outgoing strand of a merge to an incoming one. -/
theorem modelOp_tagMigration (k l : Label n) (h : k.1 + l.1 < n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk [upward k, upward l] s) :
    modelOp v (mergeWeb K k.1 l.1 * tagWebRight K (k.add l h) -
        whisk K [upward k] [] (tagWebRight K l) *
            layer K [] (.cup (downward (k.add l h).compl)) [upward k, downward l.compl] *
          whisk K [downward (k.add l h).compl] [downward l.compl]
              (mergeWeb K (n - (k.1 + l.1)) k.1) *
          layer K [downward (k.add l h).compl] (.cap (upward l.compl)) [])
      (Finsupp.single s 1) = 0 := by
  obtain ⟨T, s₁, hT, hs₁, rfl⟩ := List.forall₂_cons_left_iff.1 hs
  obtain ⟨U, s₂, hU, hs₂, rfl⟩ := List.forall₂_cons_left_iff.1 hs₁
  rw [List.forall₂_nil_left_iff] at hs₂
  subst hs₂
  have hT' : T.card = k.1 := hT
  have hU' : U.card = l.1 := hU
  have hk := k.2
  have hl := l.2
  set m := n - (k.1 + l.1) with hm
  have hmk : m + k.1 ≤ n := by omega
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, modelOp_mul, modelOp_mul, modelOp_mul,
    modelOp_mul,
    show ([T, U] : List (Finset (Fin n))) = strandState n k.1 T ++ strandState n l.1 U by
      rw [strandState_of_mem hk, strandState_of_mem hl]; rfl,
    modelOp_mergeWeb v h.le hT' hU', strandState_of_mem hk, strandState_of_mem hl]
  have hR : modelOp v (whisk K [upward k] [] (tagWebRight K l)) (Finsupp.single ([T] ++ [U]) 1) =
      tag v (bas Uᶜ) (pivot v (bas U)) • Finsupp.single [T, Uᶜ] 1 := by
    rw [show Finsupp.single ([T] ++ [U]) (1 : K) = embed K [T] [] (Finsupp.single [U] 1) by simp,
      modelOp_whisk v _ (l := [_]) (r := []) rfl rfl, modelOp_tagWebRight v _ hU', map_smul,
      embed_single]
    rfl
  rw [hR, map_smul, map_smul, map_smul,
    show [T, Uᶜ] = [] ++ [] ++ ([T, Uᶜ] : List (Finset (Fin n))) from rfl,
    modelOp_layer v (l := []) (r := [_, _]) _ rfl rfl]
  simp only [pieceOp, map_sum, map_smul, embed_single]
  have key : ∀ A ∈ (univ : Finset (Fin n)).powersetCard (k.add l h).compl.1,
      modelOp v (layer K [downward (k.add l h).compl] (.cap (upward l.compl)) [])
        (modelOp v (whisk K [downward (k.add l h).compl] [downward l.compl] (mergeWeb K m k.1))
          (Finsupp.single ([] ++ [A, A] ++ [T, Uᶜ]) 1)) =
      if Disjoint A T ∧ A ∪ T = Uᶜ then
        (signPow v (cross A T) * ((v ^ pivotExp Uᶜ : Kˣ) : K)) • Finsupp.single [A] 1
      else 0 := by
    intro A hA
    have hA' : A.card = m := (mem_powersetCard.1 hA).2
    rw [show Finsupp.single ([] ++ [A, A] ++ [T, Uᶜ]) (1 : K) =
        embed K [A] [Uᶜ] (Finsupp.single (strandState n m A ++ strandState n k.1 T) 1) by
      rw [strandState_of_mem ⟨by omega, by omega⟩, strandState_of_mem hk]; simp,
      modelOp_whisk v _ (l := [_]) (r := [_]) rfl rfl, modelOp_mergeWeb v hmk hA' hT', mulBas]
    by_cases hd : Disjoint A T
    swap
    · simp [hd]
    rw [if_pos hd, map_smul, map_smul, map_smul, toState_bas,
      strandState_of_mem ⟨by omega, by omega⟩, embed_single,
      show [A] ++ [A ∪ T] ++ [Uᶜ] = [A] ++ [A ∪ T, Uᶜ] ++ [] by simp,
      modelOp_layer v (l := [_]) (r := []) _ rfl rfl]
    by_cases hu : A ∪ T = Uᶜ
    · simp [pieceOp, capWeight, hu, hd]
    · simp [pieceOp, hu]
  have hm' : (k.add l h).compl.1 = m := rfl
  by_cases hd : Disjoint T U
  · have hTU : T ⊆ Uᶜ := fun c hc => mem_compl.2 (disjoint_left.1 hd hc)
    have hW : (T ∪ U).card = (k.add l h).1 := by
      rw [card_union_of_disjoint hd, hT', hU']; rfl
    rw [mulBas, if_pos hd, map_smul, map_smul, toState_bas,
      strandState_of_mem ⟨by omega, h⟩, modelOp_tagWebRight v _ hW, smul_sum]
    have hA : Uᶜ \ T = (T ∪ U)ᶜ := by ext c; simp; tauto
    rw [sum_eq_single (T ∪ U)ᶜ]
    · rw [key _ (mem_powersetCard.2 ⟨subset_univ _, by
          rw [card_compl, hW, Fintype.card_fin]; rfl⟩),
        if_pos (show Disjoint (T ∪ U)ᶜ T ∧ (T ∪ U)ᶜ ∪ T = Uᶜ from
          ⟨hA ▸ sdiff_disjoint, hA ▸ sdiff_union_of_subset hTU⟩)]
      simp only [cupWeight, if_neg (show ¬((-1 : ℤˣ) = 1) by decide), smul_smul, pivot_bas,
        map_smul, tag_bas_bas, compl_compl, if_true, smul_eq_mul]
      congr 1
      have hd' : Disjoint T U := hd
      have hc₁ : cross (T ∪ U)ᶜ (T ∪ U) = cross (T ∪ U)ᶜ T + cross (T ∪ U)ᶜ U :=
        cross_union_right _ hd'
      have hc₂ : cross Uᶜ U = cross T U + cross (T ∪ U)ᶜ U := by
        rw [← hA, ← cross_union_left disjoint_sdiff, union_sdiff_of_subset hTU]
      have hp : pivotExp U + pivotExp Uᶜ = 0 := by
        rw [← pivotExp_union disjoint_compl_right, union_compl, pivotExp_univ]
      have hp' : pivotExp (T ∪ U) + pivotExp (T ∪ U)ᶜ = 0 := by
        rw [← pivotExp_union disjoint_compl_right, union_compl, pivotExp_univ]
      rw [hc₁, hc₂, Nat.cast_add, Nat.cast_add, signPow_add, signPow_add,
        show -pivotExp (T ∪ U)ᶜ = pivotExp (T ∪ U) by omega]
      have e : ((v ^ pivotExp U : Kˣ) : K) * ((v ^ pivotExp Uᶜ : Kˣ) : K) = 1 := by
        rw [← Units.val_mul, ← zpow_add, hp, zpow_zero, Units.val_one]
      linear_combination (-(((v ^ pivotExp (T ∪ U) : Kˣ) : K) * signPow v (cross T U) *
        signPow v (cross (T ∪ U)ᶜ U) * signPow v (cross (T ∪ U)ᶜ T))) * e
    · intro A hA₁ hA₂
      rw [key A hA₁, if_neg, smul_zero, smul_zero]
      rintro ⟨hd₁, hu⟩
      apply hA₂
      rw [← hA, ← hu, union_sdiff_right, sdiff_eq_self_of_disjoint hd₁]
    · intro h'
      exact absurd (mem_powersetCard.2 ⟨subset_univ _, by
        rw [card_compl, hW, Fintype.card_fin]; rfl⟩) h'
  · rw [mulBas, if_neg hd, map_zero, map_zero, sum_eq_zero, smul_zero]
    intro A hA
    rw [key A hA, if_neg, smul_zero]
    rintro ⟨-, hu⟩
    refine hd (disjoint_left.2 fun c hc hcU => ?_)
    have hc' : c ∈ Uᶜ := hu ▸ mem_union_right A hc
    exact (mem_compl.1 hc') hcU

/-- A tag migrates across a vertex with strands of both orientations at the bottom. -/
theorem modelOp_tagMigration' (k l : Label n) (h : k.1 + l.1 < n) {s : List (Finset (Fin n))}
    (hs : List.Forall₂ stateOk [upward (k.add l h), downward k] s) :
    modelOp v (whisk K [] [downward k] (splitWeb K l.1 k.1) *
          layer K [upward l] (.cap (upward k)) [] * tagWeb K l -
        whisk K [] [downward k] (tagWeb K (k.add l h)) *
            layer K [] (.cup (downward l.compl)) [downward (k.add l h).compl, downward k] *
          whisk K [downward l.compl] [downward (k.add l h).compl, downward k]
              (splitWeb K k.1 (n - (k.1 + l.1))) *
          layer K [downward l.compl, upward k] (.cap (upward (k.add l h).compl)) [downward k] *
          layer K [downward l.compl] (.cap (upward k)) [])
      (Finsupp.single s 1) = 0 := by
  obtain ⟨W, s₁, hW, hs₁, rfl⟩ := List.forall₂_cons_left_iff.1 hs
  obtain ⟨A, s₂, hA, hs₂, rfl⟩ := List.forall₂_cons_left_iff.1 hs₁
  rw [List.forall₂_nil_left_iff] at hs₂
  subst hs₂
  have hW' : W.card = l.1 + k.1 := (show W.card = (k.add l h).1 from hW).trans (Nat.add_comm _ _)
  have hA' : A.card = k.1 := hA
  have hk := k.2
  have hl := l.2
  set m := n - (k.1 + l.1) with hm
  have hWc : Wᶜ.card = m := by rw [card_compl, hW', Fintype.card_fin]; omega
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  simp only [modelOp_mul]
  have hL : modelOp v (whisk K [] [downward k] (splitWeb K l.1 k.1)) (Finsupp.single [W, A] 1) =
      ∑ U ∈ W.powersetCard l.1,
        coord U (W \ U) (split v l.1 (bas W)) • Finsupp.single [U, W \ U, A] 1 := by
    rw [show Finsupp.single [W, A] (1 : K) =
        embed K [] [A] (Finsupp.single (strandState n (l.1 + k.1) W) 1) by
      rw [strandState_of_mem ⟨by omega, by omega⟩]; simp,
      modelOp_whisk v _ (l := []) (r := [_]) rfl rfl, modelOp_splitWeb v (by omega) hW',
      split_bas_eq_sum_coord v l.1 W, map_sum, map_sum]
    refine sum_congr rfl fun U hU => ?_
    rw [← split_bas_eq_sum_coord v l.1 W, map_smul, map_smul, pairState_bas,
      strandState_of_mem hl, strandState_of_mem hk, embed_single]
    rfl
  have hR : modelOp v (whisk K [] [downward k] (tagWeb K (k.add l h))) (Finsupp.single [W, A] 1) =
      tag v (bas W) (bas Wᶜ) • Finsupp.single [Wᶜ, A] 1 := by
    rw [show Finsupp.single [W, A] (1 : K) = embed K [] [A] (Finsupp.single [W] 1) by simp,
      modelOp_whisk v _ (l := []) (r := [_]) rfl rfl, modelOp_tagWeb v _ hW, map_smul,
      embed_single]
    rfl
  rw [hL, hR, map_smul, map_smul, map_smul, map_smul, map_sum, map_sum]
  simp only [map_smul]
  rw [show [Wᶜ, A] = [] ++ [] ++ ([Wᶜ, A] : List (Finset (Fin n))) from rfl,
    modelOp_layer v (l := []) (r := [_, _]) _ rfl rfl]
  simp only [pieceOp, map_sum, map_smul, embed_single]
  have keyL : ∀ U ∈ W.powersetCard l.1,
      modelOp v (tagWeb K l) (modelOp v (layer K [upward l] (.cap (upward k)) [])
          (Finsupp.single [U, W \ U, A] 1)) =
        if W \ U = A then (((v ^ pivotExp A : Kˣ) : K) * tag v (bas U) (bas Uᶜ)) •
          Finsupp.single [Uᶜ] 1 else 0 := by
    intro U hU
    rw [show [U, W \ U, A] = [U] ++ [W \ U, A] ++ ([] : List (Finset (Fin n))) by simp,
      modelOp_layer v (l := [_]) (r := []) _ rfl rfl]
    by_cases hu : W \ U = A
    · simp only [pieceOp, if_pos hu, capWeight, if_true, map_smul, embed_single, List.append_nil]
      rw [modelOp_tagWeb v l (mem_powersetCard.1 hU).2, smul_smul, hu]
    · simp [pieceOp, hu]
  have keyR : ∀ Y ∈ (univ : Finset (Fin n)).powersetCard l.compl.1,
      modelOp v (layer K [downward l.compl] (.cap (upward k)) [])
        (modelOp v (layer K [downward l.compl, upward k]
            (.cap (upward (k.add l h).compl)) [downward k])
          (modelOp v (whisk K [downward l.compl] [downward (k.add l h).compl, downward k]
              (splitWeb K k.1 m)) (Finsupp.single ([] ++ [Y, Y] ++ [Wᶜ, A]) 1))) =
      ∑ T ∈ Y.powersetCard k.1,
        if T = A ∧ Y \ T = Wᶜ then (coord T (Y \ T) (split v k.1 (bas Y)) *
          (((v ^ pivotExp Wᶜ : Kˣ) : K) * ((v ^ pivotExp A : Kˣ) : K))) •
            Finsupp.single [Y] 1 else 0 := by
    intro Y hY
    have hY' : Y.card = k.1 + m := by
      rw [(mem_powersetCard.1 hY).2]; show n - l.1 = _; omega
    rw [show Finsupp.single ([] ++ [Y, Y] ++ [Wᶜ, A]) (1 : K) =
        embed K [Y] [Wᶜ, A] (Finsupp.single (strandState n (k.1 + m) Y) 1) by
      rw [strandState_of_mem ⟨by omega, by omega⟩]; simp,
      modelOp_whisk v _ (l := [_]) (r := [_, _]) rfl rfl, modelOp_splitWeb v (by omega) hY',
      split_bas_eq_sum_coord v k.1 Y, map_sum, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [← split_bas_eq_sum_coord v k.1 Y]
    simp only [map_smul, pairState_bas, strandState_of_mem hk,
      strandState_of_mem (n := n) (a := m) ⟨by omega, by omega⟩, embed_single]
    rw [show [Y] ++ ([T] ++ [Y \ T]) ++ [Wᶜ, A] = [Y, T] ++ [Y \ T, Wᶜ] ++ [A] by simp,
      modelOp_layer v (l := [_, _]) (r := [_]) _ rfl rfl]
    by_cases hu : Y \ T = Wᶜ
    swap
    · simp [pieceOp, hu]
    simp only [pieceOp, if_pos hu, capWeight, if_true, map_smul, embed_single]
    rw [show [Y, T] ++ [] ++ [A] = [Y] ++ [T, A] ++ ([] : List (Finset (Fin n))) by simp,
      modelOp_layer v (l := [_]) (r := []) _ rfl rfl]
    by_cases hTA : T = A
    · simp [pieceOp, capWeight, hTA, show Y \ A = Wᶜ from hTA ▸ hu]
    · simp [pieceOp, hTA]
  rw [sum_congr rfl fun U hU => congrArg₂ (· • ·) rfl (keyL U hU),
    sum_congr rfl fun Y hY => congrArg₂ (· • ·) rfl (keyR Y hY)]
  by_cases hAW : A ⊆ W
  · have hd : Disjoint A Wᶜ := disjoint_compl_right.mono_left hAW
    have hY₀ : (A ∪ Wᶜ).card = n - l.1 := by
      rw [card_union_of_disjoint hd, hA', hWc]; omega
    have hYc : (A ∪ Wᶜ)ᶜ = W \ A := by ext c; simp; tauto
    rw [sum_eq_single (W \ A), sum_eq_single (A ∪ Wᶜ)]
    · rw [if_pos (Finset.sdiff_sdiff_eq_self hAW), sum_eq_single A]
      · rw [if_pos ⟨rfl, by rw [union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm]⟩, smul_smul,
          smul_smul, ← hYc, compl_compl, hYc, Finset.sdiff_sdiff_eq_self hAW,
          union_sdiff_left, sdiff_eq_self_of_disjoint hd.symm, smul_smul]
        congr 1
        have hmig := congrArg (fun z : Finset (Fin n) →₀ K => z A)
          (tag_migration v k.1 l.1 (W := W) (hW'.trans (Nat.add_comm _ _)) (bas (A ∪ Wᶜ)))
        simp only [tag_flip_bas, tag_bas, TensorProduct.map_smul_left,
          TensorProduct.map_smul_right, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
          pivot_apply, lid_map_lapply, rid_map_lapply, smul_eq_mul, hYc] at hmig
        simp only [cupWeight, if_neg (show ¬((-1 : ℤˣ) = 1) by decide), tag_bas_bas, if_true]
        rw [show (W \ A)ᶜ = A ∪ Wᶜ by rw [← hYc, compl_compl]]
        simp only [if_true]
        have e : ((v ^ (-pivotExp (A ∪ Wᶜ)) : Kˣ) : K) *
            (((v ^ pivotExp Wᶜ : Kˣ) : K) * ((v ^ pivotExp A : Kˣ) : K)) = 1 := by
          rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add, pivotExp_union hd,
            show -(pivotExp A + pivotExp Wᶜ) + (pivotExp Wᶜ + pivotExp A) = 0 by ring, zpow_zero,
            Units.val_one]
        linear_combination hmig -
          (signPow v (cross W Wᶜ) * coord A Wᶜ (split v k.1 (bas (A ∪ Wᶜ)))) * e
      · intro T _ hT
        rw [if_neg fun h' => hT h'.1]
      · intro h'
        exact absurd (mem_powersetCard.2 ⟨subset_union_left, hA'⟩) h'
    · intro Y _ hY
      rw [sum_eq_zero, smul_zero]
      intro T hT
      rw [if_neg]
      rintro ⟨rfl, hu⟩
      exact hY (by rw [← hu, union_sdiff_of_subset (mem_powersetCard.1 hT).1])
    · intro h'
      exact absurd (mem_powersetCard.2 ⟨subset_univ _, hY₀⟩) h'
    · intro U hU hU'
      rw [if_neg, smul_zero]
      rintro rfl
      exact hU' (Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 hU).1).symm
    · intro h'
      exact absurd (mem_powersetCard.2 ⟨sdiff_subset, by
        rw [card_sdiff_of_subset hAW, hW', hA']; omega⟩) h'
  · rw [sum_eq_zero, sum_eq_zero, smul_zero]
    · intro Y _
      rw [sum_eq_zero, smul_zero]
      intro T _
      rw [if_neg]
      rintro ⟨rfl, hu⟩
      refine hAW fun c hc => by_contra fun hc' => ?_
      have hc'' : c ∈ Y \ T := hu ▸ mem_compl.2 hc'
      exact (mem_sdiff.1 hc'').2 hc
    · intro U _
      rw [if_neg, smul_zero]
      exact fun h' => hAW (h' ▸ sdiff_subset)

end Skein.CKM

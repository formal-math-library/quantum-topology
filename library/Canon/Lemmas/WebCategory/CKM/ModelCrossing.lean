/-
The crossing of strands labelled one in the exterior algebra model.
-/
import Canon.Lemmas.Hecke.TensorRep
import Canon.Lemmas.WebCategory.CKM.ModelSymmetry
import Canon.Lemmas.WebCategory.CKM.ModelWebs
import Canon.Lemmas.WebCategory.CKM.Rungs

/-!
# The crossing in the model

A state of `m` strands labelled one is a word of length `m` in `n` letters.  On these words the
split after the merge of two adjacent strands is `v - v⁻¹ T`, where `T` is the exchange operator
of the representation of the Hecke algebra with parameter `v²` on tensor space.

* `Skein.CKM.wordStates`: combinations of words as combinations of states.
* `Skein.CKM.modelOp_mergeSplit_pair`: the split after the merge on two letters.
* `Skein.CKM.modelOp_mergeSplit_at`: the split after the merge at two adjacent positions.
-/

universe u

open Finset PresentedBicategory QuantumGroup QuantumGroup.ExteriorWebs TensorProduct
open Skein.PlanarWebSignature HeckeAlgebraB

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [CommRing K] {m : ℕ}

/-- The state of a word of letters. -/
def wordState (f : Fin m → Fin n) : List (Finset (Fin n)) :=
  List.ofFn fun i => {f i}

variable (K) in
/-- Combinations of words as combinations of states. -/
noncomputable def wordStates :
    ((Fin m → Fin n) →₀ K) →ₗ[K] (List (Finset (Fin n)) →₀ K) :=
  Finsupp.lmapDomain K K wordState

/-- A word as a state. -/
@[simp] theorem wordStates_bas (f : Fin m → Fin n) :
    wordStates K (TensorRep.bas f) = Finsupp.single (wordState f) 1 := by
  rw [wordStates, TensorRep.bas, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Different words have different states. -/
theorem wordState_injective : Function.Injective (wordState (m := m) (n := n)) := by
  intro f g h
  funext i
  exact singleton_injective (congrFun (List.ofFn_injective h) i)

/-- Combinations of words are determined by their states. -/
theorem wordStates_injective : Function.Injective (wordStates K (m := m) (n := n)) :=
  Finsupp.mapDomain_injective wordState_injective

variable (v : Kˣ)

/-- The state of a word is a state of strands labelled one. -/
theorem wordState_mem (hn : 1 < n) (f : Fin m → Fin n) :
    wordState f ∈ (model n v).states (ones hn m) := by
  change List.Forall₂ stateOk _ _
  rw [List.forall₂_iff_get]
  refine ⟨by simp [wordState], fun i h₁ h₂ => ?_⟩
  simp [wordState, stateOk, upward]

/-- A merge of two different letters. -/
theorem mulBas_singleton {a b : Fin n} (h : a ≠ b) :
    mulBas v {a} {b} = signPow v (cross {a} {b}) • bas ({a} ∪ {b}) := by
  ext A
  rw [mulBas_apply, Finsupp.smul_apply, bas_apply]
  rw [smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hA : ({a} ∪ {b} : Finset (Fin n)) = A 
  · rw [if_pos ⟨disjoint_singleton.2 h, hA⟩, if_pos hA]
  · rw [if_neg fun e => hA e.2, if_neg hA]

/-- The split after the merge of two strands labelled one, on two letters. -/
theorem modelOp_mergeSplit_pair (hn : 1 < n) (a b : Fin n) :
    modelOp v (mergeSplit n K) (Finsupp.single [{a}, {b}] 1) =
      if a = b then 0 else
        (if a < b then (v : K) else ((v⁻¹ : Kˣ) : K)) • Finsupp.single [{a}, {b}] 1 -
          Finsupp.single [{b}, {a}] 1 := by
  have hs : ∀ x y : Fin n, strandState n 1 {x} ++ strandState n 1 {y} = [{x}, {y}] := fun x y => by
    simp [strandState_of_mem (show 0 < 1 ∧ 1 < n from ⟨one_pos, hn⟩)]
  rw [mergeSplit, modelOp_mul, ← hs a b,
    modelOp_mergeWeb v (by omega) (card_singleton a) (card_singleton b)]
  split_ifs with hab hlt
  · subst hab
    have h0 : mulBas v ({a} : Finset (Fin n)) {a} = 0 := by
      ext A
      simp [mulBas_apply]
    simp [h0]
  all_goals
    have hne : ({a} : Finset (Fin n)) ≠ {b} := fun h => hab (singleton_injective h)
    have hcard : ({a} ∪ {b} : Finset (Fin n)).card = 1 + 1 := by
      rw [card_union_of_disjoint (disjoint_singleton.2 hab), card_singleton, card_singleton]
    have hp : ({a} ∪ {b} : Finset (Fin n)).powersetCard 1 = {{a}, {b}} := by
      ext A
      simp only [powersetCard_one, mem_map, mem_union, mem_singleton, mem_insert,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨x, hx | hx, rfl⟩ <;> simp [hx]
      · rintro (rfl | rfl) <;> simp
    have h1 : ({a} ∪ {b} : Finset (Fin n)) \ {a} = {b} :=
      union_sdiff_cancel_left (disjoint_singleton.2 hab)
    have h2 : ({a} ∪ {b} : Finset (Fin n)) \ {b} = {a} :=
      union_sdiff_cancel_right (disjoint_singleton.2 hab)
    have c1 := coord_split_union v (disjoint_singleton.2 hab)
    have c2 := coord_split_union v (disjoint_singleton.2 (Ne.symm hab))
    rw [union_comm {b} {a}] at c2
    simp only [card_singleton] at c1 c2
    rw [mulBas_singleton v hab, map_smul, toState_bas, map_smul,
      modelOp_splitWeb v (by omega) hcard, split_bas_eq_sum_coord, hp, sum_pair hne, h1, h2, c1,
      c2, map_add, map_smul, map_smul, pairState_bas, pairState_bas]
    simp only [smul_add, smul_smul]
    rw [hs, hs, cross_singleton, cross_singleton]
  · rw [if_pos hlt, if_neg hlt.not_gt]
    simp [signPow]
    module
  · have hlt' : b < a := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hab)
    rw [if_neg hlt, if_pos hlt']
    simp [signPow]
    module

/-- A word cut at two adjacent positions. -/
theorem wordState_eq_take_drop (f : Fin m → Fin n) (i : Fin (m - 1)) :
    wordState f = (wordState f).take i ++
      [{f (TensorRep.posL i)}, {f (TensorRep.posR i)}] ++ (wordState f).drop (i + 2) := by
  have h : (i : ℕ) + 1 < m := by omega
  conv_lhs => rw [← List.take_append_drop i (wordState f)]
  rw [List.drop_eq_getElem_cons (by simp [wordState]; omega),
    List.drop_eq_getElem_cons (by simp [wordState]; omega)]
  simp [wordState, TensorRep.posL, TensorRep.posR, List.append_assoc]

/-- Words that agree away from two adjacent positions have the same ends there. -/
theorem wordState_ends (f : Fin m → Fin n) (i : Fin (m - 1)) :
    (wordState (f ∘ Equiv.swap (TensorRep.posL i) (TensorRep.posR i))).take i =
        (wordState f).take i ∧
      (wordState (f ∘ Equiv.swap (TensorRep.posL i) (TensorRep.posR i))).drop (i + 2) =
        (wordState f).drop (i + 2) := by
  constructor <;> refine List.ext_getElem (by simp [wordState]) fun j h₁ h₂ => ?_ <;>
    simp only [wordState, List.length_take, List.length_drop, List.length_ofFn] at h₁ <;>
    simp only [wordState, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
      Function.comp_apply] <;>
    rw [Equiv.swap_apply_of_ne_of_ne] <;>
    simp only [TensorRep.posL, TensorRep.posR, ne_eq, Fin.mk.injEq] <;> omega

/-- The split after the merge at two adjacent positions is `v - v⁻¹ T` on words. -/
theorem modelOp_mergeSplit_at (hn : 1 < n) (i : Fin (m - 1)) (w : (Fin m → Fin n) →₀ K) :
    modelOp v (whisk K (ones hn i) (ones hn (m - (i + 2))) (mergeSplit n K)) (wordStates K w) =
      wordStates K ((v : K) • w - ((v⁻¹ : Kˣ) : K) •
        TensorRep.op ((v : K) ^ 2) (v : K) (fun _ => (v : K) ^ 2)
          (TensorRep.posL i) (TensorRep.posR i) w) := by
  suffices h : modelOp v (whisk K (ones hn i) (ones hn (m - (i + 2))) (mergeSplit n K)) ∘ₗ
      wordStates K =
      wordStates K ∘ₗ ((v : K) • LinearMap.id - ((v⁻¹ : Kˣ) : K) •
        TensorRep.op ((v : K) ^ 2) (v : K) (fun _ => (v : K) ^ 2)
          (TensorRep.posL i) (TensorRep.posR i)) from LinearMap.congr_fun h w
  refine TensorRep.hom_ext_bas fun f => ?_
  simp only [LinearMap.comp_apply, wordStates_bas, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, TensorRep.op_bas, map_sub, map_add, map_smul]
  have hl : ((wordState f).take i).length = (ones hn (i : ℕ)).length := by
    simp [wordState]; omega
  have hr : ((wordState f).drop (i + 2)).length = (ones hn (m - (i + 2))).length := by
    simp [wordState]
  obtain ⟨e1, e2⟩ := wordState_ends f i
  have hg : wordState (f ∘ Equiv.swap (TensorRep.posL i) (TensorRep.posR i)) =
      (wordState f).take i ++ [{f (TensorRep.posR i)}, {f (TensorRep.posL i)}] ++
        (wordState f).drop (i + 2) := by
    conv_lhs => rw [wordState_eq_take_drop _ i, e1, e2]
    simp
  rw [hg, wordState_eq_take_drop f i, ← wordState_eq_take_drop f i]
  conv_lhs => rw [wordState_eq_take_drop f i, ← embed_single, modelOp_whisk v _ hl hr,
    modelOp_mergeSplit_pair v hn]
  rcases lt_trichotomy (f (TensorRep.posL i)) (f (TensorRep.posR i)) with h | h | h
  · rw [if_neg h.ne, if_pos h, TensorRep.alpha_of_lt _ _ h, TensorRep.beta_of_lt _ h,
      map_sub, map_smul, embed_single, embed_single, ← wordState_eq_take_drop f i]
    simp
  · rw [if_pos h, map_zero, h, TensorRep.alpha_self, TensorRep.beta_self, zero_smul, add_zero,
      smul_smul, ← sub_smul]
    rw [show (v : K) - ((v⁻¹ : Kˣ) : K) * (v : K) ^ 2 = 0 by
      rw [pow_two, ← mul_assoc, Units.inv_mul, one_mul, sub_self], zero_smul]
  · rw [if_neg h.ne', if_neg h.not_gt, TensorRep.alpha_of_gt _ _ h, TensorRep.beta_of_gt _ h,
      map_sub, map_smul, embed_single, embed_single, ← wordState_eq_take_drop f i]
    simp only [smul_add, smul_smul, Units.inv_mul, one_smul, mul_sub, mul_one]
    rw [show ((v⁻¹ : Kˣ) : K) * (v : K) ^ 2 = (v : K) by
      rw [pow_two, ← mul_assoc, Units.inv_mul, one_mul]]
    module

end Skein.CKM

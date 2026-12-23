/-
The effect of reversing the order of the letters on the quantum exterior algebra.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Duality
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Rung
import Mathlib.Data.Finset.Image
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Reversing the order of the letters

A relabelling `σ` of the letters which reverses their order exchanges the two factors of the
merge and of the split, hence also the two rungs, negates the exponent of the pivot and exchanges
the two arguments of the tag.  A relation between merges, splits, rungs, tags and pivots
therefore holds with left and right exchanged as soon as it holds for every wedge.

* `QuantumGroup.ExteriorWebs.relabel`: the relabelling of wedges.
* `QuantumGroup.ExteriorWebs.mul_relabel`, `QuantumGroup.ExteriorWebs.split_relabel`,
  `QuantumGroup.ExteriorWebs.rungE_relabel`, `QuantumGroup.ExteriorWebs.rungF_relabel`,
  `QuantumGroup.ExteriorWebs.pivotExp_map`, `QuantumGroup.ExteriorWebs.tag_relabel`: its effect.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ) (σ : I ≃ I)

/-- The relabelling of wedges along a bijection of the letters. -/
noncomputable def relabel : (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) :=
  Finsupp.lmapDomain R R fun S => S.map σ.toEmbedding

omit [LinearOrder I] in
/-- The relabelling of a wedge. -/
@[simp] theorem relabel_bas (S : Finset I) :
    relabel σ (bas S : Finset I →₀ R) = bas (S.map σ.toEmbedding) := by
  simp [relabel, bas]

variable {σ}

/-- A reversal of the order reverses crossings. -/
theorem cross_map (hσ : StrictAnti σ) (S T : Finset I) :
    cross (S.map σ.toEmbedding) (T.map σ.toEmbedding) = cross T S := by
  rw [cross, cross]
  refine card_nbij' (fun p => (σ.symm p.2, σ.symm p.1)) (fun p => (σ p.2, σ p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [coe_filter, mem_product, mem_map_equiv, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    rw [← hσ.lt_iff_gt, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hp.2
  · intro p hp
    simp only [coe_filter, mem_product, mem_map_equiv, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨by simpa using ⟨hp.1.2, hp.1.1⟩, hσ hp.2⟩
  · intro p _; simp
  · intro p _; simp

/-- Reversal exchanges the two factors of the merge. -/
theorem mul_relabel (hσ : StrictAnti σ) (S T : Finset I) :
    mul v (relabel σ (bas S) ⊗ₜ[R] relabel σ (bas T)) = relabel σ (mul v (bas T ⊗ₜ[R] bas S)) := by
  rw [relabel_bas, relabel_bas, mul_bas, mul_bas, mulBas, mulBas]
  by_cases h : Disjoint T S
  · rw [if_pos h, if_pos ((disjoint_map _).2 h.symm), map_smul, relabel_bas, cross_map hσ,
      ← map_union, union_comm]
  · rw [if_neg h, if_neg (fun h' => h ((disjoint_map _).1 h').symm), map_zero]

/-- Reversal exchanges the two factors of the split. -/
theorem split_relabel (hσ : StrictAnti σ) {k l : ℕ} {S : Finset I} (h : k + l = S.card) :
    split v l (relabel σ (bas S)) = TensorProduct.map (relabel σ) (relabel σ)
      (TensorProduct.comm R (Finset I →₀ R) (Finset I →₀ R) (split v k (bas S))) := by
  rw [relabel_bas, split_bas, split_bas, splitBas, splitBas, map_smul, map_smul, map_sum, map_sum,
    card_map, show S.card - l = k by omega, show S.card - k = l by omega, mul_comm l k]
  congr 1
  symm
  refine sum_nbij' (fun T => (S \ T).map σ.toEmbedding)
    (fun U => S \ U.map σ.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hT, hc⟩ := mem_powersetCard.1 hT
    rw [mem_powersetCard, card_map, card_sdiff_of_subset hT, hc]
    exact ⟨map_subset_map.2 sdiff_subset, by omega⟩
  · intro U hU
    obtain ⟨hU, hc⟩ := mem_powersetCard.1 hU
    have hU' : U.map σ.symm.toEmbedding ⊆ S := fun x hx => by
      simpa using hU (mem_map_equiv.1 hx)
    rw [mem_powersetCard, card_sdiff_of_subset hU', card_map, hc]
    exact ⟨sdiff_subset, by omega⟩
  · intro T hT
    obtain ⟨hT, -⟩ := mem_powersetCard.1 hT
    simp [Finset.map_map, Finset.sdiff_sdiff_eq_self hT]
  · intro U hU
    obtain ⟨hU, -⟩ := mem_powersetCard.1 hU
    have hU' : U.map σ.symm.toEmbedding ⊆ S := fun x hx => by
      simpa using hU (mem_map_equiv.1 hx)
    simp [Finset.sdiff_sdiff_eq_self hU', Finset.map_map]
  · intro T hT
    obtain ⟨hT, -⟩ := mem_powersetCard.1 hT
    rw [map_smul, map_smul, TensorProduct.comm_tmul, TensorProduct.map_tmul, relabel_bas,
      relabel_bas, ← Finset.map_sdiff, Finset.sdiff_sdiff_eq_self hT, cross_map hσ]

/-- Reversal turns the rung from the second factor into the rung from the first. -/
theorem rungE_relabel (hσ : StrictAnti σ) (r : ℕ) (S T : Finset I) :
    rungE v r (relabel σ (bas S) ⊗ₜ[R] relabel σ (bas T)) =
      TensorProduct.map (relabel σ) (relabel σ)
        (TensorProduct.comm R (Finset I →₀ R) (Finset I →₀ R)
          (rungF v r (bas T ⊗ₜ[R] bas S))) := by
  rw [relabel_bas, relabel_bas, rungE_bas, rungF_bas, map_sum, map_sum, card_map,
    ← Finset.map_sdiff, powersetCard_map, sum_map]
  refine sum_congr rfl fun K _ => ?_
  rw [map_smul, map_smul, TensorProduct.comm_tmul, TensorProduct.map_tmul, relabel_bas,
    relabel_bas]
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, ← map_union, ← Finset.map_sdiff,
    cross_map hσ, union_comm K S]

/-- Reversal turns the rung from the first factor into the rung from the second. -/
theorem rungF_relabel (hσ : StrictAnti σ) (r : ℕ) (S T : Finset I) :
    rungF v r (relabel σ (bas S) ⊗ₜ[R] relabel σ (bas T)) =
      TensorProduct.map (relabel σ) (relabel σ)
        (TensorProduct.comm R (Finset I →₀ R) (Finset I →₀ R)
          (rungE v r (bas T ⊗ₜ[R] bas S))) := by
  rw [relabel_bas, relabel_bas, rungE_bas, rungF_bas, map_sum, map_sum, card_map,
    ← Finset.map_sdiff, powersetCard_map, sum_map]
  refine sum_congr rfl fun K _ => ?_
  rw [map_smul, map_smul, TensorProduct.comm_tmul, TensorProduct.map_tmul, relabel_bas,
    relabel_bas]
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, ← map_union, ← Finset.map_sdiff,
    cross_map hσ, union_comm K T]

variable [Fintype I]

omit [LinearOrder I] in
/-- Relabelling commutes with complements. -/
theorem compl_map_equiv [DecidableEq I] (S : Finset I) :
    (S.map σ.toEmbedding)ᶜ = Sᶜ.map σ.toEmbedding := by
  ext x
  simp [mem_map_equiv]

/-- Reversal negates the exponent of the pivot. -/
theorem pivotExp_map (hσ : StrictAnti σ) (S : Finset I) :
    pivotExp (S.map σ.toEmbedding) = -pivotExp S := by
  rw [pivotExp, pivotExp, compl_map_equiv, cross_map hσ, cross_map hσ, neg_sub]

/-- Reversal exchanges the two arguments of the tag. -/
theorem tag_relabel (hσ : StrictAnti σ) (S T : Finset I) :
    tag v (relabel σ (bas S)) (relabel σ (bas T)) = tag v (bas T) (bas S) := by
  rw [relabel_bas, relabel_bas, tag_bas_bas, tag_bas_bas, compl_map_equiv, cross_map hσ]
  simp only [map_inj]
  by_cases h : T = Sᶜ
  · subst h
    rw [if_pos rfl, if_pos (compl_compl S).symm, compl_compl]
  · rw [if_neg h, if_neg fun h' => h (by rw [h', compl_compl])]

end QuantumGroup.ExteriorWebs

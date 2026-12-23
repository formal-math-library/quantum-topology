/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.LongestWord

/-!
# The positive roots of a parabolic subgroup

The roots of a longest word with letters in `X` are the positive real roots supported on `X`,
each once.  So the sum `corootSum` over them is `α_i (2 ρ_X^∨)`, with no word involved.

## Main statements

* `QuantumGroup.CartanDatum.IsLongestWordIn.range_wordRoot`.
* `QuantumGroup.CartanDatum.IsLongestWordIn.corootSum_eq_sum_positiveRoots`.
* `QuantumGroup.CartanDatum.isLongestWordIn_of_forall_nonpos`: a criterion for longest words.
-/

namespace QuantumGroup.CartanDatum

open Finsupp

variable {I : Type*} {C : CartanDatum I} {X : Set I} {w : List I}

/-- **The roots of a longest word in `X` are the positive real roots supported on `X`.** -/
theorem IsLongestWordIn.range_wordRoot (hw : C.IsLongestWordIn X w) :
    Set.range (C.wordRoot w) =
      {β | 0 ≤ β ∧ (∀ i ∉ X, β i = 0) ∧ ∃ u i, C.wordProd u (single i 1) = β} := by
  refine Set.eq_of_subset_of_subset ?_ ?_
  · rintro _ ⟨r, rfl⟩
    refine ⟨IsReducedWord.wordRoot_nonneg C hw.2.1 r, fun j hj => ?_, w.take r, w.get r, rfl⟩
    rw [wordRoot, C.wordProd_apply_of_not_mem fun hm => hj (hw.1 j (List.mem_of_mem_take hm))]
    exact single_eq_of_ne' fun h => hj (h ▸ hw.1 _ (List.get_mem w r))
  · rintro _ ⟨h0, hX, u, i, rfl⟩
    exact exists_wordRoot_eq_of_reverse_nonpos w u i h0 (hw.reverse.wordProd_nonpos h0 hX)

/-- **`corootSum` of a longest word in `X` is the sum over the positive roots of `X`.** -/
theorem IsLongestWordIn.corootSum_eq_sum_positiveRoots [Fintype I] (hw : C.IsLongestWordIn X w)
    (P : Finset (I →₀ ℤ)) (hP : ∀ β, β ∈ P ↔
      0 ≤ β ∧ (∀ i ∉ X, β i = 0) ∧ ∃ u i, C.wordProd u (single i 1) = β) (i : I) :
    C.corootSum w i = ∑ β ∈ P, C.corootPairing (⇑β) (C.simpleRoot i) := by
  classical
  have hP' : P = Finset.univ.image (C.wordRoot w) := Finset.ext fun β => by
    rw [hP, Finset.mem_image]
    simpa using (Set.ext_iff.1 hw.range_wordRoot β).symm
  rw [hP', corootSum, Finset.sum_image fun _ _ _ _ h =>
    IsReducedWord.wordRoot_injective C hw.2.1 h]

/-- A longest word in `X` has as many letters as `X` has positive roots. -/
theorem IsLongestWordIn.length_eq_card_positiveRoots (hw : C.IsLongestWordIn X w)
    (P : Finset (I →₀ ℤ)) (hP : ∀ β, β ∈ P ↔
      0 ≤ β ∧ (∀ i ∉ X, β i = 0) ∧ ∃ u i, C.wordProd u (single i 1) = β) :
    w.length = P.card := by
  classical
  have hP' : P = Finset.univ.image (C.wordRoot w) := Finset.ext fun β => by
    rw [hP, Finset.mem_image]
    simpa using (Set.ext_iff.1 hw.range_wordRoot β).symm
  rw [hP', Finset.card_image_of_injective _ fun a b h =>
    IsReducedWord.wordRoot_injective C hw.2.1 h, Finset.card_fin]

/-- A reduced word with letters in `X` whose reverse makes the simple roots of `X` negative is a
longest word in `X`. -/
theorem isLongestWordIn_of_forall_nonpos (hwX : ∀ i ∈ w, i ∈ X) (hw : C.IsReducedWord w)
    (hneg : ∀ j ∈ X, C.wordProd w.reverse (single j 1) ≤ 0) : C.IsLongestWordIn X w := by
  classical
  refine ⟨hwX, hw, fun v hvX hv => ?_⟩
  have hsub : ∀ r, ∃ r', C.wordRoot w r' = C.wordRoot v r := fun r => by
    refine exists_wordRoot_eq_of_reverse_nonpos w (v.take r) (v.get r)
      (IsReducedWord.wordRoot_nonneg C hv r) ?_
    have hsupp : ∀ i ∉ X, C.wordRoot v r i = 0 := fun i hi => by
      rw [wordRoot, C.wordProd_apply_of_not_mem fun hm => hi (hvX i (List.mem_of_mem_take hm))]
      exact single_eq_of_ne' fun h => hi (h ▸ hvX _ (List.get_mem v r))
    change C.wordProd w.reverse (C.wordRoot v r) ≤ 0
    rw [← Finsupp.sum_single (C.wordRoot v r), Finsupp.sum, map_sum]
    refine Finset.sum_nonpos fun j hj => ?_
    have hjX : j ∈ X := by_contra fun h => Finsupp.mem_support_iff.mp hj (hsupp j h)
    rw [← smul_single_one, map_zsmul]
    exact Finsupp.le_def.mpr fun l => mul_nonpos_of_nonneg_of_nonpos
      (Finsupp.le_def.mp (IsReducedWord.wordRoot_nonneg C hv r) j)
      (Finsupp.le_def.mp (hneg j hjX) l)
  choose f hf using hsub
  have hinj : Function.Injective f := fun a b h =>
    IsReducedWord.wordRoot_injective C hv (by rw [← hf a, ← hf b, h])
  simpa using Fintype.card_le_of_injective f hinj

end QuantumGroup.CartanDatum

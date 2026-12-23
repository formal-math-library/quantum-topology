/-
The square switch relations of the quantum exterior algebra.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Action
import Canon.Lemmas.QuantumGroup.SquareSwitch
import Mathlib.Data.Finset.Max

/-!
# Rungs and the square switch on the quantum exterior algebra

On the tensor square of the quantum exterior algebra a rung of thickness `r` moves `r` letters
from one factor to the other: `rungE v r` splits `r` letters off the second factor and merges
them to the first, `rungF v r` does the opposite.

* `QuantumGroup.ExteriorWebs.sum_sign_mul_zpow`: a signed balanced sum is a quantum integer.
* `QuantumGroup.ExteriorWebs.isDividedPair_rung`: the rungs behave like divided powers of the
  generators of quantum `sl₂`, the weight of `x_S ⊗ x_T` being `S.card - T.card`.
* `QuantumGroup.ExteriorWebs.rungE_rungF`, `QuantumGroup.ExteriorWebs.rungF_rungE`: the square
  switch relations, when no quantum integer `[j + 1]` is a zero divisor.
* `QuantumGroup.ExteriorWebs.rungF_comp_rungF`, `QuantumGroup.ExteriorWebs.rungE_comp_rungE`:
  square removal.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ)

/-- Weighting each letter `j` of a finite set by its sign times `v` to the power (signs below
`j`) minus (signs above `j`) gives the quantum integer of the sum of the signs. -/
theorem sum_sign_mul_zpow (σ : I → ℤ) (U : Finset I) (hσ : ∀ j ∈ U, σ j = 1 ∨ σ j = -1) :
    ∑ j ∈ U, (σ j : R) * ((v ^ ((∑ i ∈ U with i < j, σ i) - ∑ i ∈ U with j < i, σ i) : Rˣ) : R) =
      qInt v (∑ j ∈ U, σ j) := by
  induction U using Finset.induction_on_max with
  | empty => simp
  | insert a U hlt ih =>
    have ha : a ∉ U := fun h => lt_irrefl a (hlt a h)
    have h1 : ({i ∈ insert a U | i < a}) = U := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem hlt]
    have h2 : ({i ∈ insert a U | a < i}) = ∅ := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_false_of_mem fun i hi => (hlt i hi).not_gt]
    have h3 : ∀ j ∈ U, ({i ∈ insert a U | i < j}) = {i ∈ U | i < j} := fun j hj => by
      rw [filter_insert, if_neg (hlt j hj).not_gt]
    have h4 : ∀ j ∈ U, (∑ i ∈ insert a U with j < i, σ i) = σ a + ∑ i ∈ U with j < i, σ i :=
      fun j hj => by
        rw [filter_insert, if_pos (hlt j hj), sum_insert (fun h => ha (mem_filter.1 h).1)]
    rw [sum_insert ha, sum_insert ha, h1, h2, sum_empty, sub_zero,
      sum_congr rfl fun j hj => show (σ j : R) * _ = ((v ^ (-σ a) : Rˣ) : R) * ((σ j : R) *
        ((v ^ ((∑ i ∈ U with i < j, σ i) - ∑ i ∈ U with j < i, σ i) : Rˣ) : R)) by
          rw [h3 j hj, h4 j hj, mul_left_comm, val_zpow_mul_val_zpow v]; ring,
      ← mul_sum, ih fun j hj => hσ j (mem_insert_of_mem hj), add_comm (σ a)]
    rcases hσ a (mem_insert_self a U) with h | h <;> rw [h]
    · rw [qInt_add_one', val_zpow_neg_one', Int.cast_one, one_mul, add_comm]
    · rw [← sub_eq_add_neg, qInt_sub_one', neg_neg, zpow_one, Int.cast_neg, Int.cast_one,
        neg_one_mul]
      ring

/-- A signed power times a sign is a power of `v`. -/
theorem neg_one_pow_mul_signPow {m : ℕ} {a : ℤ} (h : Even (a - (m : ℤ))) :
    (-1 : R) ^ m * signPow v a = ((v ^ a : Rˣ) : R) := by
  obtain ⟨t, ht⟩ := h
  have hu : (-1 : Rˣ) ^ m * (-v) ^ a = v ^ a := by
    rw [show -v = -1 * v by simp, mul_zpow, ← mul_assoc, ← zpow_natCast (-1 : Rˣ), ← zpow_add,
      show (m : ℤ) + a = 2 * ((m : ℤ) + t) by omega, zpow_mul]
    simp
  simpa [signPow] using congrArg (Units.val : Rˣ → R) hu

/-- The balanced sum over the letters of a set is the quantum integer of its size. -/
theorem sum_zpow_cross_singleton (U : Finset I) :
    ∑ j ∈ U, ((v ^ ((cross U {j} : ℤ) - cross {j} U) : Rˣ) : R) = qInt v (U.card : ℤ) := by
  have h := sum_sign_mul_zpow v (fun _ => 1) U fun _ _ => Or.inl rfl
  simpa [cross_singleton_right, cross_singleton_left] using h

/-- The balanced sum over the letters of a set, read downwards. -/
theorem sum_zpow_cross_singleton' (U : Finset I) :
    ∑ j ∈ U, ((v ^ ((cross {j} U : ℤ) - cross U {j}) : Rˣ) : R) = qInt v (U.card : ℤ) := by
  rw [← qInt_inv v, ← sum_zpow_cross_singleton v⁻¹ U]
  refine sum_congr rfl fun j _ => ?_
  rw [inv_zpow', neg_sub]

/-- The balanced sum over two disjoint sets of letters, one counted negatively, is the quantum
integer of the difference of the sizes. -/
theorem sum_zpow_cross_sub {A B : Finset I} (h : Disjoint A B) :
    (∑ j ∈ A, ((v ^ (((cross A {j} : ℤ) - cross {j} A) - ((cross B {j} : ℤ) - cross {j} B))
          : Rˣ) : R)) -
        ∑ j ∈ B, ((v ^ (((cross A {j} : ℤ) - cross {j} A) - ((cross B {j} : ℤ) - cross {j} B))
          : Rˣ) : R) =
      qInt v ((A.card : ℤ) - B.card) := by
  have hs := sum_sign_mul_zpow v (fun i => if i ∈ A then 1 else -1) (A ∪ B) fun j _ => by
    by_cases hj : j ∈ A <;> simp [hj]
  have e : ∀ (p : I → Prop) [DecidablePred p],
      (∑ i ∈ A ∪ B with p i, if i ∈ A then (1 : ℤ) else -1) =
        (({i ∈ A | p i} : Finset _).card : ℤ) - ({i ∈ B | p i} : Finset _).card := by
    intro p _
    rw [filter_union, sum_union (disjoint_filter_filter h),
      sum_congr rfl fun i hi => if_pos (mem_filter.1 hi).1,
      sum_congr rfl fun i hi => if_neg (disjoint_right.1 h (mem_filter.1 hi).1)]
    simp [sub_eq_add_neg]
  have e' : (∑ i ∈ A ∪ B, if i ∈ A then (1 : ℤ) else -1) = (A.card : ℤ) - B.card := by
    rw [sum_union h, sum_congr rfl fun i hi => if_pos hi,
      sum_congr rfl fun i hi => if_neg (disjoint_right.1 h hi)]
    simp [sub_eq_add_neg]
  rw [e', sum_union h] at hs
  rw [← hs, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [e, e, if_pos hj, Int.cast_one, one_mul, cross_singleton_right, cross_singleton_right,
      cross_singleton_left, cross_singleton_left, sub_sub_sub_comm]
  · refine sum_congr rfl fun j hj => ?_
    rw [e, e, if_neg (disjoint_right.1 h hj), Int.cast_neg, Int.cast_one, neg_one_mul,
      cross_singleton_right, cross_singleton_right, cross_singleton_left, cross_singleton_left,
      sub_sub_sub_comm]

/-- The split with second output of size `r`, in every degree at once. -/
noncomputable def splitTail (r : ℕ) :
    (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  Finsupp.linearCombination R fun S => if r ≤ S.card then splitBas v (S.card - r) S else 0

/-- On a wedge with at least `r` letters `splitTail v r` is `split v (S.card - r)`. -/
theorem splitTail_bas {r : ℕ} {S : Finset I} (h : r ≤ S.card) :
    splitTail v r (bas S) = split v (S.card - r) (bas S) := by
  rw [splitTail, split_bas, bas, Finsupp.linearCombination_single, one_smul, if_pos h]

/-- The rung that moves `r` letters from the second factor to the first. -/
noncomputable def rungE (r : ℕ) :
    (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  (mul v).rTensor (Finset I →₀ R) ∘ₗ
    (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R) (Finset I →₀ R)).symm.toLinearMap ∘ₗ
      (split v r).lTensor (Finset I →₀ R)

/-- The rung that moves `r` letters from the first factor to the second. -/
noncomputable def rungF (r : ℕ) :
    (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  (mul v).lTensor (Finset I →₀ R) ∘ₗ
    (TensorProduct.assoc R (Finset I →₀ R) (Finset I →₀ R) (Finset I →₀ R)).toLinearMap ∘ₗ
      (splitTail v r).rTensor (Finset I →₀ R)

/-- A rung from the second factor to the first on a pair of wedges. -/
theorem rungE_bas (r : ℕ) (S T : Finset I) :
    rungE v r (bas S ⊗ₜ bas T) = ∑ K ∈ (T \ S).powersetCard r,
      ((-1 : R) ^ (r * (T.card - r)) * signPow v ((cross S K : ℤ) - cross (T \ K) K)) •
        (bas (S ∪ K) ⊗ₜ[R] bas (T \ K)) := by
  rw [rungE, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, split_bas,
    splitBas, tmul_smul, tmul_sum, map_smul, map_smul, map_sum, map_sum, smul_sum]
  simp only [tmul_smul, map_smul, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, mul_bas, smul_smul]
  have hf : (T.powersetCard r).filter (Disjoint S) = (T \ S).powersetCard r := by
    ext K
    simp only [mem_filter, mem_powersetCard, subset_sdiff, disjoint_comm (a := S)]
    tauto
  rw [← hf, sum_filter]
  refine sum_congr rfl fun K _ => ?_
  rw [mulBas]
  split_ifs with h
  · rw [← TensorProduct.smul_tmul', smul_smul, mul_assoc, ← signPow_add,
      show -(cross (T \ K) K : ℤ) + cross S K = cross S K - cross (T \ K) K by ring]
  · rw [zero_tmul, smul_zero]

/-- A rung from the first factor to the second on a pair of wedges. -/
theorem rungF_bas (r : ℕ) (S T : Finset I) :
    rungF v r (bas S ⊗ₜ bas T) = ∑ K ∈ (S \ T).powersetCard r,
      ((-1 : R) ^ (r * (S.card - r)) * signPow v ((cross K T : ℤ) - cross K (S \ K))) •
        (bas (S \ K) ⊗ₜ[R] bas (K ∪ T)) := by
  rcases lt_or_ge S.card r with hr | hr
  · rw [powersetCard_eq_empty.2 ((card_le_card sdiff_subset).trans_lt hr), sum_empty, rungF,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, splitTail, bas,
      Finsupp.linearCombination_single, if_neg hr.not_ge, smul_zero, zero_tmul, map_zero,
      map_zero]
  rw [rungF, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    splitTail_bas v hr, split_bas, splitBas, ← TensorProduct.smul_tmul', sum_tmul, map_smul,
    map_smul, map_sum, map_sum, smul_sum]
  simp only [← TensorProduct.smul_tmul', map_smul, LinearEquiv.coe_coe,
    TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, mul_bas, smul_smul]
  have hf : ∀ K, (K ∈ (S \ T).powersetCard r) ↔ (K ⊆ S ∧ K.card = r ∧ Disjoint K T) := by
    intro K
    rw [mem_powersetCard, subset_sdiff]
    tauto
  rw [← sum_filter_of_ne (p := fun X => Disjoint (S \ X) T) fun X _ hne => by
    by_contra h
    exact hne (by rw [mulBas, if_neg h, tmul_zero, smul_zero])]
  refine sum_nbij' (fun X => S \ X) (fun K => S \ K) ?_ ?_ ?_ ?_ ?_
  · intro X hX
    simp only [mem_filter, mem_powersetCard] at hX
    rw [hf]
    exact ⟨sdiff_subset, by rw [card_sdiff_of_subset hX.1.1, hX.1.2]; omega, hX.2⟩
  · intro K hK
    rw [hf] at hK
    simp only [mem_filter, mem_powersetCard]
    exact ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hK.1, hK.2.1]⟩,
      by rw [Finset.sdiff_sdiff_eq_self hK.1]; exact hK.2.2⟩
  · intro X hX
    exact Finset.sdiff_sdiff_eq_self (mem_powersetCard.1 (mem_filter.1 hX).1).1
  · intro K hK
    exact Finset.sdiff_sdiff_eq_self ((hf K).1 hK).1
  · intro X hX
    rw [mem_filter, mem_powersetCard] at hX
    rw [mulBas, if_pos hX.2, Finset.sdiff_sdiff_eq_self hX.1.1, tmul_smul, smul_smul, mul_assoc,
      ← signPow_add, show S.card - (S.card - r) = r by omega, mul_comm (S.card - r) r]
    congr 3
    ring

/-- A rung of thickness zero from the second factor does nothing. -/
theorem rungE_zero : rungE (I := I) v 0 = LinearMap.id := by
  refine tensor_hom_ext (M := (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) fun S T => ?_
  simp [rungE_bas]

/-- A rung of thickness zero from the first factor does nothing. -/
theorem rungF_zero : rungF (I := I) v 0 = LinearMap.id := by
  refine tensor_hom_ext (M := (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) fun S T => ?_
  simp [rungF_bas]

/-- A rung of thickness one from the second factor on a pair of wedges. -/
theorem rungE_one_bas (S T : Finset I) :
    rungE v 1 (bas S ⊗ₜ bas T) = ∑ k ∈ T \ S,
      ((-1 : R) ^ (T.card - 1) * signPow v ((cross S {k} : ℤ) - cross (T \ {k}) {k})) •
        (bas (insert k S) ⊗ₜ[R] bas (T.erase k)) := by
  rw [rungE_bas, powersetCard_one, sum_map]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.Embedding.coeFn_mk, one_mul, sdiff_singleton_eq_erase, union_comm S,
    singleton_union]

/-- A rung of thickness one from the first factor on a pair of wedges. -/
theorem rungF_one_bas (S T : Finset I) :
    rungF v 1 (bas S ⊗ₜ bas T) = ∑ k ∈ S \ T,
      ((-1 : R) ^ (S.card - 1) * signPow v ((cross {k} T : ℤ) - cross {k} (S \ {k}))) •
        (bas (S.erase k) ⊗ₜ[R] bas (insert k T)) := by
  rw [rungF_bas, powersetCard_one, sum_map]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.Embedding.coeFn_mk, one_mul, sdiff_singleton_eq_erase, singleton_union]

/-- Nothing crosses from a letter to itself. -/
theorem cross_self_singleton (k : I) : cross {k} {k} = 0 := by
  rw [cross_singleton, if_neg (lt_irrefl k)]

/-- A letter added to the second set, as an equation of integers. -/
theorem cross_insert_right_cast (S : Finset I) {k : I} {K : Finset I} (hk : k ∉ K) :
    (cross S (insert k K) : ℤ) = cross S {k} + cross S K := by
  rw [cross_insert_right S hk, Nat.cast_add]

/-- A letter added to the first set, as an equation of integers. -/
theorem cross_insert_left_cast {k : I} {K : Finset I} (hk : k ∉ K) (T : Finset I) :
    (cross (insert k K) T : ℤ) = cross {k} T + cross K T := by
  rw [cross_insert_left hk, Nat.cast_add]

/-- Removing a letter from the first set. -/
theorem cross_erase_left {k : I} {A : Finset I} (hk : k ∈ A) (T : Finset I) :
    (cross (A.erase k) T : ℤ) = cross A T - cross {k} T := by
  have h := cross_insert_left_cast (notMem_erase k A) T
  rw [insert_erase hk] at h
  omega

/-- Removing a letter from the second set. -/
theorem cross_erase_right {k : I} {A : Finset I} (hk : k ∈ A) (S : Finset I) :
    (cross S (A.erase k) : ℤ) = cross S A - cross S {k} := by
  have h := cross_insert_right_cast S (notMem_erase k A)
  rw [insert_erase hk] at h
  omega

/-- The crossings of a letter with a set containing it are one fewer than its size. -/
theorem cross_add_cross_singleton {k : I} {A : Finset I} (hk : k ∈ A) :
    (cross A {k} : ℤ) + cross {k} A = A.card - 1 := by
  have h := cross_add_cross (S := A.erase k) (T := {k}) (by simp)
  have h1 := cross_erase_left hk {k}
  have h2 := cross_erase_right hk {k}
  rw [cross_self_singleton] at h1 h2
  rw [card_singleton, mul_one, card_erase_of_mem hk] at h
  have := card_pos.2 ⟨k, hk⟩
  omega

/-- The crossings of a letter with a set avoiding it are as many as its size. -/
theorem cross_add_cross_singleton' {k : I} {A : Finset I} (hk : k ∉ A) :
    (cross A {k} : ℤ) + cross {k} A = A.card := by
  have h := cross_add_cross (S := A) (T := {k}) (by simpa using hk)
  simpa using congrArg (Nat.cast : ℕ → ℤ) h

/-- Thickness one after thickness `r`, from the second factor. -/
theorem rungE_one_rungE (r : ℕ) (S T : Finset I) :
    rungE v 1 (rungE v r (bas S ⊗ₜ bas T)) =
      qInt v ((r : ℤ) + 1) • rungE v (r + 1) (bas S ⊗ₜ bas T) := by
  rw [rungE_bas, map_sum]
  simp only [map_smul, rungE_one_bas, smul_sum, smul_smul]
  rw [rungE_bas, smul_sum, sum_sigma' ((T \ S).powersetCard r)]
  have hR : ∀ K ∈ (T \ S).powersetCard (r + 1),
      qInt v ((r : ℤ) + 1) • ((-1 : R) ^ ((r + 1) * (T.card - (r + 1))) *
          signPow v ((cross S K : ℤ) - cross (T \ K) K)) •
            ((bas (S ∪ K) : Finset I →₀ R) ⊗ₜ[R] (bas (T \ K) : Finset I →₀ R)) =
        ∑ k ∈ K, (((v ^ ((cross K {k} : ℤ) - cross {k} K) : Rˣ) : R) *
          ((-1 : R) ^ ((r + 1) * (T.card - (r + 1))) *
            signPow v ((cross S K : ℤ) - cross (T \ K) K))) •
              (bas (S ∪ K) ⊗ₜ[R] bas (T \ K)) := by
    intro K hK
    rw [← sum_smul, ← sum_mul, sum_zpow_cross_singleton, (mem_powersetCard.1 hK).2, smul_smul,
      Nat.cast_add, Nat.cast_one]
  rw [sum_congr rfl hR, sum_sigma' ((T \ S).powersetCard (r + 1))]
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, k⟩ hp
    simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff, mem_union, not_or] at hp ⊢
    obtain ⟨⟨hK, hc⟩, ⟨hkT, hkK⟩, hkS, _⟩ := hp
    refine ⟨⟨insert_subset (mem_sdiff.2 ⟨hkT, hkS⟩) hK, ?_⟩, mem_insert_self k K⟩
    rw [card_insert_of_notMem hkK, hc]
  · rintro ⟨K, k⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    obtain ⟨⟨hK, hc⟩, hk⟩ := hp
    have hk' := mem_sdiff.1 (hK hk)
    simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff, mem_union, not_or]
    exact ⟨⟨(erase_subset k K).trans hK, by rw [card_erase_of_mem hk, hc]; omega⟩,
      ⟨hk'.1, notMem_erase k K⟩, hk'.2, notMem_erase k K⟩
  · rintro ⟨K, k⟩ hp
    simp only [mem_sigma, Finset.mem_sdiff] at hp
    simp [erase_insert hp.2.1.2]
  · rintro ⟨K, k⟩ hp
    simp [insert_erase (mem_sigma.1 hp).2]
  rintro ⟨K, k⟩ hp
  simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff, mem_union, not_or] at hp
  obtain ⟨⟨hK, hc⟩, ⟨hkT, hkK⟩, hkS, -⟩ := hp
  have hSK : Disjoint S K := (disjoint_sdiff).mono_right hK
  have hKT : K ⊆ T := hK.trans sdiff_subset
  have hkTK : k ∈ T \ K := mem_sdiff.2 ⟨hkT, hkK⟩
  have hcard : (T \ K).card = T.card - r := by rw [card_sdiff_of_subset hKT, hc]
  rw [show insert k (S ∪ K) = S ∪ insert k K by rw [union_insert],
    show (T \ K).erase k = T \ insert k K by rw [sdiff_insert],
    sdiff_singleton_eq_erase, hcard]
  congr 1
  have e1 := cross_insert_right_cast S hkK
  have e2 : (cross (T \ insert k K) (insert k K) : ℤ) =
      cross (T \ K) {k} + cross (T \ K) K - cross {k} K := by
    rw [sdiff_insert, cross_insert_right_cast _ hkK, cross_erase_left hkTK, cross_erase_left hkTK,
      cross_self_singleton]
    push_cast
    ring
  have e3 : (cross (S ∪ K) {k} : ℤ) = cross S {k} + cross K {k} := by
    rw [cross_union_left hSK, Nat.cast_add]
  have e4 : (cross ((T \ K).erase k) {k} : ℤ) = cross (T \ K) {k} := by
    rw [cross_erase_left hkTK, cross_self_singleton, Nat.cast_zero, sub_zero]
  have e5 : (cross (insert k K) {k} : ℤ) = cross K {k} := by
    rw [cross_insert_left_cast hkK, cross_self_singleton, Nat.cast_zero, zero_add]
  have e6 : (cross {k} (insert k K) : ℤ) = cross {k} K := by
    rw [cross_insert_right_cast _ hkK, cross_self_singleton, Nat.cast_zero, zero_add]
  have e7 := cross_add_cross_singleton' hkK
  obtain ⟨m, hm⟩ : ∃ m, T.card = r + 1 + m :=
    ⟨T.card - r - 1, by have := card_pos.2 ⟨k, hkTK⟩; omega⟩
  rw [e1, e2, e3, e4, e5, e6, hm, show r + 1 + m - r = m + 1 by omega, Nat.add_sub_cancel,
    show r + 1 + m - (r + 1) = m by omega,
    ← neg_one_pow_mul_signPow v (m := r) (a := (cross K {k} : ℤ) - cross {k} K)
      ⟨-(cross {k} K : ℤ), by omega⟩,
    show (r + 1) * m = r * m + m by ring, show r * (m + 1) = r * m + r by ring, pow_add, pow_add]
  have hs : signPow v ((cross K {k} : ℤ) - cross {k} K) *
      signPow v ((cross S {k} : ℤ) + cross S K -
        (cross (T \ K) {k} + cross (T \ K) K - cross {k} K)) =
      signPow v ((cross S K : ℤ) - cross (T \ K) K) *
        signPow v ((cross S {k} : ℤ) + cross K {k} - cross (T \ K) {k}) := by
    rw [← signPow_add, ← signPow_add]
    congr 1
    ring
  linear_combination (-((-1 : R) ^ r * (-1) ^ (r * m) * (-1) ^ m)) * hs

/-- Thickness one after thickness `r`, from the first factor. -/
theorem rungF_one_rungF (r : ℕ) (S T : Finset I) :
    rungF v 1 (rungF v r (bas S ⊗ₜ bas T)) =
      qInt v ((r : ℤ) + 1) • rungF v (r + 1) (bas S ⊗ₜ bas T) := by
  rw [rungF_bas, map_sum]
  simp only [map_smul, rungF_one_bas, smul_sum, smul_smul]
  rw [rungF_bas, smul_sum, sum_sigma' ((S \ T).powersetCard r)]
  have hR : ∀ K ∈ (S \ T).powersetCard (r + 1),
      qInt v ((r : ℤ) + 1) • ((-1 : R) ^ ((r + 1) * (S.card - (r + 1))) *
          signPow v ((cross K T : ℤ) - cross K (S \ K))) •
            ((bas (S \ K) : Finset I →₀ R) ⊗ₜ[R] (bas (K ∪ T) : Finset I →₀ R)) =
        ∑ k ∈ K, (((v ^ ((cross {k} K : ℤ) - cross K {k}) : Rˣ) : R) *
          ((-1 : R) ^ ((r + 1) * (S.card - (r + 1))) *
            signPow v ((cross K T : ℤ) - cross K (S \ K)))) •
              ((bas (S \ K) : Finset I →₀ R) ⊗ₜ[R] (bas (K ∪ T) : Finset I →₀ R)) := by
    intro K hK
    rw [← sum_smul, ← sum_mul, sum_zpow_cross_singleton', (mem_powersetCard.1 hK).2, smul_smul,
      Nat.cast_add, Nat.cast_one]
  rw [sum_congr rfl hR, sum_sigma' ((S \ T).powersetCard (r + 1))]
  refine sum_nbij' (fun p => ⟨insert p.2 p.1, p.2⟩) (fun p => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨K, k⟩ hp
    simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff, mem_union, not_or] at hp ⊢
    obtain ⟨⟨hK, hc⟩, ⟨hkS, hkK⟩, _, hkT⟩ := hp
    refine ⟨⟨insert_subset (mem_sdiff.2 ⟨hkS, hkT⟩) hK, ?_⟩, mem_insert_self k K⟩
    rw [card_insert_of_notMem hkK, hc]
  · rintro ⟨K, k⟩ hp
    simp only [mem_sigma, mem_powersetCard] at hp
    obtain ⟨⟨hK, hc⟩, hk⟩ := hp
    have hk' := mem_sdiff.1 (hK hk)
    simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff, mem_union, not_or]
    exact ⟨⟨(erase_subset k K).trans hK, by rw [card_erase_of_mem hk, hc]; omega⟩,
      ⟨hk'.1, notMem_erase k K⟩, notMem_erase k K, hk'.2⟩
  · rintro ⟨K, k⟩ hp
    simp only [mem_sigma, Finset.mem_sdiff] at hp
    simp [erase_insert hp.2.1.2]
  · rintro ⟨K, k⟩ hp
    simp [insert_erase (mem_sigma.1 hp).2]
  rintro ⟨K, k⟩ hp
  simp only [mem_sigma, mem_powersetCard, Finset.mem_sdiff, mem_union, not_or] at hp
  obtain ⟨⟨hK, hc⟩, ⟨hkS, hkK⟩, -, hkT⟩ := hp
  have hKT : Disjoint K T := disjoint_sdiff_self_left.mono_left hK
  have hKS : K ⊆ S := hK.trans sdiff_subset
  have hkSK : k ∈ S \ K := mem_sdiff.2 ⟨hkS, hkK⟩
  have hcard : (S \ K).card = S.card - r := by rw [card_sdiff_of_subset hKS, hc]
  rw [show insert k (K ∪ T) = insert k K ∪ T by rw [insert_union],
    show (S \ K).erase k = S \ insert k K by rw [sdiff_insert],
    sdiff_singleton_eq_erase, hcard]
  congr 1
  have e1 := cross_insert_left_cast hkK T
  have e2 : (cross (insert k K) (S \ insert k K) : ℤ) =
      cross {k} (S \ K) + cross K (S \ K) - cross K {k} := by
    rw [sdiff_insert, cross_insert_left_cast hkK, cross_erase_right hkSK, cross_erase_right hkSK,
      cross_self_singleton]
    push_cast
    ring
  have e3 : (cross {k} (K ∪ T) : ℤ) = cross {k} K + cross {k} T := by
    rw [cross_union_right {k} hKT, Nat.cast_add]
  have e4 : (cross {k} ((S \ K).erase k) : ℤ) = cross {k} (S \ K) := by
    rw [cross_erase_right hkSK, cross_self_singleton, Nat.cast_zero, sub_zero]
  have e5 : (cross (insert k K) {k} : ℤ) = cross K {k} := by
    rw [cross_insert_left_cast hkK, cross_self_singleton, Nat.cast_zero, zero_add]
  have e6 : (cross {k} (insert k K) : ℤ) = cross {k} K := by
    rw [cross_insert_right_cast _ hkK, cross_self_singleton, Nat.cast_zero, zero_add]
  have e7 := cross_add_cross_singleton' hkK
  obtain ⟨m, hm⟩ : ∃ m, S.card = r + 1 + m :=
    ⟨S.card - r - 1, by have := card_pos.2 ⟨k, hkSK⟩; omega⟩
  rw [e1, e2, e3, e4, e5, e6, hm, show r + 1 + m - r = m + 1 by omega, Nat.add_sub_cancel,
    show r + 1 + m - (r + 1) = m by omega,
    ← neg_one_pow_mul_signPow v (m := r) (a := (cross {k} K : ℤ) - cross K {k})
      ⟨-(cross K {k} : ℤ), by omega⟩,
    show (r + 1) * m = r * m + m by ring, show r * (m + 1) = r * m + r by ring, pow_add, pow_add]
  have hs : signPow v ((cross {k} K : ℤ) - cross K {k}) *
      signPow v ((cross {k} T : ℤ) + cross K T -
        (cross {k} (S \ K) + cross K (S \ K) - cross K {k})) =
      signPow v ((cross K T : ℤ) - cross K (S \ K)) *
        signPow v ((cross {k} K : ℤ) + cross {k} T - cross {k} (S \ K)) := by
    rw [← signPow_add, ← signPow_add]
    congr 1
    ring
  linear_combination (-((-1 : R) ^ r * (-1) ^ (r * m) * (-1) ^ m)) * hs

/-- The commutator of the two rungs of thickness one is the quantum integer of the weight. -/
theorem rungE_one_rungF_one (S T : Finset I) :
    rungE v 1 (rungF v 1 (bas S ⊗ₜ bas T)) = rungF v 1 (rungE v 1 (bas S ⊗ₜ bas T)) +
      qInt v ((S.card : ℤ) - T.card) • ((bas S : Finset I →₀ R) ⊗ₜ[R] (bas T : Finset I →₀ R)) := by
  -- a letter to the second factor and another one back, in both orders
  let g : I → I → (Finset I →₀ R) ⊗[R] (Finset I →₀ R) := fun j k =>
    ((-1 : R) ^ (S.card + T.card - 1) * signPow v ((cross {j} T : ℤ) + cross S {k} - cross {j} S -
        cross T {k} - 2 * cross {j} {k})) •
      ((bas (insert k (S.erase j)) : Finset I →₀ R) ⊗ₜ[R]
        (bas (insert j (T.erase k)) : Finset I →₀ R))
  let d : I → R := fun j => ((v ^ (((cross (S \ T) {j} : ℤ) - cross {j} (S \ T)) -
    ((cross (T \ S) {j} : ℤ) - cross {j} (T \ S))) : Rˣ) : R)
  let x : (Finset I →₀ R) ⊗[R] (Finset I →₀ R) := bas S ⊗ₜ bas T
  have hL : rungE v 1 (rungF v 1 x) =
      ∑ j ∈ S \ T, d j • x + ∑ j ∈ S \ T, ∑ k ∈ T \ S, g j k := by
    rw [rungF_one_bas, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hjS, hjT⟩ := mem_sdiff.1 hj
    have hT1 : (insert j T).card = T.card + 1 := card_insert_of_notMem hjT
    have hS := card_pos.2 ⟨j, hjS⟩
    rw [map_smul, rungE_one_bas, smul_sum,
      show insert j T \ S.erase j = insert j (T \ S) by
        ext i; by_cases hi : i = j <;> simp [hi],
      sum_insert (by simp [hjS])]
    congr 1
    · rw [insert_erase hjS, erase_insert hjT, smul_smul]
      congr 1
      rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert hjT, hT1,
        Nat.add_sub_cancel, cross_erase_left hjS, cross_erase_right hjS, cross_self_singleton,
        mul_mul_mul_comm, ← pow_add, ← signPow_add, neg_one_pow_mul_signPow]
      · have hC : ∀ A B : Finset I, (cross A {j} : ℤ) =
            cross (A \ B) {j} + cross (A ∩ B) {j} ∧
            (cross {j} A : ℤ) = cross {j} (A \ B) + cross {j} (A ∩ B) := fun A B => by
          rw [← Nat.cast_add, ← Nat.cast_add, ← cross_union_left (disjoint_sdiff_inter A B),
            ← cross_union_right {j} (disjoint_sdiff_inter A B), sdiff_union_inter]
          exact ⟨rfl, rfl⟩
        have h1 := hC S T
        have h2 := hC T S
        rw [inter_comm T S] at h2
        exact val_zpow_congr v (by omega)
      · have h1 := cross_add_cross_singleton hjS
        have h2 := cross_add_cross_singleton' hjT
        exact ⟨-(cross {j} S : ℤ) + cross {j} T - T.card, by push_cast; omega⟩
    · refine sum_congr rfl fun k hk => ?_
      obtain ⟨hkT, hkS⟩ := mem_sdiff.1 hk
      have hjk : j ≠ k := fun h => hkS (h ▸ hjS)
      rw [smul_smul]
      simp only [g]
      rw [erase_insert_of_ne hjk]
      congr 1
      rw [mul_mul_mul_comm, ← pow_add, ← signPow_add, hT1, Nat.add_sub_cancel,
        sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, cross_erase_right hjS,
        cross_self_singleton, cross_erase_left hjS, cross_erase_left (mem_insert_of_mem hkT),
        cross_insert_left_cast hjT, cross_self_singleton,
        show S.card - 1 + T.card = S.card + T.card - 1 by omega]
      congr 2
      push_cast
      ring
  have hR : rungF v 1 (rungE v 1 x) =
      ∑ k ∈ T \ S, d k • x + ∑ j ∈ S \ T, ∑ k ∈ T \ S, g j k := by
    rw [sum_comm, rungE_one_bas, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk => ?_
    obtain ⟨hkT, hkS⟩ := mem_sdiff.1 hk
    have hS1 : (insert k S).card = S.card + 1 := card_insert_of_notMem hkS
    have hT := card_pos.2 ⟨k, hkT⟩
    rw [map_smul, rungF_one_bas, smul_sum,
      show insert k S \ T.erase k = insert k (S \ T) by
        ext i; by_cases hi : i = k <;> simp [hi],
      sum_insert (by simp [hkT])]
    congr 1
    · rw [insert_erase hkT, erase_insert hkS, smul_smul]
      congr 1
      rw [sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, erase_insert hkS, hS1,
        Nat.add_sub_cancel, cross_erase_left hkT, cross_erase_right hkT, cross_self_singleton,
        mul_mul_mul_comm, ← pow_add, ← signPow_add, neg_one_pow_mul_signPow]
      · have hC : ∀ A B : Finset I, (cross A {k} : ℤ) =
            cross (A \ B) {k} + cross (A ∩ B) {k} ∧
            (cross {k} A : ℤ) = cross {k} (A \ B) + cross {k} (A ∩ B) := fun A B => by
          rw [← Nat.cast_add, ← Nat.cast_add, ← cross_union_left (disjoint_sdiff_inter A B),
            ← cross_union_right {k} (disjoint_sdiff_inter A B), sdiff_union_inter]
          exact ⟨rfl, rfl⟩
        have h1 := hC S T
        have h2 := hC T S
        rw [inter_comm T S] at h2
        exact val_zpow_congr v (by omega)
      · have h1 := cross_add_cross_singleton hkT
        have h2 := cross_add_cross_singleton' hkS
        exact ⟨(cross {k} T : ℤ) - cross {k} S - T.card + 1, by push_cast; omega⟩
    · refine sum_congr rfl fun j hj => ?_
      obtain ⟨hjS, hjT⟩ := mem_sdiff.1 hj
      have hjk : j ≠ k := fun h => hkS (h ▸ hjS)
      rw [smul_smul]
      simp only [g]
      rw [erase_insert_of_ne hjk.symm]
      congr 1
      rw [mul_mul_mul_comm, ← pow_add, ← signPow_add, hS1, Nat.add_sub_cancel,
        sdiff_singleton_eq_erase, sdiff_singleton_eq_erase, cross_erase_left hkT,
        cross_self_singleton, cross_erase_right hkT, cross_erase_right (mem_insert_of_mem hjS),
        cross_insert_right_cast {j} hkS, cross_self_singleton,
        show T.card - 1 + S.card = S.card + T.card - 1 by omega]
      congr 2
      push_cast
      ring
  have hsub := sum_zpow_cross_sub v (disjoint_sdiff_sdiff (x := S) (y := T))
  have hc : (((S \ T).card : ℤ) - (T \ S).card) = (S.card : ℤ) - T.card := by
    have h1 := card_sdiff_add_card_inter S T
    have h2 := card_sdiff_add_card_inter T S
    rw [inter_comm T S] at h2
    omega
  rw [hc] at hsub
  rw [show rungE v 1 (rungF v 1 x) = _ from hL, show rungF v 1 (rungE v 1 x) = _ from hR,
    ← sum_smul, ← sum_smul, ← hsub]
  simp only [d, x]
  module

/-- The span of the pairs of wedges whose sizes differ by `c`. -/
noncomputable def weightSpan (c : ℤ) : Submodule R ((Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :=
  Submodule.span R ((fun p : Finset I × Finset I => bas p.1 ⊗ₜ[R] bas p.2) ''
    {p | (p.1.card : ℤ) - p.2.card = c})

omit [LinearOrder I] in
/-- A pair of wedges lies in its weight span. -/
theorem bas_tmul_mem_weightSpan {S T : Finset I} {c : ℤ} (h : (S.card : ℤ) - T.card = c) :
    (bas S ⊗ₜ[R] bas T : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) ∈ weightSpan c :=
  Submodule.subset_span ⟨(S, T), h, rfl⟩

/-- The rungs behave like divided powers of the generators of quantum `sl₂`. -/
theorem isDividedPair_rung :
    SquareSwitch.IsDividedPair (V := (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) v
      (fun c => (weightSpan (R := R) (I := I) c : Set _))
      (rungE v) (rungF v) where
  e_zero x := by rw [rungE_zero, LinearMap.id_apply]
  f_zero x := by rw [rungF_zero, LinearMap.id_apply]
  e_succ r x := LinearMap.congr_fun (show rungE v 1 ∘ₗ rungE v r = qInt v ((r : ℤ) + 1) •
    rungE (I := I) v (r + 1) from tensor_hom_ext (M := (Finset I →₀ R) ⊗[R] (Finset I →₀ R))
      (rungE_one_rungE v r)) x
  f_succ r x := LinearMap.congr_fun (show rungF v 1 ∘ₗ rungF v r = qInt v ((r : ℤ) + 1) •
    rungF (I := I) v (r + 1) from tensor_hom_ext (M := (Finset I →₀ R) ⊗[R] (Finset I →₀ R))
      (rungF_one_rungF v r)) x
  e_mem r c x hx := by
    refine (Submodule.span_le (p := (weightSpan (c + 2 * r)).comap (rungE v r))).2 ?_ hx
    rintro _ ⟨⟨S, T⟩, h, rfl⟩
    replace h : (S.card : ℤ) - T.card = c := h
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_comap, rungE_bas]
    refine Submodule.sum_mem _ fun K hK => Submodule.smul_mem _ _ (bas_tmul_mem_weightSpan ?_)
    obtain ⟨hK, hc⟩ := mem_powersetCard.1 hK
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right hK),
      card_sdiff_of_subset (hK.trans sdiff_subset), hc]
    have := card_le_card (hK.trans sdiff_subset)
    omega
  f_mem r c x hx := by
    refine (Submodule.span_le (p := (weightSpan (c - 2 * r)).comap (rungF v r))).2 ?_ hx
    rintro _ ⟨⟨S, T⟩, h, rfl⟩
    replace h : (S.card : ℤ) - T.card = c := h
    dsimp only
    rw [SetLike.mem_coe, Submodule.mem_comap, rungF_bas]
    refine Submodule.sum_mem _ fun K hK => Submodule.smul_mem _ _ (bas_tmul_mem_weightSpan ?_)
    obtain ⟨hK, hc⟩ := mem_powersetCard.1 hK
    rw [card_union_of_disjoint (disjoint_sdiff_self_left.mono_left hK),
      card_sdiff_of_subset (hK.trans sdiff_subset), hc]
    have := card_le_card (hK.trans sdiff_subset)
    omega
  commutator {c x} hx := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨S, T⟩, h, rfl⟩ := hy
      simp only [Set.mem_ofPred_eq] at h
      rw [rungE_one_rungF_one, h]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add, map_add, map_add, hy, hz, smul_add]; abel
    | smul a y _ hy => rw [map_smul, map_smul, map_smul, map_smul, hy, smul_add, smul_comm]

omit [LinearOrder I] in
/-- A scalar which is no zero divisor is none on the tensor square. -/
theorem isSMulRegular_tensor {a : R} (ha : IsSMulRegular R a) :
    IsSMulRegular ((Finset I →₀ R) ⊗[R] (Finset I →₀ R)) a := fun x y h =>
  coord_ext fun A B => ha (by simpa using congrArg (coord A B) h)

/-- The square switch: `rungE r ∘ rungF s = ∑ₜ [a - b + r - s choose t] rungF (s - t) ∘
rungE (r - t)` on pairs of wedges of sizes `a` and `b`. -/
theorem rungE_rungF (hq : ∀ j : ℕ, IsSMulRegular R (qInt v ((j : ℤ) + 1))) (r s : ℕ)
    (S T : Finset I) :
    rungE v r (rungF v s (bas S ⊗ₜ bas T)) = ∑ t ∈ range (min r s + 1),
      qBinomialInt v ((S.card : ℤ) - T.card + r - s) t •
        rungF v (s - t) (rungE v (r - t) (bas S ⊗ₜ bas T)) :=
  (isDividedPair_rung v).e_f (fun j => isSMulRegular_tensor (hq j))
    (bas_tmul_mem_weightSpan rfl) r s

/-- The square switch with the rungs exchanged: `rungF s ∘ rungE r = ∑ₜ [b - a + s - r choose t]
rungE (r - t) ∘ rungF (s - t)` on pairs of wedges of sizes `a` and `b`. -/
theorem rungF_rungE (hq : ∀ j : ℕ, IsSMulRegular R (qInt v ((j : ℤ) + 1))) (r s : ℕ)
    (S T : Finset I) :
    rungF v s (rungE v r (bas S ⊗ₜ bas T)) = ∑ t ∈ range (min r s + 1),
      qBinomialInt v ((s : ℤ) - r - ((S.card : ℤ) - T.card)) t •
        rungE v (r - t) (rungF v (s - t) (bas S ⊗ₜ bas T)) :=
  (isDividedPair_rung v).f_e (fun j => isSMulRegular_tensor (hq j))
    (bas_tmul_mem_weightSpan rfl) r s

/-- Square removal: two rungs from the first factor combine into one. -/
theorem rungF_comp_rungF (hq : ∀ j : ℕ, IsSMulRegular R (qInt v ((j : ℤ) + 1))) (r s : ℕ)
    (x : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    rungF v r (rungF v s x) = qBinomial v (r + s) r • rungF v (r + s) x :=
  (isDividedPair_rung v).f_f (fun j => isSMulRegular_tensor (hq j)) x r s

/-- Square removal: two rungs from the second factor combine into one. -/
theorem rungE_comp_rungE (hq : ∀ j : ℕ, IsSMulRegular R (qInt v ((j : ℤ) + 1))) (r s : ℕ)
    (x : (Finset I →₀ R) ⊗[R] (Finset I →₀ R)) :
    rungE v r (rungE v s x) = qBinomial v (r + s) r • rungE v (r + s) x :=
  (isDividedPair_rung v).e_e (fun j => isSMulRegular_tensor (hq j)) x r s

end QuantumGroup.ExteriorWebs

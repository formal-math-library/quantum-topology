/-
The matrix entries of ladders and crossings on the quantum exterior algebra as state sums.
-/
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Rung

/-!
# The entries of ladders and crossings

A ladder is a rung of thickness `s` from the second factor of the tensor square of the quantum
exterior algebra to the first, followed by a rung of thickness `t` back.  Its coefficient from
`x_S ⊗ x_T` to `x_S' ⊗ x_T'` is a sum over the sets `K` of letters that run on the lower rung.
The letters `(S ∪ K) \ S'` then run on the upper one.  Every summand is a power of the parameter,
up to one sign for the whole sum that depends on the four outer sets alone.

The crossing of two strands of thicknesses `a` and `b` is the alternating sum of the ladders
between them that exchange the thicknesses.

* `QuantumGroup.ExteriorWebs.lowerRungs`: the sets that can run on the lower rung.
* `QuantumGroup.ExteriorWebs.ladderExponent`: the exponent of their summand.
* `QuantumGroup.ExteriorWebs.coord_rungF_rungE`: the coefficients of a ladder.
* `QuantumGroup.ExteriorWebs.crossing`: the alternating sum of ladders.
* `QuantumGroup.ExteriorWebs.coord_crossing`: its coefficients.
-/

open Finset TensorProduct

namespace QuantumGroup.ExteriorWebs

variable {I : Type*} [LinearOrder I] {R : Type*} [CommRing R] (v : Rˣ)

/-- The sets of letters that can run on the lower rung of a ladder with the letters `S` and `T`
at the lower ends and `S'` and `T'` at the upper ones. -/
def lowerRungs (S T S' T' : Finset I) : Finset (Finset I) :=
  {K ∈ (T \ S).powerset | S' ⊆ S ∪ K ∧ Disjoint ((S ∪ K) \ S') (T \ K) ∧
    (S ∪ K) \ S' ∪ T \ K = T'}

/-- The exponent of a ladder with the letters `S` and `T` at the lower ends, `S'` at the upper
left and `K` on the lower rung: two merges and two splits. -/
def ladderExponent (S T S' K : Finset I) : ℤ :=
  (cross S K - cross (T \ K) K) + (cross ((S ∪ K) \ S') (T \ K) - cross ((S ∪ K) \ S') S')

/-- The signs of the two merges and two splits of a ladder make up one that depends on the outer
letters alone. -/
theorem even_ladder_sign {S T S' T' K : Finset I} {t : ℕ} (h : S.card + K.card = S'.card + t)
    (hK : K ∈ lowerRungs S T S' T') :
    Even (ladderExponent S T S' K - ((K.card * (T.card - K.card) + t * ((S ∪ K).card - t) +
      (cross S T + cross S' T') : ℕ) : ℤ)) := by
  simp only [lowerRungs, mem_filter, mem_powerset, subset_sdiff] at hK
  obtain ⟨⟨hKT, hKS⟩, hS', hd, rfl⟩ := hK
  have h1 := cross_add_cross (sdiff_disjoint (s := K) (t := T))
  have h2 := cross_add_cross (sdiff_disjoint (s := S') (t := S ∪ K))
  have h3 : cross S T = cross S K + cross S (T \ K) := by
    rw [← cross_union_right S disjoint_sdiff, union_sdiff_of_subset hKT]
  have h4 := cross_union_right S' hd
  have h5 : cross S (T \ K) + cross K (T \ K) =
      cross S' (T \ K) + cross ((S ∪ K) \ S') (T \ K) := by
    rw [← cross_union_left hKS.symm, ← cross_union_left disjoint_sdiff,
      union_sdiff_of_subset hS']
  have hc : (S ∪ K).card = S'.card + t := by rw [card_union_of_disjoint hKS.symm, h]
  have hc2 : ((S ∪ K) \ S').card = t := by rw [card_sdiff_of_subset hS', hc]; omega
  rw [card_sdiff_of_subset hKT] at h1
  rw [hc2] at h2
  rw [ladderExponent, h3, h4, hc, Nat.add_sub_cancel, mul_comm K.card, ← h1, ← h2]
  push_cast
  zify at h5
  exact ⟨-(cross (T \ K) K : ℤ) - cross ((S ∪ K) \ S') S' - cross S (T \ K) -
    cross K (T \ K) + cross ((S ∪ K) \ S') (T \ K) - cross S' ((S ∪ K) \ S'), by linarith⟩

/-- The coefficient of a ladder from `x_S ⊗ x_T` to `x_S' ⊗ x_T'`: up to one sign, the sum over
the letters on the lower rung of the powers of the parameter. -/
theorem coord_rungF_rungE {s t : ℕ} {S T S' : Finset I} (h : S.card + s = S'.card + t)
    (T' : Finset I) :
    coord S' T' (rungF v t (rungE v s (bas S ⊗ₜ bas T))) =
      (-1 : R) ^ (cross S T + cross S' T') *
        ∑ K ∈ lowerRungs S T S' T' with K.card = s, ((v ^ ladderExponent S T S' K : Rˣ) : R) := by
  have hf : {K ∈ lowerRungs S T S' T' | K.card = s} = {K ∈ (T \ S).powersetCard s | S' ⊆ S ∪ K ∧
      Disjoint ((S ∪ K) \ S') (T \ K) ∧ (S ∪ K) \ S' ∪ T \ K = T'} := by
    rw [lowerRungs, filter_filter, powersetCard_eq_filter, filter_filter]
    exact filter_congr fun _ _ => and_comm
  rw [rungE_bas, map_sum, map_sum, hf, sum_filter, mul_sum]
  refine sum_congr rfl fun K hK => ?_
  obtain ⟨hKT, rfl⟩ := mem_powersetCard.1 hK
  have hKT' := hKT
  rw [subset_sdiff] at hKT
  rw [map_smul, map_smul, rungF_bas, map_sum]
  simp only [map_smul, coord_tmul, bas_apply, smul_eq_mul]
  split_ifs with hc
  · have hm : K ∈ lowerRungs S T S' T' := mem_filter.2 ⟨mem_powerset.2 hKT', hc⟩
    obtain ⟨hS', hd, hT'⟩ := hc
    have hcard : ((S ∪ K) \ S').card = t := by
      rw [card_sdiff_of_subset hS', card_union_of_disjoint hKT.2.symm, h,
        Nat.add_sub_cancel_left]
    rw [sum_eq_single ((S ∪ K) \ S'), Finset.sdiff_sdiff_eq_self hS', if_pos rfl, if_pos hT',
      mul_one, mul_one, ← neg_one_pow_mul_signPow v (even_ladder_sign h hm), ladderExponent,
      signPow_add]
    · have h2 : (-1 : R) ^ (cross S T + cross S' T') * (-1) ^ (cross S T + cross S' T') = 1 := by
        rw [← mul_pow]
        simp
      rw [pow_add (-1 : R) (_ + _), pow_add (-1 : R) (K.card * _)]
      linear_combination (-((-1 : R) ^ (K.card * (T.card - K.card)) *
        (-1) ^ (t * ((S ∪ K).card - t)) * signPow v (cross S K - cross (T \ K) K) *
        signPow v (cross ((S ∪ K) \ S') (T \ K) - cross ((S ∪ K) \ S') S'))) * h2
    · intro L hL hne
      rw [if_neg, zero_mul, mul_zero]
      rintro rfl
      exact hne (Finset.sdiff_sdiff_eq_self
        ((mem_powersetCard.1 hL).1.trans sdiff_subset)).symm
    · exact fun hn => absurd (mem_powersetCard.2
        ⟨subset_sdiff.2 ⟨sdiff_subset, hd⟩, hcard⟩) hn
  · rw [mul_zero, sum_eq_zero, mul_zero]
    intro L hL
    obtain ⟨hL, -⟩ := mem_powersetCard.1 hL
    rw [subset_sdiff] at hL
    by_cases h1 : (S ∪ K) \ L = S'
    · subst h1
      rw [if_pos rfl, if_neg, mul_zero, mul_zero]
      intro h2
      refine hc ⟨sdiff_subset, ?_, ?_⟩ <;> rw [Finset.sdiff_sdiff_eq_self hL.1]
      exacts [hL.2, h2]
    · rw [if_neg h1, zero_mul, mul_zero]

/-- A ladder changes the sizes by the thicknesses of its rungs. -/
theorem coord_rungF_rungE_of_ne {s t : ℕ} {S T S' : Finset I} (h : S.card + s ≠ S'.card + t)
    (T' : Finset I) : coord S' T' (rungF v t (rungE v s (bas S ⊗ₜ[R] bas T))) = 0 := by
  rw [rungE_bas, map_sum, map_sum, sum_eq_zero]
  intro K hK
  obtain ⟨hKT, hs⟩ := mem_powersetCard.1 hK
  rw [subset_sdiff] at hKT
  rw [map_smul, map_smul, rungF_bas, map_sum, sum_eq_zero, smul_zero]
  intro L hL
  obtain ⟨hL, ht⟩ := mem_powersetCard.1 hL
  rw [map_smul, coord_tmul, bas_apply, if_neg, zero_mul, smul_zero]
  rintro rfl
  have hL' := hL.trans sdiff_subset
  have h1 := card_le_card hL'
  rw [card_sdiff_of_subset hL', card_union_of_disjoint hKT.2.symm, hs, ht] at h
  rw [card_union_of_disjoint hKT.2.symm, hs, ht] at h1
  omega

/-- The crossing of sign `ε` of two strands of thicknesses `a` and `b`, seen as pointing up: the
alternating sum of the ladders that keep `m` letters on the right, `m = 0, …, min a b`. -/
noncomputable def crossing (ε : ℤ) (a b : ℕ) :
    (Finset I →₀ R) ⊗[R] (Finset I →₀ R) →ₗ[R] (Finset I →₀ R) ⊗[R] (Finset I →₀ R) :=
  ∑ m ∈ range (min a b + 1), signPow v (ε * m) • rungF v (a - m) ∘ₗ rungE v (b - m)

/-- The coefficient of a crossing from `x_S ⊗ x_T` to `x_S' ⊗ x_T'`, as a state sum. -/
theorem coord_crossing (ε : ℤ) {S T S' : Finset I} (h : S'.card = T.card) (T' : Finset I) :
    coord S' T' (crossing v ε S.card T.card (bas S ⊗ₜ bas T)) =
      (-1 : R) ^ (cross S T + cross S' T') * ∑ K ∈ lowerRungs S T S' T',
        signPow v (ε * (T \ K).card) * ((v ^ ladderExponent S T S' K : Rˣ) : R) := by
  have hle : ∀ K ∈ lowerRungs S T S' T', K.card ≤ T.card ∧
      T.card - K.card ∈ range (min S.card T.card + 1) := by
    intro K hK
    obtain ⟨hKT, hS', hd, -⟩ := mem_filter.1 hK
    have hKT := subset_sdiff.1 (mem_powerset.1 hKT)
    have h1 := card_le_card hS'
    have h2 := card_le_card hKT.1
    rw [card_union_of_disjoint hKT.2.symm] at h1
    exact ⟨h2, mem_range.2 (Nat.lt_succ_iff.2 (le_min (by omega) (by omega)))⟩
  rw [crossing, LinearMap.sum_apply, map_sum, ← sum_fiberwise_of_maps_to fun K hK => (hle K hK).2,
    mul_sum]
  refine sum_congr rfl fun m hm => ?_
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [le_min_iff] at hm'
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, coord_rungF_rungE v (by omega),
    smul_eq_mul, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr (filter_congr fun K hK => ?_) fun K hK => ?_
  · have := (hle K hK).1
    omega
  · obtain ⟨hK, hm⟩ := mem_filter.1 hK
    rw [card_sdiff_of_subset ((mem_powerset.1 (mem_filter.1 hK).1).trans sdiff_subset), hm]

/-- A crossing exchanges the sizes. -/
theorem coord_crossing_of_ne (ε : ℤ) {S T S' : Finset I} (h : S'.card ≠ T.card) (T' : Finset I) :
    coord S' T' (crossing v ε S.card T.card (bas S ⊗ₜ[R] bas T)) = 0 := by
  rw [crossing, LinearMap.sum_apply, map_sum, sum_eq_zero]
  intro m hm
  have hm' := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [le_min_iff] at hm'
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
    coord_rungF_rungE_of_ne v (by omega), smul_zero]

end QuantumGroup.ExteriorWebs

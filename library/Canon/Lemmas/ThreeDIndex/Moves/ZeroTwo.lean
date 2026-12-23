/-
The state sum of the 3D index under a 0–2 move, for abstract incidence data.
-/
import Canon.Lemmas.KnotResurgence.IndexConvergence
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Quadratic
import Canon.Lemmas.ThreeDIndex.Moves.Lattice

/-!
# The 0–2 move on incidence data

The split edge of the old triangulation is `none`; its halves in the new one are `inr 0` and
`inr 1`, and `none` is the new edge of valence two.  By the quadratic identity the sum over the
weight of the new edge is the old summand where the halves have equal weights and vanishes
elsewhere.  The other four edges of the pillow may be any edges, the halves included.
-/

noncomputable section

open Finset HahnSeries

namespace ThreeDIndex.Moves

open Convergence

variable {ι τ : Type*}

/-- The weights of the new triangulation with both halves weighted as the split edge. -/
def duplicateWeight (w : Option ι → ℤ) : ι ⊕ Fin 2 → ℤ :=
  Sum.elim (fun e => w (some e)) fun _ => w none

/-- The old weights that agree with the new ones away from the halves and with the first half. -/
def mergeWeight (k : ι ⊕ Fin 2 → ℤ) : Option ι → ℤ :=
  extendWeight (fun e => k (Sum.inl e)) (k (Sum.inr 0))

/-- Weights that agree on the halves are duplicated. -/
theorem duplicateWeight_mergeWeight {k : ι ⊕ Fin 2 → ℤ} (h : k (Sum.inr 0) = k (Sum.inr 1)) :
    duplicateWeight (mergeWeight k) = k := by
  funext x
  rcases x with e | i
  · rfl
  · fin_cases i
    · rfl
    · exact h

variable [Fintype ι] [Fintype τ] [DecidableEq ι]
  (A : Option ι → τ → Fin 3 → ℤ) (A' : Option (ι ⊕ Fin 2) → τ ⊕ Fin 2 → Fin 3 → ℤ)
  (ω : τ → Fin 3 → ℤ) (ω' : τ ⊕ Fin 2 → Fin 3 → ℤ)

/-- The data of the two sides of a 0–2 move.  The first coordinate of a new tetrahedron belongs
to the new edge and one half of the split edge; in the other two the new tetrahedra are exchanged,
and a curve goes straight through them. -/
structure IsZeroTwoData : Prop where
  old_row : ∀ e t j, A' (some (Sum.inl e)) (Sum.inl t) j = A (some e) t j
  split_row : ∀ t j, A' (some (Sum.inr 0)) (Sum.inl t) j + A' (some (Sum.inr 1)) (Sum.inl t) j =
    A none t j
  new_row : ∀ t j, A' none (Sum.inl t) j = 0
  new_row_pillow : ∀ j, j ≠ 0 → A' none (Sum.inr 0) j = 0
  first : ∀ i x, A' x (Sum.inr i) 0 = if x = none ∨ x = some (Sum.inr i) then 1 else 0
  exchange₁ : ∀ x, A' x (Sum.inr 1) 1 = A' x (Sum.inr 0) 2
  exchange₂ : ∀ x, A' x (Sum.inr 1) 2 = A' x (Sum.inr 0) 1
  turning : ∀ t j, ω' (Sum.inl t) j = ω t j
  turning_first : ∀ i, ω' (Sum.inr i) 0 = 0
  turning_exchange₁ : ω' (Sum.inr 1) 1 = ω' (Sum.inr 0) 2
  turning_exchange₂ : ω' (Sum.inr 1) 2 = ω' (Sum.inr 0) 1

variable {A A' ω ω'}

/-- The sum over the weight of the new edge is `δ` times the old summand. -/
theorem IsZeroTwoData.exists_fibre (h : IsZeroTwoData A A' ω ω') (k : ι ⊕ Fin 2 → ℤ) :
    ∃ u : SummableFamily ℤ ℤ ℤ,
      (∀ z, u z = summand A' (fun _ => 2) 0 ω' (extendWeight k z)) ∧
        u.hsum = if k (Sum.inr 0) = k (Sum.inr 1) then
          summand A (fun _ => 2) 0 ω (mergeWeight k) else 0 := by
  set a := k (Sum.inr 0) with ha
  set b := k (Sum.inr 1) with hb
  set B := argument A' ω' (extendWeight k 0) (Sum.inr 0) 1 with hB
  set C := argument A' ω' (extendWeight k 0) (Sum.inr 0) 2 with hC
  have hrow : ∀ z t j, argument A' ω' (extendWeight k z) (Sum.inl t) j =
      argument A' ω' (extendWeight k 0) (Sum.inl t) j := fun z t j => by
    simp [argument, linearRow, Fintype.sum_option, extendWeight_none, extendWeight_some, h.new_row]
  have hfirst : ∀ z i, argument A' ω' (extendWeight k z) (Sum.inr i) 0 = k (Sum.inr i) + z :=
    fun z i => by
    fin_cases i <;>
      simp [argument, linearRow, Fintype.sum_option,
        extendWeight_none, extendWeight_some, h.first, h.turning_first, add_comm]
  have hrest : ∀ z, argument A' ω' (extendWeight k z) (Sum.inr 0) 1 = B ∧
      argument A' ω' (extendWeight k z) (Sum.inr 0) 2 = C ∧
      argument A' ω' (extendWeight k z) (Sum.inr 1) 1 = C ∧
      argument A' ω' (extendWeight k z) (Sum.inr 1) 2 = B := fun z => by
    simp [hB, hC, argument, linearRow, Fintype.sum_option, extendWeight_none, extendWeight_some,
      h.exchange₁, h.exchange₂, h.turning_exchange₁, h.turning_exchange₂, h.new_row_pillow]
  obtain ⟨t, ht, hsum⟩ := exists_family_symmetricIndex_quadratic B C (b - a)
  set X := negVarPow (∑ e, 2 * k e - 2 * a) * ∏ x : τ,
    symmetricIndex (argument A' ω' (extendWeight k 0) (Sum.inl x) 0)
      (argument A' ω' (extendWeight k 0) (Sum.inl x) 1)
      (argument A' ω' (extendWeight k 0) (Sum.inl x) 2) with hX
  refine ⟨X • SummableFamily.Equiv (Equiv.subRight a) t, fun z => ?_, ?_⟩
  · rw [SummableFamily.smul_apply, SummableFamily.Equiv_toFun, Equiv.subRight_symm_apply, ht]
    show (X * _ : LaurentSeries ℤ) = _
    obtain ⟨r1, r2, r3, r4⟩ := hrest z
    simp only [summand, Fintype.prod_sum_type, Fin.prod_univ_two, hrow, hfirst, r1, r2, r3, r4,
      ← ha, ← hb, zero_add, hX, Fintype.sum_option, extendWeight_none, extendWeight_some]
    rw [symmetricIndex_rev (b + z) C B, symmetricIndex_comm_left B C,
      symmetricIndex_rev C B,
      show b + z = z + a + (b - a) by ring, show a + z = z + a by ring,
      show 2 * z + ∑ e, 2 * k e = (∑ e, 2 * k e - 2 * a) + 2 * (z + a) by ring, negVarPow_add]
    ring
  · rw [SummableFamily.hsum_smul, SummableFamily.hsum_equiv, hsum]
    by_cases hab : a = b
    · rw [if_pos (by omega), if_pos hab, mul_one, hX, summand]
      simp only [zero_add, Fintype.sum_option, Fintype.sum_sum_type, Fin.sum_univ_two, ← ha, ← hb,
        mergeWeight, extendWeight_none, extendWeight_some, argument, linearRow, Int.cast_id,
        h.old_row, h.turning, zero_mul, ← h.split_row, ← hab]
      congr 1
      · congr 1; ring
      · refine Finset.prod_congr rfl fun x _ => ?_
        congr 1 <;> ring
    · rw [if_neg (by omega), if_neg hab, mul_zero]

/-- Over corresponding lattices the two state sums agree. -/
theorem IsZeroTwoData.hsum_eq (h : IsZeroTwoData A A' ω ω')
    {L' : AddSubgroup (Option (ι ⊕ Fin 2) → ℤ)} {L'' : AddSubgroup (ι ⊕ Fin 2 → ℤ)}
    {L : AddSubgroup (Option ι → ℤ)}
    (hres : ∀ w ∈ L', (fun e => w (some e)) ∈ L'')
    (hext : ∀ w ∈ L'', ∃! z, extendWeight w z ∈ L')
    (hdup : ∀ w, duplicateWeight w ∈ L'' ↔ w ∈ L)
    (s' : SummableFamily ℤ ℤ ((Option (ι ⊕ Fin 2) → ℤ) ⧸ L'))
    (s : SummableFamily ℤ ℤ ((Option ι → ℤ) ⧸ L))
    (hs' : ∀ k, s' (QuotientAddGroup.mk k) = summand A' (fun _ => 2) 0 ω' k)
    (hs : ∀ k, s (QuotientAddGroup.mk k) = summand A (fun _ => 2) 0 ω k) :
    s'.hsum = s.hsum := by
  obtain ⟨t, hsum, ht⟩ := exists_projection hres hext s'
  have hneg : ∀ v w : Option ι → ℤ,
      -duplicateWeight v + duplicateWeight w = duplicateWeight (-v + w) := fun v w => by
    funext x; cases x <;> rfl
  let f : (Option ι → ℤ) ⧸ L → (ι ⊕ Fin 2 → ℤ) ⧸ L'' :=
    Quotient.lift (fun w => QuotientAddGroup.mk (duplicateWeight w)) fun v w hvw => by
      rw [QuotientAddGroup.eq, hneg, hdup]
      exact QuotientAddGroup.leftRel_apply.1 hvw
  have hf : Function.Injective f := fun p q hpq => by
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective p
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
    have := QuotientAddGroup.eq.1 hpq
    rw [hneg, hdup] at this
    exact QuotientAddGroup.eq.2 this
  rw [← hsum, ← SummableFamily.hsum_embDomain (s := s) (f := ⟨f, hf⟩)]
  refine congrArg SummableFamily.hsum (SummableFamily.ext fun q => ?_)
  obtain ⟨k, rfl⟩ := QuotientAddGroup.mk_surjective q
  by_cases hk : QuotientAddGroup.mk k ∈ Set.range f
  · obtain ⟨p, hp⟩ := hk
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective p
    rw [← hp]
    show t (QuotientAddGroup.mk (duplicateWeight w)) = (s.embDomain ⟨f, hf⟩) ((⟨f, hf⟩ : _ ↪ _) (QuotientAddGroup.mk w))
    obtain ⟨u, hu, hq⟩ := ht (duplicateWeight w)
    obtain ⟨v, hv, hvsum⟩ := h.exists_fibre (duplicateWeight w)
    have hm : mergeWeight (duplicateWeight w) = w := funext fun x => by cases x <;> rfl
    have huv : u = v := SummableFamily.ext fun z => by rw [hu, hs', hv]
    rw [SummableFamily.embDomain_image, hq, hs, huv, hvsum, hm,
      if_pos (show duplicateWeight w (Sum.inr 0) = duplicateWeight w (Sum.inr 1) from rfl)]
  · obtain ⟨u, hu, hq⟩ := ht k
    obtain ⟨v, hv, hvsum⟩ := h.exists_fibre k
    have huv : u = v := SummableFamily.ext fun z => by rw [hu, hs', hv]
    rw [SummableFamily.embDomain_of_notMem_range _ _ hk, hq, huv, hvsum, if_neg fun hab => hk
      ⟨QuotientAddGroup.mk (mergeWeight k),
        congrArg QuotientAddGroup.mk (duplicateWeight_mergeWeight hab)⟩]

end ThreeDIndex.Moves

end

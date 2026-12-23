import Canon.Other.Proofs.Lemmas.Braid.Closure.Switch
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Reversing pairs of letters

Reversing some letters of a word multiplies its braid on the left by the change of these letters.
The change of two letters with opposite signs and one pair of strands is a product of commutators
of pure braids, and the changes of blocks that come one after the other multiply.

## Main definitions

* `Canon.BraidWord.flipChange`: the factor that reversing letters puts on the left.

## Main results

* `Canon.BraidWord.flipChange_pair_mem_commutator`
* `Canon.BraidWord.exists_ofWord_flipAt_pairs`
-/

noncomputable section

namespace Canon.BraidWord

open BraidGroup

variable {n : ℕ} (w : BraidWord n)

/-- The factor that reversing the letters in `T` puts on the left of the braid. -/
def flipChange (T : Finset (Fin w.length)) : BraidGroup n :=
  ofWord (w.flipAt T) * (ofWord w)⁻¹

theorem ofWord_flipAt_eq (T : Finset (Fin w.length)) :
    ofWord (w.flipAt T) = w.flipChange T * ofWord w := by
  rw [flipChange, inv_mul_cancel_right]

theorem flipAt_empty : w.flipAt ∅ = w :=
  List.ext_getElem (w.length_flipAt ∅) fun i h₁ h₂ => by simp [flipAt]

/-- Words with the same positions have the same permutation. -/
theorem toPerm_ofWord_congr : ∀ {u v : BraidWord n}, u.map Prod.fst = v.map Prod.fst →
    toPerm (ofWord u) = toPerm (ofWord v)
  | [], v, h => by simp [List.map_eq_nil_iff.1 h.symm]
  | (i, b) :: u, [], h => by simp at h
  | (i, b) :: u, (j, b') :: v, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := h
    obtain rfl : i = j := h₁
    rw [ofWord_cons, ofWord_cons, map_mul, map_mul, toPerm_ofWord_congr h₂]
    cases b <;> cases b' <;> simp

theorem map_fst_flipAt (T : Finset (Fin w.length)) :
    (w.flipAt T).map Prod.fst = w.map Prod.fst :=
  List.ext_getElem (by simp [length_flipAt]) fun i h₁ h₂ => by simp [flipAt]

/-- Reversing letters keeps the strands. -/
theorem topOf_flipAt (T : Finset (Fin w.length)) (k : ℕ) (p : Fin n) :
    topOf (w.flipAt T) k p = topOf w k p := by
  unfold topOf
  rw [toPerm_ofWord_congr (v := w.take k) (by rw [List.map_take, List.map_take, map_fst_flipAt])]

/-- The crossing count after reversing letters. -/
theorem crossingLabelSum_flipAt {κ M : Type*} [AddCommGroup M] (G : κ → κ → M)
    (T : Finset (Fin w.length)) (f : Fin n → κ) :
    crossingLabelSum G (w.flipAt T) f = crossingLabelSum G w f -
      ∑ c ∈ T, (if (w.get c).2 then (2 : ℤ) else -2) •
        G (f (topOf w c (left (w.get c).1))) (f (topOf w c (right (w.get c).1))) := by
  classical
  have hT : ∀ g : Fin w.length → M, ∑ c ∈ T, g c = ∑ c, if c ∈ T then g c else 0 := fun g => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [crossingLabelSum_eq_sum, crossingLabelSum_eq_sum, eq_sub_iff_add_eq,
    ← (w.flipEquiv T).sum_comp, hT, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [get_flipEquiv, topOf_flipAt, topOf_flipAt]
  show (if (decide (c ∈ T) ^^ (w.get c).2) then (1 : ℤ) else -1) •
    G (f (topOf w c _)) (f (topOf w c _)) + _ = _
  by_cases hc : c ∈ T
  · rw [if_pos hc, ← add_smul]
    simp only [hc, decide_true, Bool.true_xor]
    cases (w.get c).2 <;> rfl
  · rw [if_neg hc, add_zero]
    simp [hc]

/-- Two letters of opposite signs on one pair of strands change the braid by commutators of pure
braids. -/
theorem flipChange_pair_mem_commutator {c c' : Fin w.length} (hne : c ≠ c')
    (hsign : (w.get c').2 = !(w.get c).2)
    (hpair : s(topOf w c (left (w.get c).1), topOf w c (right (w.get c).1)) =
      s(topOf w c' (left (w.get c').1), topOf w c' (right (w.get c').1))) :
    w.flipChange {c, c'} ∈ ⁅pureBraidGroup n, pureBraidGroup n⁆ := by
  have hpure : toPerm (w.flipChange {c, c'}) = 1 := by
    rw [flipChange, map_mul, map_inv, toPerm_ofWord_congr (w.map_fst_flipAt _), mul_inv_cancel]
  have hcount : ∀ z, crossingCount (w.flipChange {c, c'}) id z = 0 := fun z => by
    have h := crossingCount_mul (w.flipChange {c, c'}) (ofWord w) id z
    rw [← ofWord_flipAt_eq, crossingCount_ofWord, crossingLabelSum_flipAt, hpure,
      Equiv.Perm.coe_one, Function.comp_id, crossingCount_ofWord, Finset.sum_pair hne] at h
    have hz : pairIndicator z (topOf w c' (left (w.get c').1)) (topOf w c' (right (w.get c').1)) =
        pairIndicator z (topOf w c (left (w.get c).1)) (topOf w c (right (w.get c).1)) := by
      rw [pairIndicator, pairIndicator, hpair]
    simp only [id_eq, hz, hsign, smul_eq_mul] at h
    cases hb : (w.get c).2 <;> rw [hb] at h <;>
      simp only [Bool.not_true, Bool.not_false, if_true, Bool.false_eq_true, if_false] at h <;>
      linarith
  have := inv_mul_mem_commutator (p := 1) (q := ⟨w.flipChange {c, c'}, hpure⟩) fun z _ => by
    rw [OneMemClass.coe_one, hcount z]
    exact congrArg Multiplicative.toAdd (map_one (pureCrossingCount id z))
  rwa [inv_one, one_mul] at this

/-- The changes of letters before and after a place multiply. -/
theorem flipChange_union {T T' : Finset (Fin w.length)} (h : ∀ c ∈ T, ∀ c' ∈ T', c < c') :
    w.flipChange (T ∪ T') = w.flipChange T * w.flipChange T' := by
  classical
  obtain ⟨m, hT, hT'⟩ : ∃ m : ℕ, (∀ c ∈ T, (c : ℕ) < m) ∧ ∀ c ∈ T', m ≤ (c : ℕ) := by
    rcases T'.eq_empty_or_nonempty with rfl | hne
    · exact ⟨w.length, fun c _ => c.isLt, by simp⟩
    · exact ⟨(T'.min' hne : ℕ), fun c hc => h c hc _ (T'.min'_mem hne),
        fun c hc => T'.min'_le c hc⟩
  have e₁ : (w.flipAt (T ∪ T')).take m = (w.flipAt T).take m :=
    List.ext_getElem (by simp [length_flipAt]) fun i h₁ h₂ => by
      have hi : i < m := by simp at h₁; omega
      simp only [flipAt, List.getElem_take, List.getElem_ofFn, Finset.mem_union]
      congr 2
      exact decide_eq_decide.2 (or_iff_left fun hc => absurd (hT' _ hc) (not_le.2 hi))
  have e₂ : (w.flipAt (T ∪ T')).drop m = (w.flipAt T').drop m :=
    List.ext_getElem (by simp [length_flipAt]) fun i h₁ h₂ => by
      simp only [flipAt, List.getElem_drop, List.getElem_ofFn, Finset.mem_union]
      congr 2
      exact decide_eq_decide.2 (or_iff_right fun hc => absurd (hT _ hc) (by simp))
  have e₃ : (w.flipAt T').take m = w.take m :=
    List.ext_getElem (by simp [length_flipAt]) fun i h₁ h₂ => by
      have hi : i < m := by simp at h₁; omega
      simp only [flipAt, List.getElem_take, List.getElem_ofFn]
      refine Prod.ext rfl ?_
      rw [decide_eq_false (fun hc => absurd (hT' _ hc) (not_le.2 hi)), Bool.false_xor]
      rfl
  have e₄ : (w.flipAt T).drop m = w.drop m :=
    List.ext_getElem (by simp [length_flipAt]) fun i h₁ h₂ => by
      simp only [flipAt, List.getElem_drop, List.getElem_ofFn]
      refine Prod.ext rfl ?_
      rw [decide_eq_false (fun hc => absurd (hT _ hc) (by simp)), Bool.false_xor]
      rfl
  have hsplit : ∀ u : BraidWord n, ofWord u = ofWord (u.take m) * ofWord (u.drop m) := fun u => by
    rw [← ofWord_append, List.take_append_drop]
  rw [flipChange, flipChange, flipChange, hsplit (w.flipAt (T ∪ T')), hsplit (w.flipAt T),
    hsplit (w.flipAt T'), hsplit w, e₁, e₂, e₃, e₄]
  group

/-- Pairs of letters that come one after the other are changed one by one. -/
theorem exists_ofWord_flipAt_pairs {d : ℕ} (ℓ : Fin d × Bool → Fin w.length)
    (hlt : ∀ i, ℓ (i, false) < ℓ (i, true))
    (hsep : ∀ i j, i ≠ j → ℓ (i, true) < ℓ (j, false) ∨ ℓ (j, true) < ℓ (i, false)) :
    ∃ l : List (Fin d), l.Nodup ∧ (∀ i, i ∈ l) ∧ ∀ U : Finset (Fin d),
      ofWord (w.flipAt ((U ×ˢ (Finset.univ : Finset Bool)).image ℓ)) =
        (l.map fun i => if i ∈ U then w.flipChange {ℓ (i, false), ℓ (i, true)} else 1).prod *
          ofWord w := by
  classical
  set σ := Tuple.sort fun i => ℓ (i, false) with hσ
  refine ⟨List.ofFn σ, List.nodup_ofFn.2 σ.injective,
    fun i => List.mem_ofFn.2 ⟨σ.symm i, σ.apply_symm_apply i⟩, fun U => ?_⟩
  have hord : (List.ofFn σ).Pairwise fun i j => ℓ (i, true) < ℓ (j, false) := by
    refine List.pairwise_ofFn.2 fun a b hab => ?_
    rcases hsep (σ a) (σ b) (σ.injective.ne hab.ne) with h | h
    · exact h
    · exact absurd ((hlt (σ b)).trans h)
        (not_lt.2 (Tuple.monotone_sort (fun i => ℓ (i, false)) hab.le))
  rw [ofWord_flipAt_eq]
  refine congrArg (· * ofWord w) ?_
  suffices H : ∀ l : List (Fin d), l.Pairwise (fun i j => ℓ (i, true) < ℓ (j, false)) →
      w.flipChange (((l.toFinset ∩ U) ×ˢ (Finset.univ : Finset Bool)).image ℓ) =
        (l.map fun i => if i ∈ U then w.flipChange {ℓ (i, false), ℓ (i, true)} else 1).prod by
    rw [← H _ hord, show (List.ofFn σ).toFinset ∩ U = U from Finset.inter_eq_right.2 fun i _ =>
      List.mem_toFinset.2 (List.mem_ofFn.2 ⟨σ.symm i, σ.apply_symm_apply i⟩)]
  intro l hl
  induction l with
  | nil => simp [flipChange, flipAt_empty]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.pairwise_cons.1 hl
    rw [List.map_cons, List.prod_cons, ← ih hl]
    by_cases hiU : i ∈ U
    · rw [if_pos hiU, ← flipChange_union]
      · congr 1
        ext x
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_inter, List.toFinset_cons,
          Finset.mem_insert, List.mem_toFinset, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_singleton, Prod.exists, Bool.exists_bool]
        constructor
        · rintro ⟨j, ⟨⟨rfl | hj, hjU⟩, rfl⟩ | ⟨⟨rfl | hj, hjU⟩, rfl⟩⟩
          exacts [.inl (.inl rfl), .inr ⟨j, .inl ⟨⟨hj, hjU⟩, rfl⟩⟩, .inl (.inr rfl),
            .inr ⟨j, .inr ⟨⟨hj, hjU⟩, rfl⟩⟩]
        · rintro ((rfl | rfl) | ⟨j, ⟨⟨hj, hjU⟩, rfl⟩ | ⟨⟨hj, hjU⟩, rfl⟩⟩)
          exacts [⟨i, .inl ⟨⟨.inl rfl, hiU⟩, rfl⟩⟩, ⟨i, .inr ⟨⟨.inl rfl, hiU⟩, rfl⟩⟩,
            ⟨j, .inl ⟨⟨.inr hj, hjU⟩, rfl⟩⟩, ⟨j, .inr ⟨⟨.inr hj, hjU⟩, rfl⟩⟩]
      · intro c hc c' hc'
        simp only [Finset.mem_image, Finset.mem_product, Finset.mem_inter, List.mem_toFinset,
          Finset.mem_univ, and_true, Prod.exists] at hc'
        obtain ⟨j, r, ⟨hj, -⟩, rfl⟩ := hc'
        have hle : ℓ (j, false) ≤ ℓ (j, r) := by
          cases r
          exacts [le_rfl, (hlt j).le]
        refine lt_of_lt_of_le ?_ hle
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        exacts [(hlt i).trans (hi j hj), hi j hj]
    · rw [if_neg hiU, one_mul, List.toFinset_cons, Finset.insert_inter_of_notMem hiU]

end Canon.BraidWord

end

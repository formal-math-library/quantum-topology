import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagFaces

/-!
# Signed counts of flags

In a finite graded order the signed count `c r` of the flags that end at a face `r` is the only
function that with its values below `r` adds up to one, and the same holds for the flags that
start at a face, with the faces above it. So in an order of simplices the flags that end at a
simplex count to the sign of its dimension, and those that start there to the opposite sign if the
signs of the dimensions of the simplices from it on add up to minus one.

## Main results

* `Canon.sum_neg_one_pow_card_flags_eq`
* `Canon.EndingFlag.sum_last_eq`, `Canon.EndingFlag.sum_first_eq`
-/

noncomputable section

open Finset

namespace Canon

open scoped Classical

variable {ι : Type*} [Fintype ι] {lt : ι → ι → Prop} {ht : ι → ℕ} {m : ℕ}

omit [Fintype ι] in
theorem height_add_le (hht : ∀ r s, lt r s → ht r < ht s) :
    ∀ {k : ℕ} {f : Fin (k + 1) → ι}, IsFlagFor lt f → k ≤ ht (f (Fin.last k))
  | 0, _, _ => Nat.zero_le _
  | k + 1, f, hf => by
    have h : k ≤ ht ((Fin.init f) (Fin.last k)) := height_add_le hht fun j => by
      have := hf j.castSucc
      rwa [Fin.succ_castSucc] at this
    exact Nat.succ_le_of_lt (h.trans_lt (hht _ _ (hf (Fin.last k))))

/-- The flags with one more face that end at `r` extend those that end below `r`. -/
theorem card_flags_succ (k : ℕ) (r : ι) :
    Fintype.card {f : Fin (k + 2) → ι // IsFlagFor lt f ∧ f (Fin.last (k + 1)) = r} =
      ∑ t ∈ univ.filter (lt · r),
        Fintype.card {f : Fin (k + 1) → ι // IsFlagFor lt f ∧ f (Fin.last k) = t} := by
  rw [← Finset.sum_coe_sort, ← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun f => ⟨⟨f.1 (Fin.last k).castSucc, ?_⟩, Fin.init f.1, fun j => ?_, rfl⟩
      invFun := fun g => ⟨Fin.snoc g.2.1 r, fun j => ?_, Fin.snoc_last _ _⟩
      left_inv := fun f => Subtype.ext ?_
      right_inv := fun g => ?_ }
  · exact mem_filter.2 ⟨mem_univ _, by simpa [f.2.2] using f.2.1 (Fin.last k)⟩
  · have := f.2.1 j.castSucc
    rwa [Fin.succ_castSucc] at this
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, g.2.2.2]
      exact (mem_filter.1 g.1.2).2
    · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact g.2.2.1 i
  · exact (congrArg (Fin.snoc (Fin.init f.1)) f.2.2.symm).trans (Fin.snoc_init_self f.1)
  · refine Sigma.subtype_ext (Subtype.ext ?_) (Fin.init_snoc (α := fun _ => ι) r g.2.1)
    show (Fin.snoc g.2.1 r : Fin (k + 2) → ι) (Fin.last k).castSucc = _
    rw [Fin.snoc_castSucc]
    exact g.2.2.2

/-- The signed count of the flags that end at a face is the function that with its values below
adds up to one. -/
theorem sum_neg_one_pow_card_flags_eq (hht : ∀ r s, lt r s → ht r < ht s) (hm : ∀ r, ht r ≤ m)
    {c : ι → ℤ} (hc : ∀ r, c r + ∑ t ∈ univ.filter (lt · r), c t = 1) (r : ι) :
    ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k *
      (Fintype.card {f : Fin (k + 1) → ι // IsFlagFor lt f ∧ f (Fin.last k) = r} : ℤ) = c r := by
  induction hn : ht r using Nat.strong_induction_on generalizing r with
  | _ n ih =>
    have htop : Fintype.card
        {f : Fin (m + 2) → ι // IsFlagFor lt f ∧ f (Fin.last (m + 1)) = r} = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun f => by
        have := (height_add_le hht f.2.1).trans (hm _)
        omega⟩
    have h0 : Fintype.card {f : Fin 1 → ι // IsFlagFor lt f ∧ f (Fin.last 0) = r} = 1 :=
      Fintype.card_eq_one_iff.2 ⟨⟨fun _ => r, Fin.elim0, rfl⟩, fun f => Subtype.ext (funext fun i =>
        (congrArg f.1 (Subsingleton.elim i _)).trans f.2.2)⟩
    have hsum := Finset.sum_range_succ (fun k => (-1 : ℤ) ^ k *
      (Fintype.card {f : Fin (k + 1) → ι // IsFlagFor lt f ∧ f (Fin.last k) = r} : ℤ)) (m + 1)
    rw [Finset.sum_range_succ', htop, h0] at hsum
    simp only [card_flags_succ, Nat.cast_sum, mul_sum, pow_succ, pow_zero, mul_one,
      mul_neg, neg_mul, sum_neg_distrib, Nat.cast_zero, mul_zero, Nat.cast_one, add_zero] at hsum
    rw [Finset.sum_comm] at hsum
    rw [← hsum]
    have he : ∑ t ∈ univ.filter (lt · r), ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k *
        (Fintype.card {f : Fin (k + 1) → ι // IsFlagFor lt f ∧ f (Fin.last k) = t} : ℤ) =
        ∑ t ∈ univ.filter (lt · r), c t :=
      sum_congr rfl fun t ht => ih _ (hn ▸ hht _ _ (mem_filter.1 ht).2) t rfl
    rw [he]
    linarith [hc r]

omit [Fintype ι] in
theorem isFlagFor_flip_comp_rev {k : ℕ} {f : Fin (k + 1) → ι} :
    IsFlagFor (flip lt) (f ∘ Fin.rev) ↔ IsFlagFor lt f := by
  refine ⟨fun h j => ?_, fun h j => ?_⟩
  · have := h (Fin.rev j)
    simpa [flip, Fin.rev_castSucc, Fin.rev_succ] using this
  · simpa [flip, Fin.rev_castSucc, Fin.rev_succ] using h (Fin.rev j)

namespace EndingFlag

variable {q : ι → Prop}

theorem sum_eq_sum_range (φ : ∀ k, (Fin (k + 1) → ι) → Prop) :
    ∑ f : EndingFlag lt q m, (if φ f.deg (f.seq rfl) then (-1 : ℤ) ^ f.deg else 0) =
      ∑ k ∈ range (m + 1), (-1 : ℤ) ^ k * (Fintype.card
        {f : Fin (k + 1) → ι // (IsFlagFor lt f ∧ q (f (Fin.last k))) ∧ φ k f} : ℤ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => (-1 : ℤ) ^ k * (Fintype.card
        {f : Fin (k + 1) → ι // (IsFlagFor lt f ∧ q (f (Fin.last k))) ∧ φ k f} : ℤ))]
  refine (Fintype.sum_sigma (fun f : EndingFlag lt q m =>
    if φ f.deg (f.seq rfl) then (-1 : ℤ) ^ f.deg else 0)).trans (sum_congr rfl fun k _ => ?_)
  show ∑ f : {f : Fin ((k : ℕ) + 1) → ι // IsFlagFor lt f ∧ q (f (Fin.last k))},
    (if φ k f.1 then (-1 : ℤ) ^ (k : ℕ) else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm, ← Fintype.card_subtype]
  congr 2
  exact Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun f => φ k f))

/-- The signed count of the flags ending at a face of `q`. -/
theorem sum_last_eq (hht : ∀ r s, lt r s → ht r < ht s) (hm : ∀ r, ht r ≤ m) {c : ι → ℤ}
    (hc : ∀ r, c r + ∑ t ∈ univ.filter (lt · r), c t = 1) {r : ι} (hr : q r) :
    ∑ f ∈ univ.filter (fun f : EndingFlag lt q m => f.last = r), (-1 : ℤ) ^ f.deg = c r := by
  rw [sum_filter, ← sum_neg_one_pow_card_flags_eq hht hm hc r]
  refine Eq.trans ?_ ((sum_eq_sum_range (lt := lt) (q := q) fun k f => f (Fin.last k) = r).trans
    (sum_congr rfl fun k _ => ?_))
  · exact sum_congr rfl fun f _ => if_congr (by rw [f.seq_last]) rfl rfl
  · congr 2
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun f =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hr⟩, h.2⟩⟩)

/-- The signed count of the flags starting at a face of an upward closed `q`. -/
theorem sum_first_eq [IsTrans ι lt] (hht : ∀ r s, lt r s → ht r < ht s) (hm : ∀ r, ht r ≤ m)
    (hq : ∀ {r s}, q r → lt r s → q s) {c : ι → ℤ}
    (hc : ∀ r, c r + ∑ t ∈ univ.filter (lt r ·), c t = 1) {r : ι} (hr : q r) :
    ∑ f ∈ univ.filter (fun f : EndingFlag lt q m => f.first = r), (-1 : ℤ) ^ f.deg = c r := by
  rw [sum_filter, ← sum_neg_one_pow_card_flags_eq (lt := flip lt) (ht := fun r => m - ht r) (m := m)
    (fun a b h => by
      have h1 : ht b < ht a := hht b a h
      have := hm a
      omega)
    (fun r => Nat.sub_le _ _) hc r]
  refine Eq.trans ?_ ((sum_eq_sum_range (lt := lt) (q := q) fun k f => f 0 = r).trans
      (sum_congr rfl fun k _ => ?_))
  · exact sum_congr rfl fun f _ => if_congr (by rw [f.seq_zero]) rfl rfl
  · congr 2
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr Fin.revPerm (Equiv.refl _))
      fun f => ?_)
    have e : Equiv.arrowCongr Fin.revPerm (Equiv.refl ι) f = f ∘ Fin.rev := rfl
    rw [e, isFlagFor_flip_comp_rev, Function.comp_apply, Fin.rev_last]
    refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
    rcases eq_or_lt_of_le (isFlagFor_iff_liftFun.1 h.1) (Fin.zero_le (Fin.last k)) with e | e
    · rwa [← e, h.2]
    · exact hq (h.2.symm ▸ hr) e

end EndingFlag

end Canon

end

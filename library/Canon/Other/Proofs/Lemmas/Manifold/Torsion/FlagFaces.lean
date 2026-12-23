import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagBlocks

/-!
# The faces of a barycentric subdivision as graded faces

The flags of ordered faces of length at most `m + 1` whose last face lies in an upward closed set
`q` are graded faces. Their incidence numbers are the signs of the boundary of a sequence, and
weights between comparable faces twist them through the first or through the last face of a flag.

## Main definitions

* `Canon.EndingFlag`: the flags that end in a set;
* `Canon.EndingFlag.incidence`: their incidence numbers;

## Main results

* `Canon.EndingFlag.isSquareZero_incidence`
* `Canon.EndingFlag.twist_incidence_first`, `Canon.EndingFlag.twist_incidence_last`
-/

noncomputable section

open Finsupp Finset
open Canon.BasedChainComplex (IsSquareZero IsCocycle twist)

namespace Canon

variable {ι : Type*} {lt : ι → ι → Prop}

theorem isFlagFor_iff_liftFun [IsTrans ι lt] {k : ℕ}
    {f : Fin (k + 1) → ι} : IsFlagFor lt f ↔ ∀ i j, i < j → lt (f i) (f j) := by
  exact (Fin.liftFun_iff_succ lt).symm

/-- A flag of at most `m + 1` faces whose last face lies in `q`. -/
def EndingFlag (lt : ι → ι → Prop) (q : ι → Prop) (m : ℕ) : Type _ :=
  Σ k : Fin (m + 1), {f : Fin (k + 1) → ι // IsFlagFor lt f ∧ q (f (Fin.last k))}

namespace EndingFlag

variable {q : ι → Prop} {m : ℕ}

instance [Fintype ι] : Fintype (EndingFlag lt q m) := by
  classical
  unfold EndingFlag
  infer_instance

/-- The degree of a flag, one less than its number of faces. -/
def deg (r : EndingFlag lt q m) : ℕ :=
  r.1

/-- The faces of a flag of degree `k`. -/
def seq (r : EndingFlag lt q m) {k : ℕ} (h : r.deg = k) : Fin (k + 1) → ι :=
  r.2.1 ∘ Fin.cast (congrArg (· + 1) h.symm)

/-- The first face of a flag. -/
def first (r : EndingFlag lt q m) : ι :=
  r.2.1 0

/-- The last face of a flag. -/
def last (r : EndingFlag lt q m) : ι :=
  r.2.1 (Fin.last _)

theorem deg_le (r : EndingFlag lt q m) : r.deg ≤ m :=
  Nat.lt_succ_iff.1 r.1.isLt

theorem seq_zero (r : EndingFlag lt q m) {k : ℕ} (h : r.deg = k) : r.seq h 0 = r.first := by
  subst h; rfl

theorem seq_last (r : EndingFlag lt q m) {k : ℕ} (h : r.deg = k) :
    r.seq h (Fin.last k) = r.last := by
  subst h; rfl

theorem isFlagFor_seq (r : EndingFlag lt q m) {k : ℕ} (h : r.deg = k) : IsFlagFor lt (r.seq h) := by
  subst h; exact r.2.2.1

theorem mem_last (r : EndingFlag lt q m) : q r.last :=
  r.2.2.2

theorem ext_seq {r s : EndingFlag lt q m} {k : ℕ} (hr : r.deg = k) (hs : s.deg = k)
    (h : r.seq hr = s.seq hs) : r = s := by
  obtain ⟨i, f, hf⟩ := r
  obtain ⟨j, g, hg⟩ := s
  obtain rfl : i = j := Fin.ext (hr.trans hs.symm)
  subst hr
  obtain rfl : f = g := h
  rfl

/-- A sequence that is a flag ending in `q` is one of the faces. -/
theorem exists_seq_eq {k : ℕ} (hk : k ≤ m) {f : Fin (k + 1) → ι} (hf : IsFlagFor lt f)
    (hq : q (f (Fin.last k))) : ∃ (r : EndingFlag lt q m) (h : r.deg = k), r.seq h = f :=
  ⟨⟨⟨k, Nat.lt_succ_iff.2 hk⟩, f, hf, hq⟩, rfl, rfl⟩

open scoped Classical in
/-- The incidence number of two flags: the sign of the dropped place. -/
def incidence (r s : EndingFlag lt q m) : ℤ :=
  if h : s.deg = r.deg + 1 then
    flagBoundary (fun _ _ => (1 : ℤ)) r.deg (single (s.seq h) 1) (r.seq rfl)
  else 0

theorem deg_of_incidence {r s : EndingFlag lt q m} (h : incidence r s ≠ 0) :
    s.deg = r.deg + 1 :=
  not_not.1 fun h' => h (dif_neg h')

theorem incidence_eq {r s : EndingFlag lt q m} {k : ℕ} (hr : r.deg = k) (hs : s.deg = k + 1) :
    incidence r s = flagBoundary (fun _ _ => (1 : ℤ)) k (single (s.seq hs) 1) (r.seq hr) := by
  subst hr
  exact dif_pos hs

/-- A non-zero coefficient of the boundary of a sequence is at one of its faces. -/
theorem exists_succAbove_of_flagBoundary_ne_zero {R : Type*} [CommRing R] {w : ι → ι → R} {k : ℕ}
    {f : Fin (k + 2) → ι} {g : Fin (k + 1) → ι} (h : flagBoundary w k (single f 1) g ≠ 0) :
    ∃ j : Fin (k + 2), g = f ∘ j.succAbove := by
  classical
  by_contra hne
  push Not at hne
  refine h ?_
  have h0 : g ≠ Fin.tail f := fun e => hne 0 (by rw [Fin.succAbove_zero, e]; rfl)
  rw [flagBoundary_single, Finsupp.add_apply, Finsupp.finsetSum_apply,
    single_eq_of_ne h0, zero_add]
  exact Finset.sum_eq_zero fun j _ => single_eq_of_ne (hne j.succ)

theorem exists_of_incidence {r s : EndingFlag lt q m} {k : ℕ} (hr : r.deg = k)
    (hs : s.deg = k + 1) (h : incidence r s ≠ 0) :
    ∃ j : Fin (k + 2), r.seq hr = s.seq hs ∘ j.succAbove :=
  exists_succAbove_of_flagBoundary_ne_zero (incidence_eq hr hs ▸ h)

section Order

variable [IsTrans ι lt]

omit [IsTrans ι lt] in
theorem eq_or_lt_of_le {k : ℕ} {f : Fin (k + 1) → ι} (hf : ∀ i j, i < j → lt (f i) (f j))
    {i j : Fin (k + 1)} (h : i ≤ j) : f i = f j ∨ lt (f i) (f j) :=
  h.eq_or_lt.imp (congrArg f) (hf i j)

/-- The first face of a facet comes after that of the flag, the last one before. -/
theorem first_last_of_incidence {r s : EndingFlag lt q m} (h : incidence r s ≠ 0) :
    (s.first = r.first ∨ lt s.first r.first) ∧ (r.last = s.last ∨ lt r.last s.last) := by
  have hs := deg_of_incidence h
  obtain ⟨j, hj⟩ := exists_of_incidence rfl hs h
  have hf := isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs)
  rw [← r.seq_zero rfl, ← s.seq_zero hs, ← r.seq_last rfl, ← s.seq_last hs, hj]
  exact ⟨eq_or_lt_of_le hf (Fin.zero_le _), eq_or_lt_of_le hf (Fin.le_last _)⟩

/-- The incidence numbers of the flags square to zero. -/
theorem isSquareZero_incidence [Fintype ι] (hq : ∀ {r s}, q r → lt r s → q s) :
    IsSquareZero deg (incidence : EndingFlag lt q m → EndingFlag lt q m → ℤ) := by
  classical
  intro r s h
  set k := r.deg with hk
  have hs : s.deg = k + 1 + 1 := h
  set y := flagBoundary (fun _ _ => (1 : ℤ)) (k + 1) (single (s.seq hs) 1)
  have hzero := congrArg (· (r.seq rfl))
    (flagBoundary_one_flagBoundary_one k (single (s.seq hs) (1 : ℤ)))
  rw [Finsupp.zero_apply] at hzero
  change flagBoundary (fun _ _ => (1 : ℤ)) k y (r.seq rfl) = 0 at hzero
  have hlin : flagBoundary (fun _ _ => (1 : ℤ)) k y (r.seq rfl) =
      ∑ g ∈ y.support, y g * flagBoundary (fun _ _ => (1 : ℤ)) k (single g 1) (r.seq rfl) := by
    conv_lhs => rw [← Finsupp.sum_single y, map_finsuppSum, Finsupp.sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← mul_one (y g), ← smul_eq_mul (y g), ← smul_single, map_smul, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_one]
  rw [hlin] at hzero
  refine Eq.trans (Finset.sum_bij_ne_zero (fun t ht _ => t.seq (Finset.mem_filter.1 ht).2)
    (fun t ht h0 => ?_) (fun t ht _ t' ht' _ e => ext_seq _ _ e) (fun g hg h0 => ?_)
    (fun t ht _ => ?_)) hzero
  · rw [Finsupp.mem_support_iff]
    exact incidence_eq (Finset.mem_filter.1 ht).2 hs ▸ right_ne_zero_of_mul h0
  · obtain ⟨j, rfl⟩ := exists_succAbove_of_flagBoundary_ne_zero (Finsupp.mem_support_iff.1 hg)
    obtain ⟨i, hi⟩ := exists_succAbove_of_flagBoundary_ne_zero (right_ne_zero_of_mul h0)
    have hf := isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs)
    have hg' : ∀ a b, a < b → lt (s.seq hs (j.succAbove a)) (s.seq hs (j.succAbove b)) :=
      fun a b hab => hf _ _ (Fin.strictMono_succAbove j hab)
    have hlast := congrFun hi (Fin.last k)
    rw [r.seq_last] at hlast
    have hq' : q ((s.seq hs ∘ j.succAbove) (Fin.last (k + 1))) := by
      rcases eq_or_lt_of_le (f := s.seq hs ∘ j.succAbove) hg'
        (Fin.le_last (i.succAbove (Fin.last k))) with e | e
      · rw [← e]; exact hlast ▸ r.mem_last
      · exact hq (hlast ▸ r.mem_last) e
    obtain ⟨t, ht, hseq⟩ := exists_seq_eq (lt := lt) (m := m) (by have := s.deg_le; omega)
      (isFlagFor_iff_liftFun.2 hg') hq'
    refine ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩, ?_, hseq⟩
    rw [incidence_eq rfl ht, incidence_eq ht hs, hseq, mul_comm]
    exact h0
  · rw [incidence_eq rfl (Finset.mem_filter.1 ht).2, incidence_eq (Finset.mem_filter.1 ht).2 hs,
      mul_comm]

/-- A face of a flag that starts in an upward closed set starts in it. -/
theorem mem_first_of_incidence {p : ι → Prop} (hp : ∀ {r s}, p r → lt r s → p s)
    {r s : EndingFlag lt q m} (hs : p s.first) (h : incidence r s ≠ 0) : p r.first :=
  ((first_last_of_incidence h).1).elim (fun e => e ▸ hs) (hp hs)

end Order

end EndingFlag

namespace EndingFlag

variable {q : ι → Prop} {m : ℕ} {R : Type*} [CommRing R]
  [IsTrans ι lt]

omit [IsTrans ι lt] in
/-- For weights that are one on equal faces, the coefficient of the weighted boundary of a
sequence whose first two faces differ is the sign times the weight of the two first faces. -/
theorem flagBoundary_single_eq_mul {u : ι → ι → R} (hu : ∀ a, u a a = 1) {k : ℕ}
    {f : Fin (k + 2) → ι} (hf : f 0 ≠ f 1) (g : Fin (k + 1) → ι) :
    flagBoundary u k (single f 1) g =
      ((flagBoundary (fun _ _ => (1 : ℤ)) k (single f 1) g : ℤ) : R) * u (f 0) (g 0) := by
  classical
  simp only [flagBoundary_single, Finsupp.add_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, one_mul]
  by_cases h0 : Fin.tail f = g
  · subst h0
    have hne : ∀ j : Fin (k + 1), f ∘ j.succ.succAbove ≠ Fin.tail f := fun j e => by
      have h := congrFun e 0
      simp only [Function.comp_apply, Fin.succ_succAbove_zero, Fin.tail, Fin.succ_zero_eq_one] at h
      exact hf h
    simp [if_neg (hne _), Fin.tail]
  · simp only [if_neg h0, zero_add]
    rw [Int.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with e
    · rw [← e, Function.comp_apply, Fin.succ_succAbove_zero, hu]
      simp
    · simp

/-- Twisted through the first faces, the incidence numbers are the coefficients of the boundary
with the weight of the first two faces. -/
theorem twist_incidence_first {w : ι → ι → Rˣ} (hw : ∀ r, w r r = 1) (hirr : ∀ r, ¬lt r r)
    {r s : EndingFlag lt q m} {k : ℕ}
    (hr : r.deg = k) (hs : s.deg = k + 1) :
    twist incidence (fun r s => w s.first r.first) r s =
      flagBoundary (fun a b => (w a b : R)) k (single (s.seq hs) 1) (r.seq hr) := by
  have hf := isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs)
  rw [flagBoundary_single_eq_mul (fun a => by simp [hw]) (fun h => hirr (s.seq hs 0) (by
    nth_rw 2 [h]; exact hf 0 1 Fin.zero_lt_one)), twist, incidence_eq hr hs, r.seq_zero, s.seq_zero]

omit [IsTrans ι lt] in
/-- Listing a sequence backwards changes the signs of its boundary by its length. -/
theorem flagBoundary_one_comp_rev {k : ℕ} (f : Fin (k + 2) → ι) (g : Fin (k + 1) → ι) :
    flagBoundary (fun _ _ => (1 : ℤ)) k (single (f ∘ Fin.rev) 1) (g ∘ Fin.rev) =
      (-1) ^ (k + 1) * flagBoundary (fun _ _ => (1 : ℤ)) k (single f 1) g := by
  classical
  have hsum : ∀ (f : Fin (k + 2) → ι) g, flagBoundary (fun _ _ => (1 : ℤ)) k (single f 1) g =
      ∑ j : Fin (k + 2), if f ∘ j.succAbove = g then (-1 : ℤ) ^ (j : ℕ) else 0 := fun f g => by
    rw [Fin.sum_univ_succ]
    simp [flagBoundary_single, Finsupp.single_apply, Fin.succAbove_zero, Fin.tail_def,
      Function.comp_def]
  rw [hsum, hsum, Finset.mul_sum, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcomp : (f ∘ Fin.rev) ∘ (Fin.rev j).succAbove = (f ∘ j.succAbove) ∘ Fin.rev :=
    funext fun i => by simp [Fin.rev_succAbove]
  rw [Fin.revPerm_apply, hcomp, mul_ite, mul_zero]
  refine ite_congr (propext Fin.rev_surjective.injective_comp_right.eq_iff) (fun _ => ?_)
      fun _ => rfl
  have h := Fin.val_rev j
  have hj := j.isLt
  rw [← pow_add, show k + 1 + (j : ℕ) = (Fin.rev j : ℕ) + 2 * (j : ℕ) by omega, pow_add, pow_mul]
  simp

/-- Twisted through the last faces, the incidence numbers are up to the sign of the length the
coefficients of the boundary of the flags listed from their last faces. -/
theorem twist_incidence_last {w : ι → ι → Rˣ} (hw : ∀ r, w r r = 1) (hirr : ∀ r, ¬lt r r)
    {r s : EndingFlag lt q m} {k : ℕ}
    (hr : r.deg = k) (hs : s.deg = k + 1) :
    twist incidence (fun r s => w r.last s.last) r s =
      (-1) ^ (k + 1) * flagBoundary (fun a b => (w b a : R)) k
        (single (s.seq hs ∘ Fin.rev) 1) (r.seq hr ∘ Fin.rev) := by
  have hf := isFlagFor_iff_liftFun.1 (s.isFlagFor_seq hs)
  rw [flagBoundary_single_eq_mul (fun a => by simp [hw]) (fun h => hirr (s.seq hs (Fin.rev 1))
      (by
        have h' : s.seq hs (Fin.rev 0) = s.seq hs (Fin.rev 1) := h
        nth_rw 2 [← h']
        exact hf _ _ (Fin.rev_lt_rev.2 Fin.zero_lt_one))),
    flagBoundary_one_comp_rev, twist, incidence_eq hr hs]
  simp only [Function.comp_apply, Fin.rev_zero, r.seq_last, s.seq_last, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end EndingFlag

end Canon

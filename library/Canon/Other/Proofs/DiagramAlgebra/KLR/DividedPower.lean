import Canon.Other.Proofs.DiagramAlgebra.KLR.Grading
import Canon.Other.Proofs.Lemmas.Algebra.NilHecke

/-!
# The divided power idempotents

In `R(m i)`, whose only colour sequence is `i i ⋯ i`, let `τ_{w₀}` be the crossing of the longest
permutation and `x^δ = x 0 ^ (m-1) * x 1 ^ (m-2) * ⋯`. Then `τ_{w₀} * x^δ` is an idempotent of
degree `0`; it cuts out the projective module of the divided power `θ_i^(m)`.
-/

noncomputable section

namespace Canon.KLR

universe u v

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  (i : I) (m : ℕ)

/-- The only colour sequence of weight `m i`. -/
def Seq.const : Seq (Finsupp.single i m) :=
  ⟨List.replicate m i, by rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton]; rfl⟩

@[simp] lemma Seq.const_val : (Seq.const i m).1 = List.replicate m i := rfl

variable {i m}

lemma Seq.eq_const (s : Seq (Finsupp.single i m)) : s = Seq.const i m := by
  refine Seq.ext (List.eq_replicate_iff.2 ⟨?_, fun a ha => ?_⟩)
  · rw [Seq.length_eq, size, Finsupp.toMultiset_single]; simp
  · have h : a ∈ Finsupp.toMultiset (Finsupp.single i m) := s.2 ▸ Multiset.mem_coe.2 ha
    rw [Finsupp.toMultiset_single, Multiset.nsmul_singleton] at h
    exact Multiset.eq_of_mem_replicate h

lemma e_const : e P (Seq.const i m) = 1 := by
  rw [← sum_e P, Fintype.sum_eq_single (Seq.const i m) fun s hs => absurd (Seq.eq_const s) hs]

@[simp] lemma size_single : size (Finsupp.single i m) = m := by
  simp [size, Finsupp.toMultiset_single]

lemma Seq.const_val_eq {a : ℕ} (h : a + 1 < m) :
    (Seq.const i m).1 = List.replicate a i ++ i :: i :: List.replicate (m - a - 2) i := by
  rw [Seq.const_val, show i :: i :: List.replicate (m - a - 2) i =
    List.replicate (m - a - 2 + 2) i from rfl, ← List.replicate_add]
  congr 1
  omega

lemma tau_mul_self (a : ℕ) :
    tau P (Finsupp.single i m) a * tau P _ a = 0 := by
  rcases lt_or_ge (a + 1) m with h | h
  · simpa [e_const, P.Q_self] using tau_sq P (Seq.const_val_eq h) (List.length_replicate).symm
  · simp [tau_out P (ν := Finsupp.single i m) (a := a) (by simpa using h)]

lemma tau_braid (a : ℕ) :
    tau P (Finsupp.single i m) a * tau P _ (a + 1) * tau P _ a =
      tau P _ (a + 1) * tau P _ a * tau P _ (a + 1) := by
  rcases lt_or_ge (a + 2) m with h | h
  · have hs : (Seq.const i m).1 =
        List.replicate a i ++ i :: i :: i :: List.replicate (m - a - 3) i := by
      rw [Seq.const_val, show i :: i :: i :: List.replicate (m - a - 3) i =
        List.replicate (m - a - 3 + 3) i from rfl, ← List.replicate_add]
      congr 1
      omega
    simpa [e_const, P.Q_self, sub_eq_zero] using braid P hs (List.length_replicate).symm
  · simp [tau_out P (ν := Finsupp.single i m) (a := a + 1) (by simpa using h)]

lemma tau_mul_x_self {a : ℕ} (h : a + 1 < m) :
    tau P (Finsupp.single i m) a * x P _ a = x P _ (a + 1) * tau P _ a + 1 := by
  classical
  have h' := tau_mul_x_left P (Seq.const_val_eq (i := i) h) (List.length_replicate).symm
  rw [if_pos rfl, e_const, mul_one, sub_eq_iff_eq_add] at h'
  rw [h', add_comm]

lemma x_mul_tau_self {a : ℕ} (h : a + 1 < m) :
    x P (Finsupp.single i m) a * tau P _ a = tau P _ a * x P _ (a + 1) + 1 := by
  classical
  have h' := x_mul_tau_left P (Seq.const_val_eq (i := i) h) (List.length_replicate).symm
  rw [if_pos rfl, e_const, mul_one, sub_eq_iff_eq_add] at h'
  rw [h', add_comm]

/-- The crossings and dots of `R(m i)` satisfy the nilHecke relations. -/
lemma nilHeckeRelations :
    NilHeckeRelations m (tau P (Finsupp.single i m)) (x P (Finsupp.single i m)) where
  sq a _ := tau_mul_self P a
  braid a _ := tau_braid P a
  far a b h _ := tau_mul_tau P h
  dots a b _ _ := x_mul_x P a b
  dot_far a b _ _ h h' := tau_mul_x P h h'
  dot_cross a h := by rw [x_mul_tau_self P h]; abel
  cross_dot a h := by rw [tau_mul_x_self P h]; abel

lemma tau_mem_degreePiece_single (a : ℕ) :
    tau P (Finsupp.single i m) a ∈ degreePiece P _ (-D.dot i i) := by
  rcases lt_or_ge (a + 1) m with h | h
  · have ht := tau_mul_e_mem_degreePiece P a (Seq.const i m)
    simpa [e_const, crossingDegree, h, (Nat.lt_succ_self a).trans h, -CartanDatum.dot_self] using ht
  · simp [tau_out P (ν := Finsupp.single i m) (a := a) (by simpa using h)]

lemma x_mem_degreePiece_single (a : ℕ) :
    x P (Finsupp.single i m) a ∈ degreePiece P _ (D.dot i i) := by
  rcases lt_or_ge a m with h | h
  · have hx := x_mul_e_mem_degreePiece P a (Seq.const i m)
    simpa [e_const, dotDegree, h, -CartanDatum.dot_self] using hx
  · simp [x_out P (ν := Finsupp.single i m) (a := a) (by simpa using h)]

lemma longestWord_mem_degreePiece (n : ℕ) :
    longestWord (tau P (Finsupp.single i m)) n ∈
      degreePiece P _ (-D.dot i i * ∑ a ∈ Finset.range n, (a : ℤ)) := by
  induction n with
  | zero => simpa [longestWord] using SetLike.GradedOne.one_mem (A := degreePiece P _)
  | succ n ih =>
    have hd (j : ℕ) : descendingWord (tau P (Finsupp.single i m)) j ∈
        degreePiece P _ (-D.dot i i * j) := by
      induction j with
      | zero => simpa [descendingWord] using SetLike.GradedOne.one_mem (A := degreePiece P _)
      | succ j ihj =>
        have h := SetLike.GradedMul.mul_mem (tau_mem_degreePiece_single P j) ihj
        rw [descendingWord]
        convert h using 2
        push_cast
        ring
    rw [longestWord, Finset.sum_range_succ, mul_add]
    exact SetLike.GradedMul.mul_mem ih (hd n)

lemma staircase_mem_degreePiece (n : ℕ) :
    staircase (x P (Finsupp.single i m)) n ∈
      degreePiece P _ (D.dot i i * ∑ a ∈ Finset.range n, (a : ℤ)) := by
  induction n with
  | zero => simpa [staircase] using SetLike.GradedOne.one_mem (A := degreePiece P _)
  | succ n ih =>
    have hd (j : ℕ) : initialProduct (x P (Finsupp.single i m)) j ∈
        degreePiece P _ (D.dot i i * j) := by
      induction j with
      | zero => simpa [initialProduct] using SetLike.GradedOne.one_mem (A := degreePiece P _)
      | succ j ihj =>
        have h := SetLike.GradedMul.mul_mem ihj (x_mem_degreePiece_single P j)
        rw [initialProduct]
        convert h using 2
        push_cast
        ring
    rw [staircase, Finset.sum_range_succ, mul_add, add_comm]
    exact SetLike.GradedMul.mul_mem (hd n) ih

variable (i m)

/-- The idempotent `ψ(e_{i,m})` of `R(m i)` (Khovanov–Lauda, §2.2): the crossing of the longest
permutation on the left of the dots `x 0 ^ (m-1) * x 1 ^ (m-2) * ⋯ * x (m-2)`, the reflection of
`e_{i,m}`. The left projective module of the divided power is cut out by it. -/
def dividedPowerIdempotent : KLRAlgebra P (Finsupp.single i m) :=
  longestWord (tau P (Finsupp.single i m)) m * staircase (x P (Finsupp.single i m)) m

lemma dividedPowerIdempotent_mul_self :
    dividedPowerIdempotent P i m * dividedPowerIdempotent P i m =
      dividedPowerIdempotent P i m :=
  (nilHeckeRelations P).isIdempotentElem

lemma dividedPowerIdempotent_mem_degreePiece :
    dividedPowerIdempotent P i m ∈ degreePiece P _ 0 := by
  have h := SetLike.GradedMul.mul_mem (longestWord_mem_degreePiece P (i := i) (m := m) m)
    (staircase_mem_degreePiece P m)
  rwa [← add_mul, neg_add_cancel, zero_mul] at h

end Canon.KLR

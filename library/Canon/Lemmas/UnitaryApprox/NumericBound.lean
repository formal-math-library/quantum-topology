import Canon.Lemmas.UnitaryApprox.Numeric

/-!
# The growth of the numbers of a numeric word

The numeric matrix of a word (`UnitaryApprox.numWord`) is a product of matrices of Gaussian
integers, each written by four natural numbers, with one shared denominator. This file bounds
the natural numbers that occur in it: if all the numbers of the matrices of the letters are less
than `2 ^ s`, then all the numbers of the matrix of a word `w` are less than
`2 ^ ((s + c) * w.length + 1)`, where `4 * card ι ≤ 2 ^ c` (`UnitaryApprox.numWord_below`). So
the number of binary digits of these numbers grows linearly with the length of the word.

The bound follows the sums of the numbers along the rows: the sum of the four numbers of a
product of two Gaussian integers is the product of the sums
(`Complexity.NatGauss.total_mul`), so the largest sum of a row of a product of two matrices is
at most the product of the largest sums of their rows (`UnitaryApprox.NumMat.RowBound.mul`).

## Main definitions

* `Complexity.NatGauss.total`: the sum of the four numbers.
* `Complexity.NatGauss.Below`, `UnitaryApprox.NumMat.Below`: all the numbers are less than a
  bound.
* `UnitaryApprox.NumMat.RowBound`: the sums of the numbers of the rows are at most a bound.

## Main results

* `UnitaryApprox.rowBound_numWord`: the rows of the numeric matrix of a word.
* `UnitaryApprox.numWord_below`: the numbers of the numeric matrix of a word.
-/

namespace Complexity

namespace NatGauss

/-- The sum of the four numbers that write a Gaussian integer. -/
def total (z : NatGauss) : ℕ :=
  z.1 + z.2.1 + z.2.2.1 + z.2.2.2

/-- The four zeros have the sum zero. -/
theorem total_zero : (0 : NatGauss).total = 0 :=
  rfl

/-- The sum of the four numbers of a sum in the product of four copies of the natural numbers
is the sum of the two sums. -/
theorem total_add' (z w : NatGauss) : (z + w).total = z.total + w.total := by
  simp only [total, Prod.fst_add, Prod.snd_add]
  omega

/-- The sum of the four numbers of a finite sum is the sum of the sums. -/
theorem total_sum {κ : Type*} (s : Finset κ) (f : κ → NatGauss) :
    (∑ i ∈ s, f i).total = ∑ i ∈ s, (f i).total := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, total_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, total_add', ih]

/-- The sum of the four numbers of a product is the product of the two sums. -/
theorem total_mul (z w : NatGauss) : (z.mul w).total = z.total * w.total := by
  simp only [total, mul]
  ring

/-- All four numbers that write a Gaussian integer are less than `B`. -/
def Below (z : NatGauss) (B : ℕ) : Prop :=
  z.1 < B ∧ z.2.1 < B ∧ z.2.2.1 < B ∧ z.2.2.2 < B

/-- Four numbers less than a bound are less than every larger bound. -/
theorem Below.mono {z : NatGauss} {B B' : ℕ} (h : z.Below B) (hB : B ≤ B') : z.Below B' :=
  ⟨h.1.trans_le hB, h.2.1.trans_le hB, h.2.2.1.trans_le hB, h.2.2.2.trans_le hB⟩

/-- If the sum of the four numbers is less than `B`, each of them is. -/
theorem below_of_total_lt {z : NatGauss} {B : ℕ} (h : z.total < B) : z.Below B := by
  unfold total at h
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- The sum of four numbers less than `B` is at most `4 * B`. -/
theorem Below.total_le {z : NatGauss} {B : ℕ} (h : z.Below B) : z.total ≤ 4 * B := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold total
  omega

/-- The four numbers are less than `2 ^ e` exactly if each has at most `e` binary digits. -/
theorem below_two_pow_iff {z : NatGauss} {e : ℕ} :
    z.Below (2 ^ e) ↔ z.1.size ≤ e ∧ z.2.1.size ≤ e ∧ z.2.2.1.size ≤ e ∧ z.2.2.2.size ≤ e := by
  simp only [Below, Nat.size_le]

end NatGauss

end Complexity

open Complexity

namespace UnitaryApprox

variable {ι : Type}

/-- The sum of all the numbers of the numerators of each row of a numeric matrix is at most
`r`. -/
def NumMat.RowBound [Fintype ι] (A : NumMat ι) (r : ℕ) : Prop :=
  ∀ i, ∑ k, (A.1 i k).total ≤ r

/-- The rows of the numeric identity matrix have the sum one. -/
theorem NumMat.rowBound_one [Fintype ι] [DecidableEq ι] : (NumMat.one : NumMat ι).RowBound 1 := by
  intro i
  have h : ∀ k, ((NumMat.one : NumMat ι).1 i k).total = if i = k then 1 else 0 := by
    intro k
    change (if i = k then NatGauss.ofNat 1 else (0 : NatGauss)).total = _
    split_ifs <;> rfl
  simp [h]

/-- The sums of the rows of a product of two numeric matrices are at most the product of the
bounds for the two matrices. -/
theorem NumMat.RowBound.mul [Fintype ι] {A B : NumMat ι} {r r' : ℕ} (hA : A.RowBound r)
    (hB : B.RowBound r') : (A.mul B).RowBound (r * r') := by
  intro i
  change ∑ k, (∑ j, (A.1 i j).mul (B.1 j k)).total ≤ r * r'
  simp only [NatGauss.total_sum, NatGauss.total_mul]
  rw [Finset.sum_comm]
  calc ∑ j, ∑ k, (A.1 i j).total * (B.1 j k).total
      = ∑ j, (A.1 i j).total * ∑ k, (B.1 j k).total := by simp only [Finset.mul_sum]
    _ ≤ ∑ j, (A.1 i j).total * r' :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hB j)
    _ = (∑ j, (A.1 i j).total) * r' := (Finset.sum_mul _ _ _).symm
    _ ≤ r * r' := Nat.mul_le_mul_right _ (hA i)

/-- **The rows of a numeric word.** If the sums of the rows of the numeric matrices of the
letters are at most `r`, the sums of the rows of the numeric matrix of a word `w` are at most
`r ^ w.length`. -/
theorem rowBound_numWord [Fintype ι] [DecidableEq ι] {α : Type*} {gen : α → NumMat ι} {r : ℕ}
    (hgen : ∀ a, (gen a).RowBound r) (w : List α) :
    (numWord gen w).RowBound (r ^ w.length) := by
  have key : ∀ (w : List α) (S : NumMat ι) (r₀ : ℕ), S.RowBound r₀ →
      (w.foldl (fun S a => S.mul (gen a)) S).RowBound (r₀ * r ^ w.length) := by
    intro w
    induction w with
    | nil =>
      intro S r₀ h
      simpa using h
    | cons a w ih =>
      intro S r₀ h
      rw [List.foldl_cons, List.length_cons, pow_succ', ← mul_assoc]
      exact ih _ _ (h.mul (hgen a))
  simpa [numWord] using key w NumMat.one 1 NumMat.rowBound_one

/-- All the natural numbers of a numeric matrix, the four numbers of every numerator and the
denominator, are less than `B`. -/
def NumMat.Below (A : NumMat ι) (B : ℕ) : Prop :=
  (∀ i k, (A.1 i k).Below B) ∧ A.2 < B

/-- The numbers of a numeric matrix that are less than a bound are less than every larger
bound. -/
theorem NumMat.Below.mono {A : NumMat ι} {B B' : ℕ} (h : A.Below B) (hB : B ≤ B') :
    A.Below B' :=
  ⟨fun i k => (h.1 i k).mono hB, h.2.trans_le hB⟩

/-- The sums of the rows of a numeric matrix whose numbers are less than `B` are at most
`card ι * (4 * B)`. -/
theorem NumMat.Below.rowBound [Fintype ι] {A : NumMat ι} {B : ℕ} (h : A.Below B) :
    A.RowBound (Fintype.card ι * (4 * B)) := by
  intro i
  calc ∑ k, (A.1 i k).total ≤ ∑ _k : ι, 4 * B :=
      Finset.sum_le_sum fun k _ => (h.1 i k).total_le
    _ = Fintype.card ι * (4 * B) := by simp

/-- The numbers of a numeric matrix are less than `B` if the sums of its rows and its
denominator are. -/
theorem NumMat.RowBound.below_of_lt [Fintype ι] {A : NumMat ι} {r B : ℕ} (h : A.RowBound r)
    (hr : r < B) (hden : A.2 < B) : A.Below B := by
  refine ⟨fun i k => NatGauss.below_of_total_lt ?_, hden⟩
  calc (A.1 i k).total ≤ ∑ k, (A.1 i k).total :=
      Finset.single_le_sum (f := fun k => (A.1 i k).total) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    _ ≤ r := h i
    _ < B := hr

/-- The sums of the rows of a numeric matrix whose numbers are less than `2 ^ s` are at most
`2 ^ (s + c)`, if `4 * card ι ≤ 2 ^ c`. -/
theorem NumMat.Below.rowBound_two_pow [Fintype ι] {A : NumMat ι} {s c : ℕ}
    (hc : 4 * Fintype.card ι ≤ 2 ^ c) (h : A.Below (2 ^ s)) : A.RowBound (2 ^ (s + c)) := by
  intro i
  refine (h.rowBound i).trans ?_
  calc Fintype.card ι * (4 * 2 ^ s) = 4 * Fintype.card ι * 2 ^ s := by ring
    _ ≤ 2 ^ c * 2 ^ s := Nat.mul_le_mul_right _ hc
    _ = 2 ^ (s + c) := by rw [pow_add, mul_comm]

/-- **The numbers of a numeric word.** If all the numbers of the numeric matrices of the letters
are less than `2 ^ s` and `4 * card ι ≤ 2 ^ c`, then all the numbers of the numeric matrix of a
word `w` are less than `2 ^ ((s + c) * w.length + 1)`. -/
theorem numWord_below [Fintype ι] [DecidableEq ι] {α : Type*} {gen : α → NumMat ι} {s c : ℕ}
    (hc : 4 * Fintype.card ι ≤ 2 ^ c) (hgen : ∀ a, (gen a).Below (2 ^ s)) (w : List α) :
    (numWord gen w).Below (2 ^ ((s + c) * w.length + 1)) := by
  have h := rowBound_numWord (fun a => (hgen a).rowBound_two_pow hc) w
  rw [← pow_mul] at h
  refine h.below_of_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)) ?_
  rw [numWord_snd]
  calc (w.map fun a => (gen a).2).prod ≤ (2 ^ s) ^ (w.map fun a => (gen a).2).length := by
        refine List.prod_le_pow_card _ _ fun x hx => ?_
        obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
        exact (hgen a).2.le
    _ = 2 ^ (s * w.length) := by rw [List.length_map, ← pow_mul]
    _ ≤ 2 ^ ((s + c) * w.length) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (Nat.le_add_right s c))
    _ < 2 ^ ((s + c) * w.length + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)

/-- The numbers of the numeric matrix of a beginning of a word obey the bound for the whole
word: they are less than `2 ^ ((s + c) * w.length + 1)`. -/
theorem numWord_take_below [Fintype ι] [DecidableEq ι] {α : Type*} {gen : α → NumMat ι}
    {s c : ℕ} (hc : 4 * Fintype.card ι ≤ 2 ^ c) (hgen : ∀ a, (gen a).Below (2 ^ s))
    (w : List α) (i : ℕ) :
    (numWord gen (w.take i)).Below (2 ^ ((s + c) * w.length + 1)) :=
  (numWord_below hc hgen (w.take i)).mono
    (Nat.pow_le_pow_right (by norm_num)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (List.length_take_le' i w)) 1))

end UnitaryApprox

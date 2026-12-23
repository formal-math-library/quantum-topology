import Canon.Lemmas.Complexity.PolyTime.NatGauss
import Canon.Lemmas.UnitaryApprox.Frobenius
import Mathlib.Analysis.Complex.Norm

/-!
# Exact arithmetic for the approximation of unitary matrices

The machine that approximates special unitary matrices by words computes with natural numbers
only. A Gaussian integer is written by four natural numbers (`Complexity.NatGauss`), so that sums
and products need no subtraction. A matrix with Gaussian rational entries is written by its
numerators and one shared denominator (`UnitaryApprox.NumMat`), the matrix of a word by the
product of such matrices (`UnitaryApprox.numWord`), and the squared Frobenius distance of two
such matrices by three natural numbers `(P, N, Q)`, for `(P - N) / Q ^ 2`
(`UnitaryApprox.sqCost`, `UnitaryApprox.costVal`), compared by cross multiplication
(`UnitaryApprox.costLE`).

The file also states when a complex number is approximated in polynomial time in this
arithmetic (`UnitaryApprox.IsApproxComputable`).

## Main results

* `Complexity.NatGauss.val_sum`, `Complexity.NatGauss.normSq_val`: finite sums and the squared
  absolute value of Gaussian integers written by natural numbers.
* `UnitaryApprox.NumMat.val_mul`, `UnitaryApprox.val_numWord`: the value of a product is the
  product of the values.
* `UnitaryApprox.costVal_sqCost`: the value of the cost is the sum of the squared absolute values
  of the entries of the difference.
* `UnitaryApprox.costVal_le_iff`: the comparison of costs by cross multiplication is the
  comparison of their values.
-/

namespace Complexity

namespace NatGauss

/-- The four zeros stand for the number zero. -/
theorem val_zero : (0 : NatGauss).val = 0 := by
  apply Complex.ext <;> simp [val]

/-- The sum in the product of four copies of the natural numbers stands for the sum. -/
theorem val_add' (z w : NatGauss) : (z + w).val = z.val + w.val :=
  val_add z w

/-- A finite sum in the product of four copies of the natural numbers stands for the sum. -/
theorem val_sum {κ : Type*} (s : Finset κ) (f : κ → NatGauss) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, val_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, val_add', ih]

/-- The sum of the squares of the four numbers: the positive part of the squared absolute
value. -/
def sqPos (z : NatGauss) : ℕ :=
  z.1 * z.1 + z.2.2.1 * z.2.2.1 + (z.2.1 * z.2.1 + z.2.2.2 * z.2.2.2)

/-- Twice the products of the numbers that are subtracted from each other: the negative part of
the squared absolute value. -/
def sqNeg (z : NatGauss) : ℕ :=
  2 * (z.1 * z.2.2.1) + 2 * (z.2.1 * z.2.2.2)

/-- The squared absolute value of the Gaussian integer that four numbers stand for is the
difference of its positive and negative parts. -/
theorem normSq_val (z : NatGauss) :
    Complex.normSq z.val = (z.sqPos : ℝ) - (z.sqNeg : ℝ) := by
  rw [Complex.normSq_apply, re_val, im_val]
  simp only [sqPos, sqNeg, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

end NatGauss

end Complexity

open Complexity

namespace UnitaryApprox

/-! ### Numbers approximated in polynomial time -/

/-- The complex number `z` is approximated in polynomial time: some function sends each `p`,
given in unary, to four natural numbers and a positive denominator such that the quotient of the
Gaussian integer by the denominator is within `2⁻ᵖ` of `z`, and is computed in time polynomial
in `p`. -/
def IsApproxComputable (z : ℂ) : Prop :=
  ∃ f : ℕ → NatGauss × ℕ, PolyTime (fun l : List Unit => f l.length) ∧
    ∀ p, 0 < (f p).2 ∧ ‖(f p).1.val / ((f p).2 : ℂ) - z‖ ≤ 2⁻¹ ^ p

/-! ### Matrices with one shared denominator -/

variable {ι : Type}

/-- A matrix of Gaussian rationals: the numerators, each written by four natural numbers, and
one denominator. -/
abbrev NumMat (ι : Type) : Type := (ι → ι → NatGauss) × ℕ

/-- The complex matrix written by numerators and a shared denominator. -/
noncomputable def NumMat.val (A : NumMat ι) : Matrix ι ι ℂ :=
  Matrix.of fun i k => (A.1 i k).val / (A.2 : ℂ)

/-- The entries of the matrix written by numerators and a shared denominator. -/
theorem NumMat.val_apply (A : NumMat ι) (i k : ι) : A.val i k = (A.1 i k).val / (A.2 : ℂ) :=
  rfl

/-- The identity matrix with the denominator one. -/
def NumMat.one [DecidableEq ι] : NumMat ι :=
  (fun i k => if i = k then NatGauss.ofNat 1 else 0, 1)

/-- The identity matrix with the denominator one writes the identity matrix. -/
theorem NumMat.val_one [DecidableEq ι] : (NumMat.one : NumMat ι).val = 1 := by
  ext i k
  rw [NumMat.val_apply, Matrix.one_apply]
  by_cases h : i = k <;> simp [NumMat.one, h, NatGauss.val_ofNat, NatGauss.val_zero]

/-- The product of two matrices with shared denominators: the numerators are multiplied as
matrices and the denominators as numbers. -/
def NumMat.mul [Fintype ι] (A B : NumMat ι) : NumMat ι :=
  (fun i k => ∑ j, (A.1 i j).mul (B.1 j k), A.2 * B.2)

/-- The product of two matrices with shared denominators writes the product. -/
theorem NumMat.val_mul [Fintype ι] (A B : NumMat ι) : (A.mul B).val = A.val * B.val := by
  ext i k
  rw [NumMat.val_apply, Matrix.mul_apply]
  simp only [NumMat.mul, NumMat.val_apply, NatGauss.val_sum, NatGauss.val_mul, Nat.cast_mul,
    Finset.sum_div, div_mul_div_comm]

/-- The numeric matrix of a word: the product of the numeric matrices of its letters, from the
left to the right. -/
def numWord [Fintype ι] [DecidableEq ι] {α : Type*} (gen : α → NumMat ι) (w : List α) :
    NumMat ι :=
  w.foldl (fun S a => S.mul (gen a)) NumMat.one

/-- The numeric matrix of a word writes the product of the matrices of its letters. -/
theorem val_numWord [Fintype ι] [DecidableEq ι] {α : Type*} (gen : α → NumMat ι)
    (w : List α) : (numWord gen w).val = (w.map fun a => (gen a).val).prod := by
  have key : ∀ (w : List α) (S : NumMat ι), (w.foldl (fun S a => S.mul (gen a)) S).val =
      S.val * (w.map fun a => (gen a).val).prod := by
    intro w
    induction w with
    | nil => intro S; simp
    | cons a w ih =>
      intro S
      rw [List.foldl_cons, ih, NumMat.val_mul, List.map_cons, List.prod_cons, Matrix.mul_assoc]
  rw [numWord, key, NumMat.val_one, Matrix.one_mul]

/-- The denominator of the numeric matrix of a word is the product of the denominators of its
letters. -/
theorem numWord_snd [Fintype ι] [DecidableEq ι] {α : Type*} (gen : α → NumMat ι)
    (w : List α) : (numWord gen w).2 = (w.map fun a => (gen a).2).prod := by
  have key : ∀ (w : List α) (S : NumMat ι),
      (w.foldl (fun S a => S.mul (gen a)) S).2 = S.2 * (w.map fun a => (gen a).2).prod := by
    intro w
    induction w with
    | nil => intro S; simp
    | cons a w ih =>
      intro S
      rw [List.foldl_cons, ih, List.map_cons, List.prod_cons]
      simp only [NumMat.mul, Nat.mul_assoc]
  rw [numWord, key]
  simp [NumMat.one]

/-- The denominator of the numeric matrix of a word is positive when those of the letters
are. -/
theorem numWord_snd_pos [Fintype ι] [DecidableEq ι] {α : Type*} {gen : α → NumMat ι}
    (hgen : ∀ a, 0 < (gen a).2) (w : List α) : 0 < (numWord gen w).2 := by
  rw [numWord_snd]
  refine List.prod_pos fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact hgen a

/-! ### The squared Frobenius distance -/

/-- The numerator of the difference of two entries over the product of the denominators. -/
def diffNum (A B : NumMat ι) (i k : ι) : NatGauss :=
  ((NatGauss.ofNat B.2).mul (A.1 i k)).add ((NatGauss.ofNat A.2).mul (B.1 i k)).neg

/-- The numerator of the difference of two entries stands for the difference of the cross
products. -/
theorem val_diffNum (A B : NumMat ι) (i k : ι) :
    (diffNum A B i k).val = (B.2 : ℂ) * (A.1 i k).val - (A.2 : ℂ) * (B.1 i k).val := by
  rw [diffNum, NatGauss.val_add, NatGauss.val_neg, NatGauss.val_mul, NatGauss.val_mul,
    NatGauss.val_ofNat, NatGauss.val_ofNat, sub_eq_add_neg]

/-- The cost of two numeric matrices: three natural numbers `(P, N, Q)` such that
`(P - N) / Q ^ 2` is the sum of the squared absolute values of the entries of the difference. -/
def sqCost [Fintype ι] (A B : NumMat ι) : ℕ × ℕ × ℕ :=
  (∑ i, ∑ k, (diffNum A B i k).sqPos, ∑ i, ∑ k, (diffNum A B i k).sqNeg, A.2 * B.2)

/-- The real number `(P - N) / Q ^ 2` written by a cost `(P, N, Q)`. -/
noncomputable def costVal (c : ℕ × ℕ × ℕ) : ℝ :=
  ((c.1 : ℝ) - (c.2.1 : ℝ)) / (c.2.2 : ℝ) ^ 2

/-- The comparison of two costs by cross multiplication. -/
def costLE (c c' : ℕ × ℕ × ℕ) : Bool :=
  decide (c.1 * (c'.2.2 * c'.2.2) + c'.2.1 * (c.2.2 * c.2.2) ≤
    c'.1 * (c.2.2 * c.2.2) + c.2.1 * (c'.2.2 * c'.2.2))

/-- The denominator of the cost of two numeric matrices is the product of their denominators. -/
theorem sqCost_snd_snd [Fintype ι] (A B : NumMat ι) : (sqCost A B).2.2 = A.2 * B.2 :=
  rfl

/-- The value of the cost of two numeric matrices with positive denominators is the sum of the
squared absolute values of the entries of the difference of the matrices they write. -/
theorem costVal_sqCost [Fintype ι] (A B : NumMat ι) (hA : 0 < A.2) (hB : 0 < B.2) :
    costVal (sqCost A B) = ∑ i, ∑ k, Complex.normSq ((A.val - B.val) i k) := by
  have hA' : (A.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hA.ne'
  have hB' : (B.2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hB.ne'
  have hentry : ∀ i k, Complex.normSq ((A.val - B.val) i k) =
      (((diffNum A B i k).sqPos : ℝ) - ((diffNum A B i k).sqNeg : ℝ)) /
        ((A.2 : ℝ) * (B.2 : ℝ)) ^ 2 := by
    intro i k
    have e : (A.val - B.val) i k =
        (diffNum A B i k).val / (((A.2 : ℝ) * (B.2 : ℝ) : ℝ) : ℂ) := by
      rw [Matrix.sub_apply, NumMat.val_apply, NumMat.val_apply, val_diffNum]
      push_cast
      field_simp
    rw [e, Complex.normSq_div, Complex.normSq_ofReal, NatGauss.normSq_val]
    ring
  simp only [hentry]
  rw [costVal]
  simp only [sqCost, Nat.cast_sum, Nat.cast_mul]
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_div]

/-- The comparison of two costs with positive denominators by cross multiplication is the
comparison of their values. -/
theorem costVal_le_iff {c c' : ℕ × ℕ × ℕ} (hc : 0 < c.2.2) (hc' : 0 < c'.2.2) :
    costVal c ≤ costVal c' ↔ costLE c c' = true := by
  have h : (0 : ℝ) < (c.2.2 : ℝ) ^ 2 := by positivity
  have h' : (0 : ℝ) < (c'.2.2 : ℝ) ^ 2 := by positivity
  rw [costVal, costVal, div_le_div_iff₀ h h', costLE, decide_eq_true_iff,
    ← @Nat.cast_le ℝ]
  push_cast
  constructor <;> intro H <;> nlinarith

end UnitaryApprox

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-!
# The powers of a full twist at a root of unity

Kashaev's invariants of a double twist knot pair two vectors, one for each band.  The vector of a
band with `r` full twists is `v r`, where `v 0` is the first unit vector and one more twist is the
triangular matrix with the entries `(-1)ⁱ q ^ (i (i + 1) / 2) [j choose i]_q`.  For generic `q` this
matrix has distinct eigenvalues.  At `q = exp (2 π i / N)` the eigenvalues meet in pairs, and the
matrix is multiplication by the Gaussian `exp (π i (x - (N - 1) / 2)² / N)`, up to a constant, on
functions of `x` known to first order at the integers.  So each coordinate of `v r` is a sum of
derivatives at the integers, in which `r` occurs in the exponent of the Gaussian alone.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.twistEntry`: the entries of the matrix of a full twist.
* `KashaevVolumeConjecture.TwistKnots.bandTerm`, `bandSum`: the terms and the sum for a band.

## Main results

* `KashaevVolumeConjecture.TwistKnots.doubleZero_twistedProduct`: the matrix as a multiplication.
* `KashaevVolumeConjecture.TwistKnots.eq_bandSum`: the coordinates of `v r` as sums of derivatives.
* `KashaevVolumeConjecture.TwistKnots.norm_sum_mul_conj`: the pairing of two bands.
-/

noncomputable section

open Complex Finset

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ}

section Algebra

variable {K : Type*} [Field K] {q X : K}

/-- The symbol `(q)ₙ = (1 - q) ⋯ (1 - qⁿ)`. -/
def qSymbol (q : K) (n : ℕ) : K := ∏ m ∈ range n, (1 - q ^ (m + 1))

/-- The entry `(-1)ⁱ q ^ (i (i + 1) / 2) (q)ⱼ / ((q)ᵢ (q)ⱼ₋ᵢ)` of the matrix of a full twist. -/
def twistEntry (q : K) (j i : ℕ) : K :=
  (-1) ^ i * q ^ (i + 1).choose 2 * qSymbol q j / (qSymbol q i * qSymbol q (j - i))

/-- The factor `(1 - qᵐ / X) (1 - qᵐ⁺¹ X)`. -/
def pairFactor (q X : K) (m : ℕ) : K := (1 - q ^ m * X⁻¹) * (1 - q ^ (m + 1) * X)

/-- The product of the factors from `j + 1` to `N - 1`. -/
def tailProduct (N : ℕ) (q X : K) (j : ℕ) : K := ∏ m ∈ Ico (j + 1) N, pairFactor q X m

/-- The image of the products under the matrix of a full twist. -/
def twistedProduct (N : ℕ) (q X : K) (j : ℕ) : K :=
  ∑ i ∈ range (j + 1), twistEntry q j i * (qSymbol q i ^ 2 * tailProduct N q X i)

/-- The recursion of the symbol. -/
theorem qSymbol_succ (q : K) (n : ℕ) : qSymbol q (n + 1) = qSymbol q n * (1 - q ^ (n + 1)) :=
  prod_range_succ _ _

/-- A power of a primitive root with an exponent between `0` and `N` is not one. -/
theorem one_sub_pow_ne_zero (hq : IsPrimitiveRoot q N) {n : ℕ} (h0 : n ≠ 0) (h : n < N) :
    1 - q ^ n ≠ 0 :=
  sub_ne_zero.2 (hq.pow_ne_one_of_pos_of_lt h0 h).symm

/-- The symbols of a primitive root of order `N` do not vanish below `N`. -/
theorem qSymbol_ne_zero (hq : IsPrimitiveRoot q N) {n : ℕ} (h : n < N) : qSymbol q n ≠ 0 :=
  prod_ne_zero_iff.2 fun _ hm =>
    one_sub_pow_ne_zero hq (Nat.succ_ne_zero _) (by rw [mem_range] at hm; omega)

/-- The first column of the matrix of a full twist consists of ones. -/
theorem twistEntry_zero {j : ℕ} (h : qSymbol q j ≠ 0) : twistEntry q j 0 = 1 := by
  rw [twistEntry, Nat.sub_zero, show qSymbol q 0 = 1 from prod_range_zero _]
  simpa using div_self h

/-- The last row of the matrix is constant. -/
theorem twistEntry_last {M i : ℕ} (hq : IsPrimitiveRoot q (M + 1)) (hi : i ≤ M) :
    twistEntry q M i = 1 := by
  have h : ∀ i ≤ M, (-1) ^ i * q ^ (i + 1).choose 2 * qSymbol q M =
      qSymbol q i * qSymbol q (M - i) := by
    intro i
    induction i with
    | zero => simp [qSymbol]
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show i + 1 + d - i = d + 1 by omega, qSymbol_succ q d] at h1
      rw [Nat.add_sub_cancel_left, qSymbol_succ q i, Nat.choose_succ_succ' (i + 1),
        Nat.choose_one_right]
      have h2 := hq.pow_eq_one
      have h3 : q ^ (i + 1) * q ^ (d + 1) = 1 := by rw [← h2, ← pow_add]; ring_nf
      linear_combination -q ^ (i + 1) * h1 + qSymbol q i * qSymbol q d * h3
  rw [twistEntry, h i hi, div_self (mul_ne_zero (qSymbol_ne_zero hq (by omega))
    (qSymbol_ne_zero hq (by omega)))]

/-- A product is the next one times its first factor. -/
theorem tailProduct_eq {i : ℕ} (h : i + 1 < N) :
    tailProduct N q X i = pairFactor q X (i + 1) * tailProduct N q X (i + 1) :=
  prod_eq_prod_Ico_succ_bot h _

/-- A factor in terms of an earlier one. -/
theorem pairFactor_eq (hX : X ≠ 0) (i d : ℕ) :
    pairFactor q X (i + d) =
      (1 - q ^ d) * (1 - q ^ (2 * i + d + 1)) + q ^ d * pairFactor q X i := by
  rw [pairFactor, pairFactor]
  field_simp
  ring

/-- The images for `k + 1` and for `k` differ by a factor, up to a term that does not depend on
`k`. -/
theorem pairFactor_mul_twistedProduct (hq : IsPrimitiveRoot q N) (hX : X ≠ 0) {k : ℕ}
    (hk : k + 1 < N) :
    pairFactor q X (k + 1) * twistedProduct N q X (k + 1) =
      (1 - q ^ (k + 1)) ^ 2 * twistedProduct N q X k +
        q ^ (k + 1) * (pairFactor q X 0 * tailProduct N q X 0) := by
  set f : ℕ → K := fun i => twistEntry q (k + 1) i * qSymbol q i ^ 2 * (1 - q ^ (k + 1 - i)) *
    (1 - q ^ (k + 1 + i + 1)) * tailProduct N q X i with hf
  set g : ℕ → K := fun i => twistEntry q (k + 1) i * qSymbol q i ^ 2 * q ^ (k + 1 - i) *
    (pairFactor q X i * tailProduct N q X i) with hg
  have h1 : ∀ i ∈ range (k + 1 + 1), pairFactor q X (k + 1) *
      (twistEntry q (k + 1) i * (qSymbol q i ^ 2 * tailProduct N q X i)) = f i + g i := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i ≤ k + 1 by omega)
    simp only [hf, hg]
    rw [hd, pairFactor_eq hX, Nat.add_sub_cancel_left]
    ring
  have h2 : ∀ i ∈ range (k + 1), f i + g (i + 1) =
      (1 - q ^ (k + 1)) ^ 2 * (twistEntry q k i * (qSymbol q i ^ 2 * tailProduct N q X i)) := by
    intro i hi
    rw [mem_range] at hi
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show i ≤ k by omega)
    subst hd
    simp only [hf, hg]
    rw [← tailProduct_eq (by omega), twistEntry, twistEntry, twistEntry,
      show i + d + 1 - i = d + 1 by omega, show i + d + 1 - (i + 1) = d by omega,
      Nat.add_sub_cancel_left, qSymbol_succ, qSymbol_succ, qSymbol_succ,
      Nat.choose_succ_succ' (i + 1), Nat.choose_one_right, pow_add q (i + 1)]
    have h1 := qSymbol_ne_zero hq (show i < N by omega)
    have h2 := qSymbol_ne_zero hq (show d < N by omega)
    have h3 := one_sub_pow_ne_zero hq (Nat.succ_ne_zero i) (by omega)
    have h4 := one_sub_pow_ne_zero hq (Nat.succ_ne_zero d) (by omega)
    rw [Nat.succ_eq_add_one] at h3 h4
    field_simp
    ring
  have hf0 : f (k + 1) = 0 := by simp [hf]
  have hg0 : g 0 = q ^ (k + 1) * (pairFactor q X 0 * tailProduct N q X 0) := by
    simp only [hg, twistEntry_zero (qSymbol_ne_zero hq hk), qSymbol, range_zero, prod_empty,
      one_pow, one_mul, Nat.sub_zero]
  rw [twistedProduct, mul_sum, sum_congr rfl h1, sum_add_distrib, sum_range_succ f,
    sum_range_succ' g, hf0, hg0, add_zero, ← add_assoc, ← sum_add_distrib, sum_congr rfl h2,
    ← mul_sum, twistedProduct]

/-- The product that closes the sum over the last row. -/
def boundaryProduct (N : ℕ) (q X : K) (i : ℕ) : K :=
  (∏ m ∈ Ico i N, (1 - q ^ m * X⁻¹)) * ∏ m ∈ Ico (i + 1) (N + 1), (1 - q ^ (m + 1) * X)

/-- The recursion of the product that closes the sum over the last row. -/
theorem boundaryProduct_eq {i : ℕ} (h : i < N) : boundaryProduct N q X i =
    (1 - q ^ i * X⁻¹) * (1 - q ^ (i + 2) * X) * boundaryProduct N q X (i + 1) := by
  rw [boundaryProduct, prod_eq_prod_Ico_succ_bot h,
    prod_eq_prod_Ico_succ_bot (by omega : i + 1 < N + 1), boundaryProduct]
  ring

/-- The products in terms of those that close the sum over the last row. -/
theorem tailProduct_mul (hq : q ^ N = 1) {i : ℕ} (h : i < N) :
    tailProduct N q X i * (1 - q * X) = (1 - q ^ (i + 2) * X) * boundaryProduct N q X (i + 1) := by
  have h1 : ∏ m ∈ Ico (i + 1) (N + 1), (1 - q ^ (m + 1) * X) =
      (∏ m ∈ Ico (i + 1) N, (1 - q ^ (m + 1) * X)) * (1 - q * X) := by
    rw [prod_Ico_succ_top (by omega), pow_succ q N, hq, one_mul]
  rw [prod_eq_prod_Ico_succ_bot (by omega)] at h1
  simp only [tailProduct, pairFactor, prod_mul_distrib, boundaryProduct]
  linear_combination -(∏ m ∈ Ico (i + 1) N, (1 - q ^ m * X⁻¹)) * h1

/-- The shifted products in terms of those that close the sum over the last row. -/
theorem tailProduct_shift_mul (hq : q ^ N = 1) (hq0 : q ≠ 0) (hX : X ≠ 0) {i : ℕ} (h : i < N) :
    tailProduct N q (q * X) i * (1 - q * X) =
      -(q * X) * ((1 - q ^ i * X⁻¹) * boundaryProduct N q X (i + 1)) := by
  have h1 : (∏ m ∈ Ico (i + 1) N, (1 - q ^ m * (q * X)⁻¹)) * (1 - (q * X)⁻¹) =
      (1 - q ^ i * X⁻¹) * ∏ m ∈ Ico (i + 1) N, (1 - q ^ m * X⁻¹) := by
    rw [← prod_eq_prod_Ico_succ_bot h (fun m => 1 - q ^ m * X⁻¹)]
    have := prod_Ico_succ_top (show i + 1 ≤ N by omega) (fun m => 1 - q ^ m * (q * X)⁻¹)
    rw [hq, one_mul] at this
    rw [← this, ← prod_Ico_add' _ i N 1]
    refine prod_congr rfl fun m _ => ?_
    field_simp
    ring
  have h2 : ∏ m ∈ Ico (i + 1) N, (1 - q ^ (m + 1) * (q * X)) =
      ∏ m ∈ Ico (i + 1 + 1) (N + 1), (1 - q ^ (m + 1) * X) := by
    rw [← prod_Ico_add' _ (i + 1) N 1]
    exact prod_congr rfl fun m _ => by ring
  simp only [tailProduct, pairFactor, prod_mul_distrib, boundaryProduct, h2]
  have h3 : 1 - q * X = -(q * X) * (1 - (q * X)⁻¹) := by
    field_simp
    ring
  rw [h3]
  linear_combination -(q * X) * (∏ m ∈ Ico (i + 1 + 1) (N + 1), (1 - q ^ (m + 1) * X)) * h1

/-- The sum over the last row. -/
def lastSum (N : ℕ) (q X : K) : K := ∑ i ∈ range N, qSymbol q i ^ 2 * tailProduct N q X i

/-- The difference equation of the sum over the last row. -/
theorem lastSum_shift (hq : q ^ N = 1) (hN : N ≠ 0) (hX : X ≠ 0) :
    (1 - q * X) ^ 2 * (lastSum N q (q * X) + q * X * lastSum N q X) =
      -(q * X * (1 + q * X) * boundaryProduct N q X 0) := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp [hN] at hq
  have h : ∀ i ∈ range N, (1 - q * X) ^ 2 * (qSymbol q i ^ 2 * tailProduct N q (q * X) i +
      q * X * (qSymbol q i ^ 2 * tailProduct N q X i)) =
      q * X * (1 + q * X) * (qSymbol q (i + 1) ^ 2 * boundaryProduct N q X (i + 1) -
        qSymbol q i ^ 2 * boundaryProduct N q X i) := by
    intro i hi
    rw [mem_range] at hi
    have h1 := tailProduct_mul (X := X) hq hi
    have h2 := tailProduct_shift_mul hq hq0 hX hi
    rw [boundaryProduct_eq hi, qSymbol_succ]
    have h3 : (1 - q * X) ^ 2 * (qSymbol q i ^ 2 * tailProduct N q (q * X) i +
      q * X * (qSymbol q i ^ 2 * tailProduct N q X i)) = (1 - q * X) * qSymbol q i ^ 2 *
        (tailProduct N q (q * X) i * (1 - q * X) +
          q * X * (tailProduct N q X i * (1 - q * X))) := by
      ring
    rw [h3, h1, h2]
    field_simp
    ring
  rw [lastSum, lastSum, mul_sum, ← sum_add_distrib, mul_sum, sum_congr rfl h, ← mul_sum,
    sum_range_sub (fun i => qSymbol q i ^ 2 * boundaryProduct N q X i)]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [qSymbol_succ, hq]
  simp [qSymbol]

/-- The product whose differences are the terms without Gaussian. -/
def primitiveProduct (N : ℕ) (q X : K) (j : ℕ) : K :=
  ∏ m ∈ Ico (j + 1) (N + 1), (1 - q ^ m * X⁻¹) * (1 - q ^ m * X)

/-- The differences of the primitive products are the terms without Gaussian. -/
theorem primitiveProduct_shift_sub (hq : q ^ N = 1) (hq0 : q ≠ 0) (hX : X ≠ 0) {j : ℕ}
    (h : j < N) : primitiveProduct N q (q * X) j - primitiveProduct N q X j =
      -((1 - q ^ j) * (q * X - X⁻¹) * tailProduct N q X j) := by
  have h1 : ∏ m ∈ Ico (j + 1) (N + 1), (1 - q ^ m * (q * X)⁻¹) =
      (1 - q ^ j * X⁻¹) * ∏ m ∈ Ico (j + 1) N, (1 - q ^ m * X⁻¹) := by
    rw [← prod_eq_prod_Ico_succ_bot h (fun m => 1 - q ^ m * X⁻¹), ← prod_Ico_add' _ j N 1]
    refine prod_congr rfl fun m _ => ?_
    field_simp
    ring
  have h2 : ∏ m ∈ Ico (j + 1) (N + 1), (1 - q ^ m * (q * X)) =
      (∏ m ∈ Ico (j + 1) N, (1 - q ^ (m + 1) * X)) * (1 - q * X) := by
    rw [prod_Ico_succ_top (by omega), hq, one_mul]
    exact congrArg₂ _ (prod_congr rfl fun m _ => by ring) rfl
  have h3 : ∏ m ∈ Ico (j + 1) (N + 1), (1 - q ^ m * X⁻¹) =
      (∏ m ∈ Ico (j + 1) N, (1 - q ^ m * X⁻¹)) * (1 - X⁻¹) := by
    rw [prod_Ico_succ_top (by omega), hq, one_mul]
  have h4 : ∏ m ∈ Ico (j + 1) (N + 1), (1 - q ^ m * X) =
      (1 - q ^ (j + 1) * X) * ∏ m ∈ Ico (j + 1) N, (1 - q ^ (m + 1) * X) := by
    rw [prod_eq_prod_Ico_succ_bot (by omega), ← prod_Ico_add' _ (j + 1) N 1]
  simp only [primitiveProduct, tailProduct, pairFactor, prod_mul_distrib]
  rw [h1, h2, h3, h4]
  ring

end Algebra

section Jets

variable {f g : ℂ → ℂ} {a : ℂ}

/-- The function vanishes at `a` together with its derivative. -/
def DoubleZero (f : ℂ → ℂ) (a : ℂ) : Prop := f a = 0 ∧ HasDerivAt f 0 a

/-- The difference of two functions with a double zero has a double zero. -/
theorem DoubleZero.sub (hf : DoubleZero f a) (hg : DoubleZero g a) :
    DoubleZero (fun x => f x - g x) a :=
  ⟨by simp [hf.1, hg.1], by simpa using hf.2.fun_sub hg.2⟩

/-- A differentiable factor keeps a double zero. -/
theorem DoubleZero.mul_left (hf : DoubleZero f a) (hg : DifferentiableAt ℂ g a) :
    DoubleZero (fun x => g x * f x) a :=
  ⟨by simp [hf.1], by simpa [hf.1] using hg.hasDerivAt.fun_mul hf.2⟩

/-- A factor that does not vanish can be removed from a function with a double zero. -/
theorem DoubleZero.of_mul_left (h : DoubleZero (fun x => g x * f x) a)
    (hg : DifferentiableAt ℂ g a) (hf : DifferentiableAt ℂ f a) (h0 : g a ≠ 0) :
    DoubleZero f a := by
  have h1 : f a = 0 := (mul_eq_zero.1 h.1).resolve_left h0
  have h2 := (hg.hasDerivAt.fun_mul hf.hasDerivAt).unique h.2
  rw [h1, mul_zero, zero_add] at h2
  exact ⟨h1, (mul_eq_zero.1 h2).resolve_left h0 ▸ hf.hasDerivAt⟩

/-- The product of two functions that vanish has a double zero. -/
theorem doubleZero_mul (hf : DifferentiableAt ℂ f a) (hg : DifferentiableAt ℂ g a) (hf0 : f a = 0)
    (hg0 : g a = 0) : DoubleZero (fun x => f x * g x) a :=
  ⟨by simp [hf0], by simpa [hf0, hg0] using hf.hasDerivAt.fun_mul hg.hasDerivAt⟩

end Jets

/-- The exponential `exp (2 π i x / N)`, of period `N`. -/
def unitExp (N : ℕ) (x : ℂ) : ℂ := exp (2 * Real.pi * I * x / N)

/-- The root of unity `exp (2 π i / N)`. -/
def unitRoot (N : ℕ) : ℂ := exp (2 * Real.pi * I / N)

/-- The exponential of a sum. -/
theorem unitExp_add (x y : ℂ) : unitExp N (x + y) = unitExp N x * unitExp N y := by
  rw [unitExp, unitExp, unitExp, ← exp_add]
  ring_nf

/-- The exponential has no zero. -/
theorem unitExp_ne_zero (x : ℂ) : unitExp N x ≠ 0 := exp_ne_zero _

/-- The exponential at the opposite point is the inverse. -/
theorem unitExp_neg (x : ℂ) : unitExp N (-x) = (unitExp N x)⁻¹ := by
  rw [unitExp, unitExp, ← exp_neg]
  ring_nf

/-- The values at the natural numbers are the powers of the root of unity. -/
theorem unitExp_natCast (k : ℕ) : unitExp N k = unitRoot N ^ k := by
  rw [unitExp, unitRoot, ← exp_nat_mul]
  ring_nf

/-- The value at one is the root of unity. -/
theorem unitExp_one : unitExp N 1 = unitRoot N := by simp [unitExp, unitRoot]

/-- The exponential is entire. -/
theorem differentiable_unitExp (N : ℕ) : Differentiable ℂ (unitExp N) := by
  unfold unitExp
  fun_prop

/-- The derivative of the exponential. -/
theorem hasDerivAt_unitExp (N : ℕ) (x : ℂ) :
    HasDerivAt (unitExp N) (2 * Real.pi * I / N * unitExp N x) x := by
  have h := (((hasDerivAt_id x).const_mul (2 * Real.pi * I)).div_const (N : ℂ)).cexp
  refine h.congr_deriv ?_
  rw [unitExp, id, mul_one, mul_comm]

/-- The root of unity is primitive. -/
theorem isPrimitiveRoot_unitRoot (hN : N ≠ 0) : IsPrimitiveRoot (unitRoot N) N :=
  isPrimitiveRoot_exp N hN

/-- The first half of a factor is entire in the exponent. -/
theorem differentiable_one_sub_inv (N m : ℕ) :
    Differentiable ℂ fun x => 1 - unitRoot N ^ m * (unitExp N x)⁻¹ :=
  ((differentiable_unitExp N).fun_inv unitExp_ne_zero).const_mul _ |>.const_sub _

/-- The second half of a factor is entire in the exponent. -/
theorem differentiable_one_sub (N m : ℕ) :
    Differentiable ℂ fun x => 1 - unitRoot N ^ m * unitExp N x :=
  (differentiable_unitExp N).const_mul _ |>.const_sub _

/-- The products are entire in the exponent. -/
theorem differentiable_tailProduct (N j : ℕ) :
    Differentiable ℂ fun x => tailProduct N (unitRoot N) (unitExp N x) j :=
  Differentiable.fun_finsetProd fun m _ =>
    (differentiable_one_sub_inv N m).fun_mul (differentiable_one_sub N (m + 1))

/-- The products are invariant under `X ↦ 1 / (q X)`. -/
theorem tailProduct_reflect {K : Type*} [Field K] {q X : K} (hq : q ≠ 0) (j : ℕ) :
    tailProduct N q (q * X)⁻¹ j = tailProduct N q X j := by
  refine prod_congr rfl fun m _ => ?_
  have h : q ^ (m + 1) * (q * X)⁻¹ = q ^ m * X⁻¹ := by
    rw [mul_inv, pow_succ]
    field_simp
  rw [pairFactor, pairFactor, inv_inv, h]
  ring

/-- The Gaussian with the values `(-1)ᵃ q ^ (a (a + 1) / 2)`. -/
def gaussExp (N : ℕ) (x : ℂ) : ℂ := exp (Real.pi * I * x * (x - (N - 1)) / N)

/-- The Gaussian has no zero. -/
theorem gaussExp_ne_zero (x : ℂ) : gaussExp N x ≠ 0 := exp_ne_zero _

/-- The Gaussian is entire. -/
theorem differentiable_gaussExp (N : ℕ) : Differentiable ℂ (gaussExp N) := by
  unfold gaussExp
  fun_prop

/-- The value of the Gaussian at zero. -/
theorem gaussExp_zero : gaussExp N 0 = 1 := by simp [gaussExp]

/-- The Gaussian at the next integer. -/
theorem gaussExp_add_one (hN : N ≠ 0) (x : ℂ) :
    gaussExp N (x + 1) = -(unitRoot N * unitExp N x) * gaussExp N x := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [neg_mul, ← neg_one_mul, ← exp_neg_pi_mul_I, unitRoot, unitExp, gaussExp, gaussExp, ← exp_add,
    ← exp_add, ← exp_add]
  congr 1
  field_simp
  ring

/-- The Gaussian is symmetric about `(N - 1) / 2`. -/
theorem gaussExp_reflect (x : ℂ) : gaussExp N (N - 1 - x) = gaussExp N x := by
  rw [gaussExp, gaussExp]
  ring_nf

/-- The exponential under the reflection about `(N - 1) / 2`. -/
theorem unitExp_reflect (hN : N ≠ 0) (x : ℂ) :
    unitExp N (N - 1 - x) = (unitRoot N * unitExp N x)⁻¹ := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [unitRoot, unitExp, unitExp, ← exp_add, ← exp_neg, exp_eq_exp_iff_exists_int]
  refine ⟨1, ?_⟩
  field_simp
  push_cast
  ring

/-- The boundary term has a double zero. -/
theorem doubleZero_boundaryProduct {a : ℕ} (ha : a + 1 < N) :
    DoubleZero (fun x => boundaryProduct N (unitRoot N) (unitExp N x) 0) a := by
  have hq := isPrimitiveRoot_unitRoot (show N ≠ 0 by omega)
  have hq0 : unitRoot N ≠ 0 := exp_ne_zero _
  refine doubleZero_mul
    (Differentiable.fun_finsetProd fun m _ => differentiable_one_sub_inv N m).differentiableAt
    (Differentiable.fun_finsetProd fun m _ => differentiable_one_sub N (m + 1)).differentiableAt
    (prod_eq_zero (i := a) (by simp; omega) ?_)
    (prod_eq_zero (i := N - 1 - a) (by simp; omega) ?_)
  · rw [unitExp_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq0), sub_self]
  · rw [unitExp_natCast, ← pow_add, show N - 1 - a + 1 + a = N by omega, hq.pow_eq_one, sub_self]

/-- The sum over the last row is a constant multiple of the Gaussian, to first order at each
integer. -/
theorem doubleZero_lastSum {M a : ℕ} (ha : a ≤ M) :
    DoubleZero (fun x => lastSum (M + 1) (unitRoot (M + 1)) (unitExp (M + 1) x) -
      gaussExp (M + 1) x * qSymbol (unitRoot (M + 1)) M ^ 2) a := by
  set N := M + 1 with hN
  have hN0 : N ≠ 0 := Nat.succ_ne_zero M
  have hq := isPrimitiveRoot_unitRoot hN0
  have hq0 : unitRoot N ≠ 0 := exp_ne_zero _
  set q := unitRoot N
  have hG : Differentiable ℂ fun x => lastSum N q (unitExp N x) :=
    Differentiable.fun_sum fun i _ => (differentiable_tailProduct N i).const_mul _
  set φ : ℂ → ℂ := fun x => (gaussExp N x)⁻¹ * lastSum N q (unitExp N x) with hφ
  have hφd : Differentiable ℂ φ :=
    ((differentiable_gaussExp N).fun_inv gaussExp_ne_zero).fun_mul hG
  have hstep : ∀ b : ℕ, b + 1 < N → DoubleZero (fun x => φ (x + 1) - φ x) b := by
    intro b hb
    have h1 : DoubleZero (fun x => (1 - q * unitExp N x) ^ 2 * (φ (x + 1) - φ x)) b := by
      have h2 := (doubleZero_boundaryProduct hb).mul_left
        (g := fun x => (gaussExp N x)⁻¹ * (1 + q * unitExp N x))
        (((differentiable_gaussExp N).fun_inv gaussExp_ne_zero).fun_mul
          (((differentiable_unitExp N).const_mul q).const_add 1)).differentiableAt
      refine cast (congrArg (fun f => DoubleZero f (b : ℂ)) (funext fun x => ?_)) h2
      have h3 := lastSum_shift hq.pow_eq_one hN0 (unitExp_ne_zero (N := N) x)
      have h4 : unitExp N (x + 1) = q * unitExp N x := by
        rw [unitExp_add, unitExp_one, mul_comm]
      simp only [hφ]
      rw [gaussExp_add_one hN0, h4]
      have h5 : (q * unitExp N x)⁻¹ * (q * unitExp N x) = 1 :=
        inv_mul_cancel₀ (mul_ne_zero hq0 (unitExp_ne_zero x))
      rw [neg_mul, inv_neg, mul_inv]
      linear_combination (gaussExp N x)⁻¹ * (q * unitExp N x)⁻¹ * h3 -
        (gaussExp N x)⁻¹ * ((1 - q * unitExp N x) ^ 2 * lastSum N q (unitExp N x) +
          (1 + q * unitExp N x) * boundaryProduct N q (unitExp N x) 0) * h5
    refine h1.of_mul_left ?_
      ((hφd.comp (differentiable_id.add_const 1)).sub hφd).differentiableAt ?_
    · exact (((differentiable_unitExp N).const_mul q).const_sub 1 |>.pow 2).differentiableAt
    · rw [unitExp_natCast, ← pow_succ']
      exact pow_ne_zero _ (one_sub_pow_ne_zero hq (Nat.succ_ne_zero _) hb)
  have hall : ∀ b : ℕ, b ≤ M → φ b = φ 0 ∧ HasDerivAt φ (deriv φ 0) b := by
    intro b
    induction b with
    | zero => exact fun _ => by simpa using (hφd 0).hasDerivAt
    | succ b ih =>
      intro hb
      have h1 := ih (by omega)
      have h2 := hstep b (by omega)
      refine ⟨?_, ?_⟩
      · rw [← h1.1]
        push_cast
        exact sub_eq_zero.1 h2.1
      · have h3 : HasDerivAt (fun x => φ (x + 1)) (deriv φ 0) ((b + 1 : ℂ) - 1) := by
          simpa using h2.2.fun_add h1.2
        simpa using h3.comp_sub_const (b + 1 : ℂ) 1
  have hrefl : ∀ x, φ (N - 1 - x) = φ x := fun x => by
    simp only [hφ, lastSum]
    rw [gaussExp_reflect, unitExp_reflect hN0]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [tailProduct_reflect hq0])
  have hzero : deriv φ 0 = 0 := by
    have h1 := (hall M le_rfl).2
    have h2 : HasDerivAt (fun x : ℂ => φ (N - 1 - x)) (-deriv φ 0) 0 := by
      have h3 : (M : ℂ) = N - 1 - 0 := by simp [hN]
      rw [h3] at h1
      simpa using h1.comp_const_sub (N - 1 : ℂ) 0
    simp only [hrefl] at h2
    have h4 := (hφd 0).hasDerivAt.unique h2
    linear_combination h4 / 2
  have hφ0 : φ 0 = qSymbol q M ^ 2 := by
    have h1 : ∀ i ∈ range M, qSymbol q i ^ 2 * tailProduct N q (unitExp N 0) i = 0 := by
      intro i hi
      rw [mem_range] at hi
      refine mul_eq_zero_of_right _ (prod_eq_zero (i := M) (by simp; omega) ?_)
      rw [pairFactor, ← hN, hq.pow_eq_one]
      simp [unitExp]
    simp only [hφ, gaussExp_zero, lastSum, inv_one, one_mul]
    rw [hN, sum_range_succ, ← hN, sum_eq_zero h1, zero_add, tailProduct, hN, Ico_self, prod_empty,
      mul_one]
  have h1 := hall a ha
  have h2 : DoubleZero (fun x => φ x - qSymbol q M ^ 2) a :=
    ⟨by simp [h1.1, hφ0], by simpa [hzero] using h1.2.sub_const (qSymbol q M ^ 2)⟩
  refine cast (congrArg (fun f => DoubleZero f (a : ℂ)) (funext fun x => ?_))
    (h2.mul_left (g := gaussExp N) (differentiable_gaussExp N).differentiableAt)
  simp only [hφ]
  rw [mul_sub, mul_inv_cancel_left₀ (gaussExp_ne_zero x)]

/-- The full product has a double zero at the integers from `0` to `N - 1`. -/
theorem doubleZero_factor_mul {a : ℕ} (ha : a < N) :
    DoubleZero (fun x => pairFactor (unitRoot N) (unitExp N x) 0 *
      tailProduct N (unitRoot N) (unitExp N x) 0) a := by
  have hq := isPrimitiveRoot_unitRoot (show N ≠ 0 by omega)
  have hq0 : unitRoot N ≠ 0 := exp_ne_zero _
  have h := doubleZero_mul (a := a)
    (Differentiable.fun_finsetProd (u := Ico 0 N)
      fun m _ => differentiable_one_sub_inv N m).differentiableAt
    (Differentiable.fun_finsetProd (u := Ico 0 N)
      fun m _ => differentiable_one_sub N (m + 1)).differentiableAt
    (prod_eq_zero (i := a) (by simp [ha]) ?_)
    (prod_eq_zero (i := N - 1 - a) (by simp; omega) ?_)
  · refine cast (congrArg (fun f => DoubleZero f (a : ℂ)) (funext fun x => ?_)) h
    rw [← prod_mul_distrib, tailProduct, ← prod_eq_prod_Ico_succ_bot (show 0 < N by omega)]
    rfl
  · rw [unitExp_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq0), sub_self]
  · rw [unitExp_natCast, ← pow_add, show N - 1 - a + 1 + a = N by omega, hq.pow_eq_one, sub_self]

/-- The images of the products are entire in the exponent. -/
theorem differentiable_twistedProduct (N j : ℕ) :
    Differentiable ℂ fun x => twistedProduct N (unitRoot N) (unitExp N x) j :=
  Differentiable.fun_sum fun i _ => ((differentiable_tailProduct N i).const_mul _).const_mul _

/-- The full twist acts on the products as multiplication by the Gaussian, to first order at each
integer. -/
theorem doubleZero_twistedProduct {M j a : ℕ} (hj : j ≤ M) (ha : a ≤ M) :
    DoubleZero (fun x => twistedProduct (M + 1) (unitRoot (M + 1)) (unitExp (M + 1) x) j -
      gaussExp (M + 1) x * (qSymbol (unitRoot (M + 1)) j ^ 2 *
        tailProduct (M + 1) (unitRoot (M + 1)) (unitExp (M + 1) x) j)) a := by
  have hq := isPrimitiveRoot_unitRoot (Nat.succ_ne_zero M)
  set N := M + 1 with hN
  set q := unitRoot N
  induction hj using Nat.decreasingInduction with
  | self =>
    refine cast (congrArg (fun f => DoubleZero f (a : ℂ)) (funext fun x => ?_))
      (doubleZero_lastSum ha)
    rw [← hN, lastSum, twistedProduct, tailProduct, ← hN, Ico_self, prod_empty, mul_one]
    refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) rfl
    rw [twistEntry_last hq (by rw [mem_range] at hi; omega), one_mul]
  | of_succ k hk ih =>
    have hkN : k + 1 < N := by omega
    have h1 := (ih.mul_left (g := fun x => pairFactor q (unitExp N x) (k + 1))
      ((differentiable_one_sub_inv N _).fun_mul
        (differentiable_one_sub N (k + 1 + 1))).differentiableAt).sub
      ((doubleZero_factor_mul (show a < N by omega)).mul_left (g := fun _ => q ^ (k + 1))
        (differentiableAt_const _))
    have h2 : DoubleZero (fun x => (1 - q ^ (k + 1)) ^ 2 * (twistedProduct N q (unitExp N x) k -
        gaussExp N x * (qSymbol q k ^ 2 * tailProduct N q (unitExp N x) k))) a := by
      refine cast (congrArg (fun f => DoubleZero f (a : ℂ)) (funext fun x => ?_)) h1
      rw [mul_sub, pairFactor_mul_twistedProduct hq (unitExp_ne_zero x) hkN, tailProduct_eq hkN,
        qSymbol_succ]
      ring
    exact h2.of_mul_left (differentiableAt_const _) ((differentiable_twistedProduct N k).sub
      ((differentiable_gaussExp N).fun_mul ((differentiable_tailProduct N k).const_mul _))
        |>.differentiableAt) (pow_ne_zero _ (one_sub_pow_ne_zero hq (Nat.succ_ne_zero k) hkN))

/-- The sum of the derivatives at the integers of the product with the weight `g`. -/
def jetSum (N : ℕ) (g : ℂ → ℂ) (j : ℕ) : ℂ :=
  ∑ a ∈ range N, deriv (fun x => g x *
    (qSymbol (unitRoot N) j ^ 2 * tailProduct N (unitRoot N) (unitExp N x) j)) a

/-- The full twist multiplies the weight by the Gaussian. -/
theorem sum_twistEntry_mul_jetSum {g : ℂ → ℂ} (hg : Differentiable ℂ g) {j : ℕ} (hj : j < N) :
    ∑ i ∈ range (j + 1), twistEntry (unitRoot N) j i * jetSum N g i =
      jetSum N (fun x => g x * gaussExp N x) j := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  simp only [jetSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [mem_range] at ha
  have hW : ∀ i, Differentiable ℂ fun x => qSymbol (unitRoot (M + 1)) i ^ 2 *
      tailProduct (M + 1) (unitRoot (M + 1)) (unitExp (M + 1) x) i := fun i =>
    (differentiable_tailProduct (M + 1) i).const_mul _
  have h1 := ((doubleZero_twistedProduct (show j ≤ M by omega) (show a ≤ M by omega)).mul_left
    (hg a)).2
  have h2 : HasDerivAt (fun x => g x * (gaussExp (M + 1) x * (qSymbol (unitRoot (M + 1)) j ^ 2 *
      tailProduct (M + 1) (unitRoot (M + 1)) (unitExp (M + 1) x) j)))
      (∑ i ∈ range (j + 1), twistEntry (unitRoot (M + 1)) j i * deriv (fun x => g x *
        (qSymbol (unitRoot (M + 1)) i ^ 2 *
          tailProduct (M + 1) (unitRoot (M + 1)) (unitExp (M + 1) x) i)) a) (a : ℂ) := by
    have h3 := HasDerivAt.fun_sum (u := range (j + 1)) fun i _ =>
      ((hg.fun_mul (hW i)) (a : ℂ)).hasDerivAt.const_mul (twistEntry (unitRoot (M + 1)) j i)
    have h4 := h3.fun_sub h1
    rw [sub_zero] at h4
    refine h4.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    simp only [twistedProduct, mul_sub, mul_sum]
    rw [sum_congr rfl fun i _ => mul_left_comm _ (g x) _]
    ring
  rw [← h2.deriv]
  simp only [mul_assoc]

/-- The weight `2 sin (π (2 x + 1) / N)`, odd about `x = (N - 1) / 2`. -/
def sineWeight (N : ℕ) (x : ℂ) : ℂ := 2 * sin (Real.pi * (2 * x + 1) / N)

/-- The weight is entire. -/
theorem differentiable_sineWeight (N : ℕ) : Differentiable ℂ (sineWeight N) := by
  unfold sineWeight
  fun_prop

/-- The weight in terms of the exponential. -/
theorem sineWeight_eq (x : ℂ) : unitRoot N * unitExp N x - (unitExp N x)⁻¹ =
    I * exp (Real.pi * I / N) * sineWeight N x := by
  have h1 : unitRoot N * unitExp N x =
      exp (Real.pi * I / N) * exp (Real.pi * (2 * x + 1) / N * I) := by
    rw [unitRoot, unitExp, ← exp_add, ← exp_add]
    ring_nf
  have h2 : (unitExp N x)⁻¹ = exp (Real.pi * I / N) * exp (-(Real.pi * (2 * x + 1) / N) * I) := by
    rw [unitExp, ← exp_neg, ← exp_add]
    ring_nf
  rw [h1, h2, sineWeight, sin]
  ring_nf
  rw [I_sq]
  ring

/-- The exponential has period `N`. -/
theorem unitExp_add_self (hN : N ≠ 0) (x : ℂ) : unitExp N (x + N) = unitExp N x := by
  rw [unitExp_add, unitExp_natCast, (isPrimitiveRoot_unitRoot hN).pow_eq_one, mul_one]

/-- Without Gaussian the sum vanishes unless `j = 0`. -/
theorem jetSum_sineWeight_of_ne_zero {j : ℕ} (h0 : j ≠ 0) (hj : j < N) :
    jetSum N (sineWeight N) j = 0 := by
  have hN : N ≠ 0 := by omega
  have hq := isPrimitiveRoot_unitRoot hN
  have hq0 : unitRoot N ≠ 0 := exp_ne_zero _
  set c : ℂ := -(qSymbol (unitRoot N) j ^ 2 /
    ((1 - unitRoot N ^ j) * (I * exp (Real.pi * I / N)))) with hc
  set R : ℂ → ℂ := fun x => c * primitiveProduct N (unitRoot N) (unitExp N x) j with hR
  have hRd : Differentiable ℂ R := (Differentiable.fun_finsetProd fun m _ =>
    (differentiable_one_sub_inv N m).fun_mul (differentiable_one_sub N m)).const_mul _
  have h1 : ∀ x, sineWeight N x * (qSymbol (unitRoot N) j ^ 2 *
      tailProduct N (unitRoot N) (unitExp N x) j) = R (x + 1) - R x := by
    intro x
    have h2 := primitiveProduct_shift_sub hq.pow_eq_one hq0 (unitExp_ne_zero (N := N) x) hj
    have h3 := one_sub_pow_ne_zero hq h0 hj
    simp only [hR]
    rw [unitExp_add, unitExp_one, mul_comm (unitExp N x), ← mul_sub, h2, sineWeight_eq, hc]
    have h4 := exp_ne_zero (Real.pi * I / N)
    field_simp
  have h2 : ∀ a : ℕ, deriv (fun x => sineWeight N x * (qSymbol (unitRoot N) j ^ 2 *
      tailProduct N (unitRoot N) (unitExp N x) j)) a = deriv R (a + 1 : ℕ) - deriv R a := by
    intro a
    have h3 : Differentiable ℂ fun x => R (x + 1) := hRd.comp (differentiable_id.add_const 1)
    rw [funext h1, deriv_fun_sub (h3 _) (hRd _), deriv_comp_add_const]
    push_cast
    rfl
  rw [jetSum, sum_congr rfl fun a _ => h2 a, sum_range_sub fun a : ℕ => deriv R a]
  have h3 : ∀ x, R (x + N) = R x := fun x => by simp only [hR, unitExp_add_self hN]
  have h4 := deriv_comp_add_const R (N : ℂ) 0
  rw [funext h3, zero_add] at h4
  rw [← h4, Nat.cast_zero, sub_self]

/-- Without Gaussian the sum for `j = 0` is a constant. -/
theorem jetSum_sineWeight_zero (hN : 1 < N) :
    jetSum N (sineWeight N) 0 = 4 * Real.pi * N * exp (-(Real.pi * I / N)) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hN0 : M + 2 ≠ 0 := by omega
  have hq := isPrimitiveRoot_unitRoot hN0
  have hq0 : unitRoot (M + 2) ≠ 0 := exp_ne_zero _
  set N := M + 2 with hNM
  set q := unitRoot N
  set F : ℂ → ℂ := fun x => sineWeight N x * (qSymbol q 0 ^ 2 * tailProduct N q (unitExp N x) 0)
    with hF
  have hFd : Differentiable ℂ F :=
    (differentiable_sineWeight N).fun_mul ((differentiable_tailProduct N 0).const_mul _)
  have hmid : ∀ a ∈ range M, deriv F (a + 1 : ℕ) = 0 := by
    intro a ha
    rw [mem_range] at ha
    have h1 := doubleZero_mul (a := (a + 1 : ℕ))
      (Differentiable.fun_finsetProd (u := Ico 1 N)
        fun m _ => differentiable_one_sub_inv N m).differentiableAt
      (Differentiable.fun_finsetProd (u := Ico 1 N)
        fun m _ => differentiable_one_sub N (m + 1)).differentiableAt
      (prod_eq_zero (i := a + 1) (by simp; omega) ?_)
      (prod_eq_zero (i := N - 1 - (a + 1)) (by simp; omega) ?_)
    · have h2 := (h1.mul_left (g := fun x => sineWeight N x * qSymbol q 0 ^ 2)
        ((differentiable_sineWeight N).mul_const _).differentiableAt).2
      refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).deriv
      simp only [hF, tailProduct, pairFactor, prod_mul_distrib]
      ring
    · rw [unitExp_natCast, mul_inv_cancel₀ (pow_ne_zero _ hq0), sub_self]
    · rw [unitExp_natCast, ← pow_add, show N - 1 - (a + 1) + 1 + (a + 1) = N by omega,
        hq.pow_eq_one, sub_self]
  have hlast : deriv F (M + 1 : ℕ) = deriv F 0 := by
    have h1 : ∀ x, F (N - 1 - x) = -F x := fun x => by
      simp only [hF]
      rw [unitExp_reflect hN0, tailProduct_reflect hq0, sineWeight, sineWeight,
        show (Real.pi * (2 * (N - 1 - x) + 1) / N : ℂ) =
          2 * Real.pi - Real.pi * (2 * x + 1) / N by
            have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
            field_simp
            ring, sin_two_pi_sub]
      ring
    have h2 := deriv_comp_const_sub F (N - 1 : ℂ) 0
    rw [funext h1, deriv.fun_neg, neg_inj, sub_zero] at h2
    rw [h2, hNM]
    push_cast
    ring_nf
  have hfirst : deriv F 0 = 2 * Real.pi * N * exp (-(Real.pi * I / N)) := by
    set H : ℂ → ℂ := fun x => sineWeight N x * ((∏ m ∈ Ico 1 N, (1 - q ^ m * (unitExp N x)⁻¹)) *
      ∏ m ∈ Ico 1 (M + 1), (1 - q ^ (m + 1) * unitExp N x)) with hH
    have hHd : Differentiable ℂ H := (differentiable_sineWeight N).fun_mul
      ((Differentiable.fun_finsetProd fun m _ => differentiable_one_sub_inv N m).fun_mul
        (Differentiable.fun_finsetProd fun m _ => differentiable_one_sub N (m + 1)))
    have hFH : F = fun x => H x * (1 - unitExp N x) := by
      funext x
      simp only [hF, hH, tailProduct, pairFactor, prod_mul_distrib]
      rw [hNM, show M + 2 = M + 1 + 1 from rfl, prod_Ico_succ_top (by omega)
        (fun m => 1 - q ^ (m + 1) * unitExp (M + 1 + 1) x),
        show q ^ (M + 1 + 1) = 1 from hq.pow_eq_one]
      simp [qSymbol]
      ring
    have hX0 : unitExp N 0 = 1 := by simp [unitExp]
    have h1 := (hHd 0).hasDerivAt.fun_mul ((hasDerivAt_unitExp N 0).const_sub 1)
    rw [← hFH, hX0, sub_self, mul_zero, zero_add, mul_one] at h1
    have h2 : ∏ m ∈ Ico 1 N, (1 - q ^ m) = N := by
      have h3 := hq.prod_one_sub_pow_eq_order
      rw [range_eq_Ico, prod_Ico_add' (fun m => 1 - q ^ m) 0 (M + 1) 1] at h3
      rw [hNM]
      push_cast at h3 ⊢
      exact h3.trans (by ring)
    have h3 : (1 - q) * ∏ m ∈ Ico 1 (M + 1), (1 - q ^ (m + 1)) = N := by
      rw [← h2, prod_eq_prod_Ico_succ_bot (by omega : 1 < N), pow_one,
        prod_Ico_add' (fun m => 1 - q ^ m) 1 (M + 1) 1]
    have h4 := sineWeight_eq (N := N) 0
    rw [hX0, inv_one, mul_one] at h4
    have h5 : exp (-(Real.pi * I / N)) * exp (Real.pi * I / N) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    have h6 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
    have h7 : H 0 * I = -(N * N * exp (-(Real.pi * I / N))) := by
      simp only [hH, hX0, inv_one, mul_one, h2]
      linear_combination (-(N * exp (-(Real.pi * I / N)) *
        ∏ m ∈ Ico 1 (M + 1), (1 - q ^ (m + 1)))) * h4 - N * exp (-(Real.pi * I / N)) * h3 -
        I * sineWeight N 0 * N * (∏ m ∈ Ico 1 (M + 1), (1 - q ^ (m + 1))) * h5
    rw [h1.deriv, mul_neg, ← mul_div_assoc, ← neg_div, div_eq_iff h6]
    linear_combination -2 * Real.pi * h7
  rw [jetSum, sum_range_succ, sum_range_succ', sum_eq_zero hmid, hlast, Nat.cast_zero, hfirst]
  ring

/-- The factor `1 - exp (2 π i y / N)` in terms of the sine. -/
theorem one_sub_unitExp (y : ℂ) :
    1 - unitExp N y = -(2 * I * sin (Real.pi * y / N) * exp (Real.pi * I * y / N)) := by
  have h1 : exp (Real.pi * y / N * I) * exp (Real.pi * I * y / N) = unitExp N y := by
    rw [unitExp, ← exp_add]
    ring_nf
  have h2 : exp (-(Real.pi * y / N) * I) * exp (Real.pi * I * y / N) = 1 := by
    rw [← exp_add, ← exp_zero]
    ring_nf
  rw [sin]
  linear_combination (-h2) + h1 + (exp (-(Real.pi * y / N) * I) - exp (Real.pi * y / N * I)) *
    exp (Real.pi * I * y / N) * I_sq

/-- The product of sines in place of the symbols. -/
theorem qSymbol_sq_mul_tailProduct {i j : ℕ} (h : j + i + 1 = N) (x : ℂ) :
    qSymbol (unitRoot N) j ^ 2 * tailProduct N (unitRoot N) (unitExp N x) j =
      N ^ 2 * (-exp (Real.pi * I / N)) ^ i * ∏ m ∈ range i,
        sin (Real.pi * (x + (m + 1)) / N) * sin (Real.pi * (x - m) / N) /
          sin (Real.pi * (m + 1) / N) ^ 2 := by
  have hN : N ≠ 0 := by omega
  have hq := isPrimitiveRoot_unitRoot hN
  set q := unitRoot N
  have h1 : qSymbol q j * ∏ m ∈ Ico (j + 1) N, (1 - q ^ m) = N := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have h2 := hq.prod_one_sub_pow_eq_order
    rw [← prod_range_mul_prod_Ico _ (show j ≤ M by omega),
      prod_Ico_add' (fun m => 1 - q ^ m) j M 1] at h2
    simpa [qSymbol] using h2
  have h2 : ∀ f : ℕ → ℂ, ∏ m ∈ Ico (j + 1) N, f m = ∏ m ∈ range i, f (N - 1 - m) := by
    intro f
    rw [prod_Ico_eq_prod_range, show N - (j + 1) = i by omega, ← prod_range_reflect]
    refine prod_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    congr 1
    omega
  have h3 : ∀ m ∈ range i, pairFactor q (unitExp N x) (N - 1 - m) =
      (1 - q ^ (N - 1 - m)) ^ 2 * (-exp (Real.pi * I / N) *
        (sin (Real.pi * (x + (m + 1)) / N) * sin (Real.pi * (x - m) / N) /
          sin (Real.pi * (m + 1) / N) ^ 2)) := by
    intro m hm
    rw [mem_range] at hm
    have hm1 : q ^ (N - 1 - m) = unitExp N (-(m + 1)) := by
      rw [← unitExp_natCast, ← unitExp_add_self hN (-(m + 1))]
      congr 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    have h4 : 1 - q ^ (N - 1 - m) ≠ 0 := one_sub_pow_ne_zero hq (by omega) (by omega)
    have h5 : q ^ (N - 1 - m) * (unitExp N x)⁻¹ = unitExp N (-(x + (m + 1))) := by
      rw [hm1, ← unitExp_neg, ← unitExp_add]
      ring_nf
    have h6 : q ^ (N - 1 - m + 1) * unitExp N x = unitExp N (x - m) := by
      rw [pow_succ, hm1, show q = unitExp N 1 from unitExp_one.symm, ← unitExp_add, ← unitExp_add]
      ring_nf
    rw [pairFactor, h5, h6]
    rw [hm1] at h4 ⊢
    rw [one_sub_unitExp] at h4
    rw [one_sub_unitExp, one_sub_unitExp, one_sub_unitExp]
    have h7 : ∀ y : ℂ, sin (Real.pi * -y / N) = -sin (Real.pi * y / N) := fun y => by
      rw [← sin_neg]
      ring_nf
    have h8 : sin (Real.pi * (m + 1) / N) ≠ 0 := fun h => h4 (by rw [h7, h]; simp)
    have h9 : exp (Real.pi * I * -(x + (m + 1)) / N) * exp (Real.pi * I * (x - m) / N) =
        exp (Real.pi * I * -(m + 1) / N) ^ 2 * exp (Real.pi * I / N) := by
      rw [← exp_add, ← exp_nat_mul, ← exp_add]
      push_cast
      ring_nf
    rw [h7, h7]
    generalize exp (Real.pi * I * -(x + (m + 1)) / N) = e₁ at h9 ⊢
    generalize exp (Real.pi * I * (x - m) / N) = e₂ at h9 ⊢
    generalize exp (Real.pi * I * -(m + 1) / N) = e₃ at h9 ⊢
    generalize exp (Real.pi * I / N) = e₄ at h9 ⊢
    generalize sin (Real.pi * (m + 1) / N) = s at h8 ⊢
    field_simp
    linear_combination -(sin (Real.pi * (x + (m + 1)) / N) * sin (Real.pi * (x - m) / N)) * h9
  rw [tailProduct, h2, prod_congr rfl h3, prod_mul_distrib, prod_pow, ← h2 fun m => 1 - q ^ m,
    ← mul_assoc, ← mul_pow, h1, prod_mul_distrib, prod_const, card_range, mul_assoc]

/-- The term of the outer sum of a band with `r` half twists, for the inner index `i`. -/
def bandTerm (N i : ℕ) (r : ℤ) (x : ℂ) : ℂ :=
  exp (Real.pi * I * r * (x - (N - 1) / 2) ^ 2 / N) * sineWeight N x *
    ∏ m ∈ range i, 4 * sin (Real.pi * (x + (m + 1)) / N) * sin (Real.pi * (x - m) / N)

/-- The outer sum of a band: the derivatives of its terms at the integers. -/
def bandSum (N i : ℕ) (r : ℤ) : ℂ := ∑ a ∈ range N, deriv (bandTerm N i r) a

/-- The product `∏ 2 sin (π m / N)` over `1 ≤ m ≤ i`. -/
def sineProduct (N i : ℕ) : ℝ := ∏ m ∈ range i, 2 * Real.sin (Real.pi * (m + 1) / N)

/-- The terms of the outer sum are entire. -/
theorem differentiable_bandTerm (N i : ℕ) (r : ℤ) : Differentiable ℂ (bandTerm N i r) := by
  unfold bandTerm sineWeight
  fun_prop

/-- **The vector of a band** in terms of its outer sum. -/
theorem jetSum_gaussExp {i j : ℕ} (h : j + i + 1 = N) (r : ℤ) :
    jetSum N (fun x => sineWeight N x * gaussExp N x ^ r) j =
      N ^ 2 * (-exp (Real.pi * I / N)) ^ i * exp (-(Real.pi * I * r * (N - 1) ^ 2 / (4 * N))) /
        sineProduct N i ^ 2 * bandSum N i r := by
  rw [bandSum, mul_sum, jetSum]
  refine sum_congr rfl fun a _ => ?_
  rw [← deriv_const_mul _ (differentiable_bandTerm N i r _)]
  congr 1
  funext x
  have h2 : ∏ m ∈ range i, sin (Real.pi * (x + (m + 1)) / N) * sin (Real.pi * (x - m) / N) /
      sin (Real.pi * (m + 1) / N) ^ 2 =
      (∏ m ∈ range i, 4 * sin (Real.pi * (x + (m + 1)) / N) * sin (Real.pi * (x - m) / N)) /
        sineProduct N i ^ 2 := by
    rw [sineProduct, ofReal_prod, ← prod_pow, ← prod_div_distrib]
    refine prod_congr rfl fun m _ => ?_
    push_cast
    rw [mul_pow, mul_assoc, show (2 : ℂ) ^ 2 = 4 by norm_num, mul_div_mul_left _ _ (by norm_num)]
  rw [qSymbol_sq_mul_tailProduct h, h2, bandTerm, gaussExp, ← exp_int_mul]
  have h1 : exp (r * (Real.pi * I * x * (x - (N - 1)) / N)) =
      exp (-(Real.pi * I * r * (N - 1) ^ 2 / (4 * N))) *
        exp (Real.pi * I * r * (x - (N - 1) / 2) ^ 2 / N) := by
    rw [← exp_add]
    congr 1
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
    ring
  rw [h1]
  ring

/-- **The powers of the full twist**: the coordinates of `v r` as sums of derivatives. -/
theorem eq_jetSum (hN : 1 < N) {v : ℤ → ℕ → ℂ} (h0 : ∀ j < N, v 0 j = if j = 0 then 1 else 0)
    (hv : ∀ r, ∀ j < N, v (r + 1) j =
      ∑ i ∈ range (j + 1), twistEntry (unitRoot N) j i * v r i) (r : ℤ) :
    ∀ j < N, v r j = exp (Real.pi * I / N) / (4 * Real.pi * N) *
      jetSum N (fun x => sineWeight N x * gaussExp N x ^ r) j := by
  have hN0 : N ≠ 0 := by omega
  have hq := isPrimitiveRoot_unitRoot hN0
  have hstep : ∀ r : ℤ, ∀ j < N, jetSum N (fun x => sineWeight N x * gaussExp N x ^ (r + 1)) j =
      ∑ i ∈ range (j + 1), twistEntry (unitRoot N) j i *
        jetSum N (fun x => sineWeight N x * gaussExp N x ^ r) i := by
    intro r j hj
    rw [sum_twistEntry_mul_jetSum _ hj]
    · congr 1
      funext x
      rw [zpow_add_one₀ (gaussExp_ne_zero x), mul_assoc]
    · exact (differentiable_sineWeight N).fun_mul fun x =>
        ((differentiable_gaussExp N) x).zpow (.inl (gaussExp_ne_zero x))
  induction r using Int.induction_on with
  | zero =>
    intro j hj
    simp only [zpow_zero, mul_one]
    rw [h0 j hj]
    split_ifs with hj0
    · have h1 : exp (Real.pi * I / N) * exp (-(Real.pi * I / N)) = 1 := by
        rw [← exp_add, add_neg_cancel, exp_zero]
      have h2 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      have h3 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN0
      rw [hj0, jetSum_sineWeight_zero hN, div_mul_eq_mul_div, eq_div_iff (by simp [h2, h3])]
      linear_combination -(4 * Real.pi * N) * h1
    · rw [jetSum_sineWeight_of_ne_zero hj0 hj, mul_zero]
  | succ r ih =>
    intro j hj
    rw [hv _ j hj, hstep _ j hj, mul_sum]
    exact sum_congr rfl fun i hi => by
      rw [ih i (by rw [mem_range] at hi; omega), mul_left_comm]
  | pred r ih =>
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih' =>
      intro hj
      have h1 := ih j hj
      have h2 := hv (-(r : ℤ) - 1) j hj
      have h3 := hstep (-(r : ℤ) - 1) j hj
      rw [sub_add_cancel] at h2 h3
      have h4 : twistEntry (unitRoot N) j j ≠ 0 := by
        have h5 := qSymbol_ne_zero hq hj
        have h6 := qSymbol_ne_zero hq (show j - j < N by omega)
        exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
          (pow_ne_zero _ (exp_ne_zero _))) h5) (mul_ne_zero h5 h6)
      have h5 : ∀ i ∈ range j, twistEntry (unitRoot N) j i * v (-(r : ℤ) - 1) i =
          exp (Real.pi * I / N) / (4 * Real.pi * N) * (twistEntry (unitRoot N) j i *
            jetSum N (fun x => sineWeight N x * gaussExp N x ^ (-(r : ℤ) - 1)) i) := by
        intro i hi
        rw [mem_range] at hi
        rw [ih' i hi (by omega), mul_left_comm]
      rw [h2, h3, sum_range_succ, sum_range_succ, sum_congr rfl h5, mul_add, mul_sum,
        add_right_inj, mul_left_comm] at h1
      exact mul_left_cancel₀ h4 h1

/-- **The powers of the full twist in terms of sines.** -/
theorem eq_bandSum (hN : 1 < N) {v : ℤ → ℕ → ℂ} (h0 : ∀ j < N, v 0 j = if j = 0 then 1 else 0)
    (hv : ∀ r, ∀ j < N, v (r + 1) j =
      ∑ i ∈ range (j + 1), twistEntry (unitRoot N) j i * v r i) (r : ℤ) {i j : ℕ}
    (h : j + i + 1 = N) :
    v r j = (-1) ^ i * exp (Real.pi * I * (i + 1) / N) *
      exp (-(Real.pi * I * r * (N - 1) ^ 2 / (4 * N))) *
        (N / (4 * Real.pi) / sineProduct N i ^ 2) * bandSum N i r := by
  have h1 : exp (Real.pi * I * (i + 1) / N) =
      exp (Real.pi * I / N) * exp (Real.pi * I / N) ^ i := by
    rw [← exp_nat_mul, ← exp_add]
    ring_nf
  have h2 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [eq_jetSum hN h0 hv r j (by omega), jetSum_gaussExp h, h1, neg_pow]
  field_simp

open ComplexConjugate in
/-- The mirror image of a band has the conjugate outer sum. -/
theorem conj_bandSum (N i : ℕ) (r : ℤ) : conj (bandSum N i r) = bandSum N i (-r) := by
  rw [bandSum, bandSum, map_sum]
  refine sum_congr rfl fun a _ => ?_
  have h : conj ∘ bandTerm N i r ∘ conj = bandTerm N i (-r) := by
    funext x
    simp only [Function.comp, bandTerm, sineWeight, map_mul, map_prod, ← exp_conj, ← sin_conj,
      map_div₀, map_sub, map_add, map_pow, conj_conj, conj_ofReal, conj_I, map_natCast, map_one,
      map_ofNat, map_intCast]
    push_cast
    ring_nf
  rw [← h, deriv_conj_conj]
  simp

open ComplexConjugate in
/-- **The pairing of two bands** as a sum over one inner index. -/
theorem norm_sum_mul_conj (hN : 1 < N) {v : ℤ → ℕ → ℂ}
    (h0 : ∀ j < N, v 0 j = if j = 0 then 1 else 0)
    (hv : ∀ r, ∀ j < N, v (r + 1) j =
      ∑ i ∈ range (j + 1), twistEntry (unitRoot N) j i * v r i) (k l : ℤ) :
    ‖∑ j ∈ range N, v k j * conj (v (-l) j)‖ = (N / (4 * Real.pi)) ^ 2 *
      ‖∑ i ∈ range N, bandSum N i k * bandSum N i l / sineProduct N i ^ 4‖ := by
  set u : ℤ → ℂ := fun r => exp (-(Real.pi * I * r * (N - 1) ^ 2 / (4 * N))) with hu
  have hconj : conj (u (-l)) = u l := by
    simp only [hu, ← exp_conj, map_mul, map_neg, map_div₀, map_sub, map_pow, conj_ofReal, conj_I,
      map_natCast, map_one, map_ofNat, map_intCast]
    push_cast
    ring_nf
  have h1 : ∀ i ∈ range N, v k (N - 1 - i) * conj (v (-l) (N - 1 - i)) =
      u k * u l * (N / (4 * Real.pi)) ^ 2 *
        (bandSum N i k * bandSum N i l / sineProduct N i ^ 4) := by
    intro i hi
    rw [mem_range] at hi
    have h2 : N - 1 - i + i + 1 = N := by omega
    have h3 : exp (Real.pi * I * (i + 1) / N) * conj (exp (Real.pi * I * (i + 1) / N)) = 1 := by
      rw [← exp_conj, ← exp_add]
      refine (congrArg exp ?_).trans exp_zero
      simp only [map_mul, map_div₀, map_add, conj_ofReal, conj_I, map_natCast, map_one]
      ring
    have h4 : ((-1 : ℂ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
    have h5 := conj_bandSum N i (-l)
    rw [neg_neg] at h5
    rw [eq_bandSum hN h0 hv k h2, eq_bandSum hN h0 hv (-l) h2]
    simp only [map_mul, h5]
    rw [show exp (-(Real.pi * I * ((-l : ℤ) : ℂ) * (N - 1) ^ 2 / (4 * N))) = u (-l) from rfl, hconj]
    simp only [map_pow, map_neg, map_one, map_div₀, map_mul, map_natCast, conj_ofReal, map_ofNat]
    linear_combination (u k * u l * (N / (4 * Real.pi) / sineProduct N i ^ 2) ^ 2 *
      bandSum N i k * bandSum N i l) * (((-1) ^ i) ^ 2 * h3 + h4)
  have hnorm : ∀ r, ‖u r‖ = 1 := fun r => by
    rw [← norm_exp_ofReal_mul_I (-(Real.pi * r * (N - 1) ^ 2 / (4 * N)))]
    simp only [hu]
    push_cast
    ring_nf
  rw [← sum_range_reflect, sum_congr rfl h1, ← mul_sum, norm_mul, norm_mul, norm_mul, hnorm, hnorm,
    one_mul, one_mul, norm_pow, norm_div, norm_mul, norm_natCast, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, RCLike.norm_ofNat]

end KashaevVolumeConjecture.TwistKnots

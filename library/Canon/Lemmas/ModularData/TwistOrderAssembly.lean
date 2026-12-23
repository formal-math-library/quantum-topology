import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Orders of twists and of the Gauss sum: the assembly steps

Two steps of the proof of Corollary 8.18.2 of Etingof–Gelaki–Nikshych–Ostrik (the
Anderson–Moore–Vafa theorem), as statements about numbers and matrices over a field, without
categories.  An element of finite order `n` has order dividing an algebraic number `a` when
`a / n` is an algebraic integer.

* `ModularData.isIntegral_pow_five_div_sq_of_sum_eq_one`: if `∑ i, a i * b i / f i = 1` (in the
  application: the second orthogonality relation of the characters `χ` of a fusion rule at a
  label `m`, with `a = χ m`, `b = χ (dual m)` and `f` the formal codegree of `χ`), every `f i`
  divides `D`, and `n` divides `f i ^ 2 * a i` and `f i ^ 2 * b i` in the ring of algebraic
  integers, then `n ^ 2` divides `D ^ 5`; by `ModularData.isIntegral_sq_mul_sqrt_div_of_pow_five`,
  `n` then divides `D ^ 2 * r` for a square root `r` of `D`.  With `n` the order of a twist this
  is part (i) of the corollary.
* `ModularData.isOfFinOrder_div_and_isIntegral_of_pow_three`: part (ii), from the determinants
  of the relations `(A * diagonal θ) ^ 3 = τ • A ^ 2` and `A ^ 4 = D ^ 2 • 1`.
-/

namespace ModularData

open Finset

section Lcm

variable {k : Type*} [Field k] [CharZero k]

/-- If `a / m` and `a / n` are algebraic integers, so is `a / lcm m n`. -/
theorem isIntegral_div_lcm {a : k} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h1 : IsIntegral ℤ (a / (m : k))) (h2 : IsIntegral ℤ (a / (n : k))) :
    IsIntegral ℤ (a / (Nat.lcm m n : k)) := by
  have hg : (Nat.gcd m n : ℤ) = m * Nat.gcdA m n + n * Nat.gcdB m n := Nat.gcd_eq_gcd_ab m n
  have hl : (Nat.gcd m n : k) * (Nat.lcm m n : k) = m * n := by
    rw [← Nat.cast_mul, Nat.gcd_mul_lcm, Nat.cast_mul]
  have hg' : (Nat.gcd m n : k) = m * (Nat.gcdA m n : k) + n * (Nat.gcdB m n : k) := by
    have := congrArg (Int.cast : ℤ → k) hg
    push_cast at this
    exact this
  have hm' : (m : k) ≠ 0 := Nat.cast_ne_zero.2 hm
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hl0 : (Nat.lcm m n : k) ≠ 0 := Nat.cast_ne_zero.2 (Nat.lcm_ne_zero hm hn)
  have hg0 : (Nat.gcd m n : k) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.gcd_pos_of_pos_left n (Nat.pos_of_ne_zero hm)).ne'
  have key : a / (Nat.lcm m n : k)
      = (Nat.gcdA m n : ℤ) • (a / (n : k)) + (Nat.gcdB m n : ℤ) • (a / (m : k)) := by
    rw [zsmul_eq_mul, zsmul_eq_mul]
    have h3 : a / (Nat.lcm m n : k) = a * (Nat.gcd m n : k) / (m * n) := by
      rw [← hl]
      field_simp
    rw [h3, hg']
    field_simp
  rw [key]
  exact (h2.smul _).add (h1.smul _)

/-- If `a` and all `a / n i` are algebraic integers, so is `a` divided by the least common
multiple of the `n i`. -/
theorem isIntegral_div_finset_lcm {ι : Type*} {a : k} (s : Finset ι) (n : ι → ℕ)
    (ha : IsIntegral ℤ a) (hn : ∀ i ∈ s, n i ≠ 0)
    (h : ∀ i ∈ s, IsIntegral ℤ (a / (n i : k))) :
    IsIntegral ℤ (a / ((s.lcm n : ℕ) : k)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | insert i s hi ih =>
    rw [Finset.lcm_insert]
    have hs : s.lcm n ≠ 0 := by
      rw [Ne, Finset.lcm_eq_zero_iff]
      rintro ⟨j, hj, hj0⟩
      exact hn j (Finset.mem_insert_of_mem hj) hj0
    exact isIntegral_div_lcm (hn i (Finset.mem_insert_self i s)) hs
      (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hn j (Finset.mem_insert_of_mem hj))
        fun j hj => h j (Finset.mem_insert_of_mem hj))

end Lcm

section Assembly

variable {k : Type*} [Field k]

/-- The assembly step of Corollary 8.18.2 (i) of Etingof–Gelaki–Nikshych–Ostrik.  Let `a i`,
`b i`, `f i` be finitely many triples with `∑ i, a i * b i / f i = 1` (in the application the
`i` are the characters `χ` of a fusion rule, `a = χ m`, `b = χ (dual m)`, `f` is the formal
codegree `∑ x, χ x * χ (dual x)`, and the sum is the second orthogonality relation at `m`).
If `D / f i`, `f i ^ 2 * a i / n` and `f i ^ 2 * b i / n` are algebraic integers for all `i`,
then so is `D ^ 5 / n ^ 2`. -/
theorem isIntegral_pow_five_div_sq_of_sum_eq_one {ι : Type*} (X : Finset ι) {a b f : ι → k}
    {D : k} {n : ℕ} (hsum : ∑ i ∈ X, a i * b i / f i = 1)
    (hO : ∀ i ∈ X, IsIntegral ℤ (D / f i))
    (hV : ∀ i ∈ X, IsIntegral ℤ (f i ^ 2 * a i / (n : k)))
    (hV' : ∀ i ∈ X, IsIntegral ℤ (f i ^ 2 * b i / (n : k))) :
    IsIntegral ℤ (D ^ 5 / (n : k) ^ 2) := by
  have key : D ^ 5 / (n : k) ^ 2
      = ∑ i ∈ X, (D / f i) ^ 5 * (f i ^ 2 * a i / (n : k)) * (f i ^ 2 * b i / (n : k)) := by
    calc D ^ 5 / (n : k) ^ 2
        = (∑ i ∈ X, a i * b i / f i) * (D ^ 5 / (n : k) ^ 2) := by rw [hsum, one_mul]
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases eq_or_ne (f i) 0 with h | h
        · simp [h]
        · rcases eq_or_ne (n : k) 0 with h' | h'
          · simp [h']
          · field_simp
  rw [key]
  exact IsIntegral.sum _ fun i hi => (((hO i hi).pow 5).mul (hV i hi)).mul (hV' i hi)

/-- If `D ^ 5 / n ^ 2` is an algebraic integer and `r` is a square root of `D`, then
`D ^ 2 * r / n` is an algebraic integer: `n` divides `D ^ (5 / 2)`. -/
theorem isIntegral_sq_mul_sqrt_div_of_pow_five {D r : k} {n : ℕ} (hr : r ^ 2 = D)
    (h : IsIntegral ℤ (D ^ 5 / (n : k) ^ 2)) : IsIntegral ℤ (D ^ 2 * r / (n : k)) := by
  refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
  have h1 : (D ^ 2 * r / (n : k)) ^ 2 = D ^ 5 / (n : k) ^ 2 := by
    rw [div_pow, mul_pow, hr]
    ring
  rw [h1]
  exact h

end Assembly

section GaussSum

variable {I k : Type*} [Fintype I] [DecidableEq I] [Field k] [CharZero k]

/-- Corollary 8.18.2 (ii) of Etingof–Gelaki–Nikshych–Ostrik in matrix form.  Let `A` and the
diagonal matrix of `θ` satisfy `(A * diagonal θ) ^ 3 = τ • A ^ 2` and `A ^ 4 = D ^ 2 • 1` with
`D ≠ 0`, let `r` be a square root of `D`, and let every `θ j` be a root of unity whose order
divides `a` in the ring of algebraic integers.  Then `τ / r` is a root of unity, and its order
divides `4 * a * card I` in the ring of algebraic integers. -/
theorem isOfFinOrder_div_and_isIntegral_of_pow_three [Nonempty I] {A : Matrix I I k}
    {θ : I → k} {τ D r a : k} (hrel : (A * Matrix.diagonal θ) ^ 3 = τ • A ^ 2)
    (hA : A ^ 4 = D ^ 2 • (1 : Matrix I I k)) (hD : D ≠ 0) (hr : r ^ 2 = D)
    (hθ : ∀ j, IsOfFinOrder (θ j)) (ha : ∀ j, IsIntegral ℤ (a / (orderOf (θ j) : k))) :
    IsOfFinOrder (τ / r) ∧
      IsIntegral ℤ (4 * a * (Fintype.card I : k) / (orderOf (τ / r) : k)) := by
  have hNpos : 0 < Fintype.card I := Fintype.card_pos
  -- determinants
  have hdetA : A.det ^ 4 = D ^ (2 * Fintype.card I) := by
    have h1 := congrArg Matrix.det hA
    rw [Matrix.det_pow, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    rw [h1, ← pow_mul]
  have hDN : D ^ (2 * Fintype.card I) ≠ 0 := pow_ne_zero _ hD
  have hA0 : A.det ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hdetA
    exact hDN hdetA.symm
  have hdet : A.det * (∏ j, θ j) ^ 3 = τ ^ Fintype.card I := by
    have h1 := congrArg Matrix.det hrel
    rw [Matrix.det_pow, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_smul, Matrix.det_pow]
      at h1
    have h2 : A.det ^ 2 * (A.det * (∏ j, θ j) ^ 3) = A.det ^ 2 * τ ^ Fintype.card I := by
      rw [mul_comm (A.det ^ 2) (τ ^ Fintype.card I), ← h1]
      ring
    exact mul_left_cancel₀ (pow_ne_zero 2 hA0) h2
  have hpow : (τ / r) ^ (4 * Fintype.card I) = (∏ j, θ j) ^ 12 := by
    have h1 : τ ^ (4 * Fintype.card I) = D ^ (2 * Fintype.card I) * (∏ j, θ j) ^ 12 := by
      rw [mul_comm 4, pow_mul, ← hdet, mul_pow, hdetA, ← pow_mul]
    have h2 : r ^ (4 * Fintype.card I) = D ^ (2 * Fintype.card I) := by
      rw [← hr, ← pow_mul]
      congr 1
      ring
    rw [div_pow, h1, h2, mul_div_cancel_left₀ _ hDN]
  -- the least common multiple of the orders of the `θ j`
  have hL0 : (univ.lcm fun j => orderOf (θ j)) ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨j, -, hj⟩
    exact (hθ j).orderOf_pos.ne' hj
  have hprod : (∏ j, θ j) ^ (univ.lcm fun j => orderOf (θ j)) = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun j _ =>
      orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_lcm (mem_univ j))
  have hone : (τ / r) ^ (4 * Fintype.card I * univ.lcm fun j => orderOf (θ j)) = 1 := by
    rw [pow_mul, hpow, ← pow_mul, mul_comm 12, pow_mul, hprod, one_pow]
  have hfin : IsOfFinOrder (τ / r) :=
    isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.mul_pos (Nat.mul_pos (by norm_num) hNpos)
      (Nat.pos_of_ne_zero hL0), hone⟩
  refine ⟨hfin, ?_⟩
  obtain ⟨q, hq⟩ := orderOf_dvd_of_pow_eq_one hone
  obtain ⟨j0⟩ := ‹Nonempty I›
  have haint : IsIntegral ℤ a := by
    have h1 := (ha j0).smul (orderOf (θ j0) : ℤ)
    rwa [zsmul_eq_mul, Int.cast_natCast,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (hθ j0).orderOf_pos.ne')] at h1
  have haL : IsIntegral ℤ (a / ((univ.lcm fun j => orderOf (θ j) : ℕ) : k)) :=
    isIntegral_div_finset_lcm univ _ haint (fun j _ => (hθ j).orderOf_pos.ne') fun j _ => ha j
  have hm0 : (orderOf (τ / r) : k) ≠ 0 := Nat.cast_ne_zero.2 hfin.orderOf_pos.ne'
  have hLk : ((univ.lcm fun j => orderOf (θ j) : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 hL0
  have hq' : (4 : k) * (Fintype.card I : k) * ((univ.lcm fun j => orderOf (θ j) : ℕ) : k)
      = (orderOf (τ / r) : k) * (q : k) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → k) hq
  have key : 4 * a * (Fintype.card I : k) / (orderOf (τ / r) : k)
      = (q : ℤ) • (a / ((univ.lcm fun j => orderOf (θ j) : ℕ) : k)) := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    field_simp
    linear_combination a * hq'
  rw [key]
  exact haL.smul _

end GaussSum

end ModularData

import Canon.NumberTheory.MultipleZeta.Basic
import Canon.NumberTheory.MultipleZeta.Basic.Widening.CheckHasSumOfIsAdmissible
import Canon.Lemmas.NumberTheory.IncreasingPairSum
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Tests for multiple zeta values

The depth one values are the values of the Riemann zeta function, with `ζ(2) = π² / 6` and
`ζ(4) = π⁴ / 90`.  In depth two the sum runs over the pairs `n < m` and the largest index carries
the last exponent, so that `ζ(1, 2)` converges and the series of `ζ(2, 1)` does not; the square
of `ζ(a)` splits into two copies of `ζ(a, a)` and `ζ(2a)`, which gives `ζ(2, 2) = π⁴ / 120`.
For positive exponents the series converges exactly when the last exponent is at least two.
-/

namespace MultipleZeta.Sanity

open Real IncreasingPairSum

/-! ### Depth one -/

/-- Property. In depth one the multiple zeta value is the sum of `1 / n ^ a` over the positive
integers. -/
theorem multipleZeta_singleton (a : ℕ) :
    multipleZeta [a] = ∑' n : ℕ+, (((n : ℕ) : ℝ) ^ a)⁻¹ := by
  change ∑' n : Fin 1 ↪o ℕ+, ∏ i : Fin 1, (((n i : ℕ) : ℝ) ^ [a][i])⁻¹ = _
  rw [← (tupleOneEquiv (α := ℕ+)).symm.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [Fin.prod_univ_one]
  rfl

/-- Property. In depth one the multiple zeta value is the sum of the series
`1 / 1 ^ a + 1 / 2 ^ a + ⋯`. -/
theorem multipleZeta_singleton_eq_tsum_nat (a : ℕ) :
    multipleZeta [a] = ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ a := by
  rw [multipleZeta_singleton, tsum_pnat_eq_tsum_succ (f := fun n : ℕ => ((n : ℝ) ^ a)⁻¹)]
  refine tsum_congr fun n => ?_
  rw [Nat.cast_add, Nat.cast_one, one_div]

/-- Link. For `a ≥ 2` the depth one value is the value at `a` of Mathlib's Riemann zeta
function. -/
theorem multipleZeta_singleton_eq_riemannZeta (a : ℕ) (ha : 2 ≤ a) :
    ((multipleZeta [a] : ℝ) : ℂ) = riemannZeta a := by
  have h : (a : ℂ) = ((a : ℝ) : ℂ) := (Complex.ofReal_natCast a).symm
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by
      rw [h, Complex.ofReal_re]
      exact_mod_cast (by omega : 1 < a)),
    multipleZeta_singleton_eq_tsum_nat, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [Complex.cpow_natCast]
  push_cast
  rfl

/-- Value. `ζ(2) = π² / 6`. -/
theorem multipleZeta_two : multipleZeta [2] = π ^ 2 / 6 := by
  rw [multipleZeta_singleton]
  exact (hasSum_pnat_inv_pow 2 two_ne_zero hasSum_zeta_two).tsum_eq

/-- Value. `ζ(4) = π⁴ / 90`. -/
theorem multipleZeta_four : multipleZeta [4] = π ^ 4 / 90 := by
  rw [multipleZeta_singleton]
  exact (hasSum_pnat_inv_pow 4 (by norm_num) hasSum_zeta_four).tsum_eq

/-! ### Depth two -/

/-- Property. In depth two the sum runs over the pairs `n < m` of positive integers, the smaller
index with the first exponent and the larger with the second. -/
theorem multipleZeta_pair (a b : ℕ) :
    multipleZeta [a, b] = ∑' p : {p : ℕ+ × ℕ+ // p.1 < p.2},
      (((p.1.1 : ℕ) : ℝ) ^ a)⁻¹ * (((p.1.2 : ℕ) : ℝ) ^ b)⁻¹ := by
  change ∑' n : Fin 2 ↪o ℕ+, ∏ i : Fin 2, (((n i : ℕ) : ℝ) ^ [a, b][i])⁻¹ = _
  rw [← (tupleTwoEquiv (α := ℕ+)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  rw [Fin.prod_univ_two]
  rfl

/-- Property. The square of `ζ(a)` is twice `ζ(a, a)` plus `ζ(2a)`, for `a ≥ 2`: a product of
two sums over the positive integers splits into the pairs `n < m`, the pairs `n > m` and the
diagonal. -/
theorem two_mul_multipleZeta_pair_self (a : ℕ) (ha : 2 ≤ a) :
    2 * multipleZeta [a, a] + multipleZeta [2 * a] = multipleZeta [a] ^ 2 := by
  have hsum : ∀ b : ℕ, 2 ≤ b → Summable fun n : ℕ+ => (((n : ℕ) : ℝ) ^ b)⁻¹ := fun b hb =>
    (Real.summable_nat_pow_inv.2 (by omega)).comp_injective PNat.coe_injective
  have hS : HasSum (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ a)⁻¹) (multipleZeta [a]) := by
    rw [multipleZeta_singleton]
    exact (hsum a ha).hasSum
  have hT : HasSum (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ a)⁻¹ * (((n : ℕ) : ℝ) ^ a)⁻¹)
      (multipleZeta [2 * a]) := by
    rw [multipleZeta_singleton]
    have h := (hsum (2 * a) (by omega)).hasSum
    have he : (fun n : ℕ+ => (((n : ℕ) : ℝ) ^ a)⁻¹ * (((n : ℕ) : ℝ) ^ a)⁻¹) =
        fun n : ℕ+ => (((n : ℕ) : ℝ) ^ (2 * a))⁻¹ := by
      funext n
      rw [← mul_inv, ← pow_add, two_mul]
    rw [he]
    exact h
  have h := hasSum_lt (fun n : ℕ+ => by positivity) hS hT
  rw [multipleZeta_pair, h.tsum_eq]
  ring

/-- Value. `ζ(2, 2) = π⁴ / 120`. -/
theorem multipleZeta_two_two : multipleZeta [2, 2] = π ^ 4 / 120 := by
  have h := two_mul_multipleZeta_pair_self 2 le_rfl
  rw [multipleZeta_two] at h
  have h4 : multipleZeta [2 * 2] = π ^ 4 / 90 := multipleZeta_four
  rw [h4] at h
  linarith

/-! ### Convergence and conventions -/

/-- Property. At an admissible index, non-empty with positive exponents and last exponent at
least two, the series converges and the multiple zeta value is its sum. -/
theorem hasSum_multipleZeta (s : List ℕ) (hs : IsAdmissible s) :
    HasSum (fun n : Fin s.length ↪o ℕ+ => ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹) (multipleZeta s) :=
  hasSum_of_isAdmissible s hs

/-- Property. The multiple zeta value at an admissible index is positive. -/
theorem multipleZeta_pos (s : List ℕ) (hs : IsAdmissible s) : 0 < multipleZeta s := by
  have hterm : ∀ n : Fin s.length ↪o ℕ+, 0 < ∏ i, (((n i : ℕ) : ℝ) ^ s[i])⁻¹ := fun n =>
    Finset.prod_pos fun i _ => inv_pos.2 (pow_pos (by exact_mod_cast (n i).pos) _)
  let e : Fin s.length ↪o ℕ+ := OrderEmbedding.ofStrictMono (fun i => Nat.succPNat i.val)
    (Nat.succPNat_strictMono.comp fun _ _ h => h)
  exact (hasSum_of_isAdmissible s hs).summable.tsum_pos (fun n => (hterm n).le) e (hterm e)

/-- Convention. When the last exponent is one the series does not converge, and the value is
zero. -/
theorem multipleZeta_eq_zero_of_getLast_eq_one (s : List ℕ) (hne : s ≠ [])
    (h : s.getLast hne = 1) : multipleZeta s = 0 := by
  have hk : 0 < s.length := List.length_pos_iff.2 hne
  have hl : s[(⟨s.length - 1, Nat.sub_lt hk Nat.one_pos⟩ : Fin s.length)] = 1 :=
    (List.getLast_eq_getElem hne).symm.trans h
  exact tsum_eq_zero_of_not_summable (not_summable_of_last_eq_one hk (fun i => s[i]) hl)

/-- Property. For a non-empty list of positive exponents the value is positive, the sum of a
convergent series of positive terms, exactly when the last exponent is at least two. -/
theorem multipleZeta_pos_iff (s : List ℕ) (hne : s ≠ []) (hpos : ∀ a ∈ s, 1 ≤ a) :
    0 < multipleZeta s ↔ 2 ≤ s.getLast hne := by
  constructor
  · intro h
    by_contra hlast
    have h1 : s.getLast hne = 1 :=
      le_antisymm (by omega) (hpos _ (List.getLast_mem hne))
    rw [multipleZeta_eq_zero_of_getLast_eq_one s hne h1] at h
    exact lt_irrefl _ h
  · intro h
    refine multipleZeta_pos s ⟨List.length_pos_iff.2 hne, hpos, fun a ha => ?_⟩
    rw [List.getLast?_eq_some_getLast hne, Option.mem_def, Option.some.injEq] at ha
    rw [← ha]
    exact h

/-- Value. The series of `ζ(1)` is the harmonic series, which does not converge. -/
theorem multipleZeta_one : multipleZeta [1] = 0 :=
  multipleZeta_eq_zero_of_getLast_eq_one [1] (by simp) rfl

/-- Convention. The last exponent belongs to the largest index: `ζ(1, 2)`, the sum of
`1 / (n m ^ 2)` over `n < m`, converges. -/
theorem multipleZeta_one_two_pos : 0 < multipleZeta [1, 2] :=
  multipleZeta_pos [1, 2] (by simp [IsAdmissible])

/-- Convention. The series of the index `(2, 1)`, the sum of `1 / (n ^ 2 m)` over `n < m`, does
not converge; in the opposite order of arguments it would be the series of `ζ(1, 2)`. -/
theorem multipleZeta_two_one : multipleZeta [2, 1] = 0 :=
  multipleZeta_eq_zero_of_getLast_eq_one [2, 1] (by simp) rfl

/-- Convention. The empty list has the value `1`. -/
theorem multipleZeta_nil : multipleZeta [] = 1 := by
  let e : Fin 0 ↪o ℕ+ := OrderEmbedding.ofStrictMono Fin.elim0 fun i => i.elim0
  change ∑' n : Fin 0 ↪o ℕ+, ∏ i : Fin 0, (((n i : ℕ) : ℝ) ^ ([] : List ℕ)[i])⁻¹ = 1
  rw [tsum_eq_single e fun n hn => absurd (RelEmbedding.ext fun i => i.elim0) hn]
  exact Finset.prod_empty

end MultipleZeta.Sanity

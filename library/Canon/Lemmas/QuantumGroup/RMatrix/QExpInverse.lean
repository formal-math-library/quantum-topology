/-
The inverse of a q-exponential in the h-adic topology.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiExpansion

/-!
# The inverse of a `q`-exponential

For a unit `P` of `k⟦X⟧` whose numbers `(n)_P = 1 + P + ⋯ + P^(n-1)`, `n ≥ 1`, are invertible and
a multiple `x` of `h` in a separated and complete algebra, the `q`-exponentials at the bases `P`
and `P⁻¹` satisfy `exp_P (x) · exp_{P⁻¹} (-x) = 1` (`Hadic.qExp_mul_qExp_inv_neg`).  The
coefficients of the product are the alternating sums
`∑_{i + j = n} (-1)^j / ((i)_P! (j)_{P⁻¹}!)`, which vanish for `n ≥ 1`
(`Hadic.sum_antidiagonal_neg_one_pow_mul_eq_zero`).
-/

open PowerSeries

namespace Hadic

/-- Let `a`, `b`, `α`, `β` be sequences in a commutative ring with `a 0 = b 0 = 0`,
`a (i + 1) α (i + 1) = α i`, `b (j + 1) β (j + 1) = β j` and `a (n + 1) = a i + P ^ n b j` for
`i + j = n + 1`, as for `a n = (n)_P`, `b n = (n)_{P⁻¹}`, `α n = 1 / (n)_P!` and
`β n = 1 / (n)_{P⁻¹}!`.  If the `a (n + 1)` are invertible, then the alternating sums
`∑_{i + j = n + 1} (-1)^j α i β j` vanish. -/
theorem sum_antidiagonal_neg_one_pow_mul_eq_zero {R : Type*} [CommRing R] (P : R)
    {a b α β : ℕ → R} (ha0 : a 0 = 0) (hb0 : b 0 = 0) (ha : ∀ i, a (i + 1) * α (i + 1) = α i)
    (hb : ∀ j, b (j + 1) * β (j + 1) = β j)
    (hab : ∀ n, ∀ p ∈ Finset.antidiagonal (n + 1), a (n + 1) = a p.1 + P ^ n * b p.2)
    (hu : ∀ n, IsUnit (a (n + 1))) (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal (n + 1), (-1) ^ p.2 * (α p.1 * β p.2) = 0 := by
  have step : ∀ n, a (n + 1) * ∑ p ∈ Finset.antidiagonal (n + 1), (-1) ^ p.2 * (α p.1 * β p.2) =
      (1 - P ^ n) * ∑ p ∈ Finset.antidiagonal n, (-1) ^ p.2 * (α p.1 * β p.2) := by
    intro n
    have h1 : a (n + 1) * ∑ p ∈ Finset.antidiagonal (n + 1), (-1) ^ p.2 * (α p.1 * β p.2) =
        ∑ p ∈ Finset.antidiagonal (n + 1), (-1) ^ p.2 * ((a p.1 * α p.1) * β p.2) +
          P ^ n * ∑ p ∈ Finset.antidiagonal (n + 1),
            (-1) ^ p.2 * (α p.1 * (b p.2 * β p.2)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hab n p hp]
      ring
    have h2 : ∑ p ∈ Finset.antidiagonal (n + 1), (-1) ^ p.2 * ((a p.1 * α p.1) * β p.2) =
        ∑ p ∈ Finset.antidiagonal n, (-1) ^ p.2 * (α p.1 * β p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ, ha0, zero_mul, zero_mul, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun p _ => by rw [ha]
    have h3 : ∑ p ∈ Finset.antidiagonal (n + 1), (-1) ^ p.2 * (α p.1 * (b p.2 * β p.2)) =
        -∑ p ∈ Finset.antidiagonal n, (-1) ^ p.2 * (α p.1 * β p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ', hb0, zero_mul, mul_zero, mul_zero, zero_add,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [hb, pow_succ]; ring
    rw [h1, h2, h3]
    ring
  induction n with
  | zero =>
    have h := step 0
    rw [pow_zero, sub_self, zero_mul] at h
    exact (hu 0).mul_right_eq_zero.1 h
  | succ n ih =>
    have h := step (n + 1)
    rw [ih, mul_zero] at h
    exact (hu (n + 1)).mul_right_eq_zero.1 h

/-- `(n + 1)_P = (i)_P + P ^ n (j)_{P'}` for `i + j = n + 1` and `P P' = 1`. -/
theorem sum_range_pow_eq_add_of_mul_eq_one {R : Type*} [CommRing R] {P P' : R} (h : P * P' = 1)
    (n : ℕ) (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal (n + 1)) :
    ∑ l ∈ Finset.range (n + 1), P ^ l =
      ∑ l ∈ Finset.range p.1, P ^ l + P ^ n * ∑ l ∈ Finset.range p.2, P' ^ l := by
  obtain ⟨i, j⟩ := p
  rw [Finset.mem_antidiagonal] at hp
  change i + j = n + 1 at hp
  change ∑ l ∈ Finset.range (n + 1), P ^ l =
    ∑ l ∈ Finset.range i, P ^ l + P ^ n * ∑ l ∈ Finset.range j, P' ^ l
  rw [← hp, Finset.sum_range_add, Finset.mul_sum, ← Finset.sum_range_reflect (fun l => P ^ (i + l))]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl' : l < j := Finset.mem_range.1 hl
  have e : n = i + (j - 1 - l) + l := by omega
  have h' : P ^ l * P' ^ l = 1 := by rw [← mul_pow, h, one_pow]
  calc P ^ (i + (j - 1 - l)) = P ^ (i + (j - 1 - l)) * (P ^ l * P' ^ l) := by rw [h', mul_one]
    _ = P ^ n * P' ^ l := by rw [← mul_assoc, ← pow_add, ← e]

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- **The inverse of a `q`-exponential.**  For a unit `P` of `k⟦X⟧` whose numbers
`(n)_P = 1 + P + ⋯ + P^(n-1)`, `n ≥ 1`, are invertible and a multiple `x` of `h` in a separated
and complete algebra, `exp_P (x) · exp_{P⁻¹} (-x) = 1`. -/
theorem qExp_mul_qExp_inv_neg [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (P : k⟦X⟧ˣ)
    (hP : ∀ n : ℕ, IsUnit (∑ l ∈ Finset.range (n + 1), (P : k⟦X⟧) ^ l)) {x : A}
    (hx : ∃ y : A, x = (X : k⟦X⟧) • y) :
    qExp k (P : k⟦X⟧) x * qExp k ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) (-x) = 1 := by
  have hx' : ∃ y : A, -x = (X : k⟦X⟧) • y := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨-y, (smul_neg _ _).symm⟩
  have hP' : ∀ n : ℕ, IsUnit (∑ l ∈ Finset.range (n + 1), ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) := by
    intro n
    have e : (∑ l ∈ Finset.range (n + 1), ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) * (P : k⟦X⟧) ^ n =
        ∑ l ∈ Finset.range (n + 1), (P : k⟦X⟧) ^ l := by
      rw [Finset.sum_mul, ← Finset.sum_range_reflect (fun l => (P : k⟦X⟧) ^ l)]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' : l < n + 1 := Finset.mem_range.1 hl
      have e' : n = (n + 1 - 1 - l) + l := by omega
      have h' : ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l * (P : k⟦X⟧) ^ l = 1 := by
        rw [← mul_pow, Units.inv_mul, one_pow]
      calc ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l * (P : k⟦X⟧) ^ n
          = ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l * (P : k⟦X⟧) ^ l * (P : k⟦X⟧) ^ (n + 1 - 1 - l) := by
            rw [mul_assoc, ← pow_add, add_comm, ← e']
        _ = (P : k⟦X⟧) ^ (n + 1 - 1 - l) := by rw [h', one_mul]
    have hu := hP n
    rw [← e] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hrec : ∀ (Q : k⟦X⟧), (∀ n : ℕ, IsUnit (∑ l ∈ Finset.range (n + 1), Q ^ l)) → ∀ i : ℕ,
      (∑ l ∈ Finset.range (i + 1), Q ^ l) *
          Ring.inverse (∏ j ∈ Finset.range (i + 1), ∑ l ∈ Finset.range (j + 1), Q ^ l) =
        Ring.inverse (∏ j ∈ Finset.range i, ∑ l ∈ Finset.range (j + 1), Q ^ l) := by
    intro Q hQ i
    rw [Finset.prod_range_succ, Ring.mul_inverse_rev, ← mul_assoc, Ring.mul_inverse_cancel _ (hQ i),
      one_mul]
  have h0 := (hasSum_tsum_smul_pow k
    (fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (P : k⟦X⟧) ^ l))
    hx).mul_antidiagonal k (hasSum_tsum_smul_pow k
    (fun m : ℕ => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
      ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l)) hx')
  have e : (fun n : ℕ => ∑ p ∈ Finset.antidiagonal n,
        (Ring.inverse (∏ j ∈ Finset.range p.1, ∑ l ∈ Finset.range (j + 1), (P : k⟦X⟧) ^ l) •
            x ^ p.1) *
          (Ring.inverse (∏ j ∈ Finset.range p.2, ∑ l ∈ Finset.range (j + 1),
            ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) • (-x) ^ p.2)) =
      fun n : ℕ => if n = 0 then (1 : A) else 0 := by
    funext n
    have e1 : ∑ p ∈ Finset.antidiagonal n,
        (Ring.inverse (∏ j ∈ Finset.range p.1, ∑ l ∈ Finset.range (j + 1), (P : k⟦X⟧) ^ l) •
            x ^ p.1) *
          (Ring.inverse (∏ j ∈ Finset.range p.2, ∑ l ∈ Finset.range (j + 1),
            ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l) • (-x) ^ p.2) =
        (∑ p ∈ Finset.antidiagonal n, (-1) ^ p.2 *
          (Ring.inverse (∏ j ∈ Finset.range p.1, ∑ l ∈ Finset.range (j + 1), (P : k⟦X⟧) ^ l) *
            Ring.inverse (∏ j ∈ Finset.range p.2, ∑ l ∈ Finset.range (j + 1),
              ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l))) • x ^ n := by
      have hneg : ∀ j : ℕ, (-x) ^ j = ((-1 : k⟦X⟧) ^ j) • x ^ j := fun j => by
        rw [← neg_one_smul k⟦X⟧ x, smul_pow]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hneg, smul_smul, smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.1 hp]
      congr 1
      ring
    rw [e1]
    rcases n with _ | n
    · simp
    · have hz := sum_antidiagonal_neg_one_pow_mul_eq_zero (P : k⟦X⟧)
        (a := fun m => ∑ l ∈ Finset.range m, (P : k⟦X⟧) ^ l)
        (b := fun m => ∑ l ∈ Finset.range m, ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l)
        (α := fun m => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
          (P : k⟦X⟧) ^ l))
        (β := fun m => Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
          ((P⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) ^ l))
        (Finset.sum_range_zero _) (Finset.sum_range_zero _) (hrec _ hP) (hrec _ hP')
        (sum_range_pow_eq_add_of_mul_eq_one (Units.mul_inv P)) hP n
      beta_reduce at hz
      rw [hz, zero_smul, if_neg (Nat.succ_ne_zero n)]
  rw [e] at h0
  have h1 := hasSum_of_eq_zero k (x := fun n : ℕ => if n = 0 then (1 : A) else 0) {0}
    fun i hi => if_neg (by simpa using hi)
  rw [Finset.sum_singleton, if_pos rfl] at h1
  rw [qExp_eq_tsum_smul k _ (isUnit_prod_sum_range_pow_of_forall hP),
    qExp_eq_tsum_smul k _ (isUnit_prod_sum_range_pow_of_forall hP')]
  exact h0.unique k h1

end Hadic

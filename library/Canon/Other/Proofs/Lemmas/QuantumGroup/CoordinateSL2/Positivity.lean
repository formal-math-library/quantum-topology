import Canon.Other.Proofs.QuantumGroup.CoordinateSL2
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Positivity of Kashiwara's basis of the quantum coordinate algebra

A product of two members of the canonical basis of `O_q(SL(2))` is a combination of members with
coefficients in `ℕ[q, q⁻¹]`: multiplication by a generator on the right already has this
property.
-/

noncomputable section

namespace Canon

section positiveSpan

variable {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- The finite sums of members of `B`, each multiplied by an integral power of `v`. -/
abbrev positiveSpan (v : Rˣ) (B : Set M) : AddSubmonoid M :=
  AddSubmonoid.closure {z | ∃ k : ℤ, ∃ b ∈ B, z = ((v ^ k : Rˣ) : R) • b}

variable {v : Rˣ} {B : Set M}

lemma smul_mem_positiveSpan_of_mem (k : ℤ) {b : M} (hb : b ∈ B) :
    ((v ^ k : Rˣ) : R) • b ∈ positiveSpan v B :=
  AddSubmonoid.subset_closure ⟨k, b, hb, rfl⟩

lemma mem_positiveSpan_of_mem {b : M} (hb : b ∈ B) : b ∈ positiveSpan v B := by
  simpa using smul_mem_positiveSpan_of_mem (v := v) 0 hb

lemma zpow_smul_mem_positiveSpan (k : ℤ) {x : M} (hx : x ∈ positiveSpan v B) :
    ((v ^ k : Rˣ) : R) • x ∈ positiveSpan v B := by
  induction hx using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨j, b, hb, rfl⟩ := hz
    rw [smul_smul, ← Units.val_mul, ← zpow_add]
    exact smul_mem_positiveSpan_of_mem _ hb
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb

end positiveSpan

namespace CoordinateSL2

variable {R : Type*} [CommRing R] {q : Rˣ}

/-- Elements that commute up to a factor: the powers of one pass the other up to the power of
the factor. -/
lemma pow_mul_eq_smul {A : Type*} [Ring A] [Algebra R A] {x y : A} {k : ℤ}
    (h : x * y = ((q ^ k : Rˣ) : R) • (y * x)) (n : ℕ) :
    x ^ n * y = ((q ^ (k * n) : Rˣ) : R) • (y * x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, mul_assoc,
      ← pow_succ', smul_smul, ← Units.val_mul, ← zpow_add]
    congr 3
    push_cast
    ring

lemma monomial_a_mem (l m n : ℕ) :
    gen (q := q) .c ^ l * gen .a ^ m * gen .b ^ n ∈ canonicalBasis q :=
  .inl ⟨l, m, n, rfl⟩

lemma monomial_d_mem (l m n : ℕ) :
    gen (q := q) .c ^ l * gen .d ^ m * gen .b ^ n ∈ canonicalBasis q := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact .inl ⟨l, 0, n, by simp⟩
  · exact .inr ⟨l, m, n, hm, rfl⟩

lemma b_pow_mul_a (n : ℕ) :
    gen (q := q) .b ^ n * gen .a = ((q ^ (n : ℤ) : Rˣ) : R) • (gen .a * gen .b ^ n) := by
  simpa using pow_mul_eq_smul (q := q) (k := 1) (by simpa using eq_of_rel (q := q) .b_a) n

lemma b_pow_mul_d (n : ℕ) :
    gen (q := q) .b ^ n * gen .d = ((q ^ (-n : ℤ) : Rˣ) : R) • (gen .d * gen .b ^ n) := by
  have h : gen (q := q) .b * gen .d = ((q ^ (-1 : ℤ) : Rˣ) : R) • (gen .d * gen .b) := by
    rw [eq_of_rel (q := q) .d_b, smul_smul]; simp
  simpa using pow_mul_eq_smul h n

lemma a_pow_mul_c (m : ℕ) :
    gen (q := q) .a ^ m * gen .c = ((q ^ (-m : ℤ) : Rˣ) : R) • (gen .c * gen .a ^ m) := by
  have h : gen (q := q) .a * gen .c = ((q ^ (-1 : ℤ) : Rˣ) : R) • (gen .c * gen .a) := by
    rw [eq_of_rel (q := q) .c_a, smul_smul]; simp
  simpa using pow_mul_eq_smul h m

lemma d_pow_mul_c (m : ℕ) :
    gen (q := q) .d ^ m * gen .c = ((q ^ (m : ℤ) : Rˣ) : R) • (gen .c * gen .d ^ m) := by
  simpa using pow_mul_eq_smul (q := q) (k := 1) (by simpa using eq_of_rel (q := q) .d_c) m

lemma b_mul_c_pow (n : ℕ) : gen (q := q) .b ^ n * gen .c = gen .c * gen .b ^ n :=
  (Commute.pow_right (eq_of_rel (q := q) .c_b) n).eq.symm

/-- The monomials `c ^ l * a ^ m * b ^ n` and `c ^ l * d ^ m * b ^ n` with at most `k` factors. -/
def monomialsUpTo (q : Rˣ) (k : ℕ) : Set (CoordinateSL2 q) :=
  {x | ∃ l m n : ℕ, l + m + n ≤ k ∧
    (x = gen .c ^ l * gen .a ^ m * gen .b ^ n ∨
      0 < m ∧ x = gen .c ^ l * gen .d ^ m * gen .b ^ n)}

lemma monomial_a_mem_upTo {k l m n : ℕ} (h : l + m + n ≤ k) :
    gen (q := q) .c ^ l * gen .a ^ m * gen .b ^ n ∈ monomialsUpTo q k :=
  ⟨l, m, n, h, .inl rfl⟩

lemma monomial_d_mem_upTo {k l m n : ℕ} (h : l + m + n ≤ k) :
    gen (q := q) .c ^ l * gen .d ^ m * gen .b ^ n ∈ monomialsUpTo q k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨l, 0, n, h, .inl (by simp)⟩
  · exact ⟨l, m, n, h, .inr ⟨hm, rfl⟩⟩

/-- Right multiplication by a generator raises the number of factors by at most one, with
positive coefficients. -/
lemma mul_gen_mem_positiveSpan_upTo {k : ℕ} {x : CoordinateSL2 q} (hx : x ∈ monomialsUpTo q k)
    (e : Entry) : x * gen e ∈ positiveSpan q (monomialsUpTo q (k + 1)) := by
  have hc : ∀ {y : CoordinateSL2 q} {k : ℤ} (l n : ℕ),
      y * gen .c = ((q ^ k : Rˣ) : R) • (gen .c * y) →
      gen .c ^ l * y * gen .b ^ n * gen .c =
        ((q ^ k : Rˣ) : R) • (gen .c ^ (l + 1) * y * gen .b ^ n) :=
    fun {y k} l n h => by
      rw [mul_assoc, b_mul_c_pow, mul_assoc (gen .c ^ l), ← mul_assoc y, h, smul_mul_assoc,
        mul_smul_comm, pow_succ]
      simp only [mul_assoc]
  obtain ⟨l, m, n, hk, rfl | ⟨hm, rfl⟩⟩ := hx
  · obtain rfl | rfl | rfl | rfl := e.eq_or
    · rw [mul_assoc, b_pow_mul_a, mul_smul_comm, ← mul_assoc, mul_assoc (gen .c ^ l), ← pow_succ]
      exact smul_mem_positiveSpan_of_mem _ (monomial_a_mem_upTo (by omega))
    · rw [mul_assoc, ← pow_succ]
      exact mem_positiveSpan_of_mem (monomial_a_mem_upTo (by omega))
    · rw [hc l n (a_pow_mul_c m)]
      exact smul_mem_positiveSpan_of_mem _ (monomial_a_mem_upTo (by omega))
    · cases m with
      | zero =>
        rw [pow_zero, mul_one, mul_assoc, b_pow_mul_d, mul_smul_comm, ← mul_assoc,
          show gen .c ^ l * gen .d = gen .c ^ l * gen .d ^ 1 by rw [pow_one]]
        exact smul_mem_positiveSpan_of_mem _ (monomial_d_mem_upTo (by omega))
      | succ m =>
        have hbc : gen (q := q) .a ^ m * (gen .b * gen .c) * gen .b ^ n =
            ((q ^ (-m : ℤ) : Rˣ) : R) • (gen .c * gen .a ^ m * gen .b ^ (n + 1)) := by
          rw [← eq_of_rel (q := q) .c_b, pow_succ', ← mul_assoc (gen .a ^ m), a_pow_mul_c]
          simp only [smul_mul_assoc, mul_assoc]
        have e1 : gen (q := q) .c ^ l * gen .a ^ (m + 1) * gen .b ^ n * gen .d =
            ((q ^ (-n : ℤ) : Rˣ) : R) • (gen .c ^ l * gen .a ^ m * gen .b ^ n +
              ((q ^ (-1 : ℤ) : Rˣ) : R) • ((q ^ (-m : ℤ) : Rˣ) : R) •
                (gen .c ^ (l + 1) * gen .a ^ m * gen .b ^ (n + 1))) := by
          rw [mul_assoc, b_pow_mul_d, mul_smul_comm]
          congr 1
          rw [pow_succ (gen .a), mul_assoc (gen .c ^ l), ← mul_assoc (gen .a ^ m * gen .a),
            mul_assoc (gen .a ^ m) (gen .a),
            eq_of_rel (q := q) .a_d, zpow_neg_one, mul_add, mul_one, add_mul, mul_add,
            mul_smul_comm, smul_mul_assoc, hbc, mul_smul_comm, mul_smul_comm, pow_succ (gen .c) l]
          simp only [mul_assoc]
        rw [e1]
        refine zpow_smul_mem_positiveSpan _ (add_mem
          (mem_positiveSpan_of_mem (monomial_a_mem_upTo (by omega)))
          (zpow_smul_mem_positiveSpan _ ?_))
        exact smul_mem_positiveSpan_of_mem _ (monomial_a_mem_upTo (by omega))
  · obtain rfl | rfl | rfl | rfl := e.eq_or
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hbc : gen (q := q) .d ^ m * (gen .b * gen .c) * gen .b ^ n =
          ((q ^ (m : ℤ) : Rˣ) : R) • (gen .c * gen .d ^ m * gen .b ^ (n + 1)) := by
        rw [← eq_of_rel (q := q) .c_b, pow_succ', ← mul_assoc (gen .d ^ m), d_pow_mul_c]
        simp only [smul_mul_assoc, mul_assoc]
      have e1 : gen (q := q) .c ^ l * gen .d ^ (m + 1) * gen .b ^ n * gen .a =
          ((q ^ (n : ℤ) : Rˣ) : R) • (gen .c ^ l * gen .d ^ m * gen .b ^ n +
            ((q ^ (1 : ℤ) : Rˣ) : R) • ((q ^ (m : ℤ) : Rˣ) : R) •
              (gen .c ^ (l + 1) * gen .d ^ m * gen .b ^ (n + 1))) := by
        rw [mul_assoc, b_pow_mul_a, mul_smul_comm]
        congr 1
        rw [pow_succ (gen .d), mul_assoc (gen .c ^ l), ← mul_assoc (gen .d ^ m * gen .d),
          mul_assoc (gen .d ^ m) (gen .d),
          eq_of_rel (q := q) .d_a, zpow_one, mul_add, mul_one, add_mul, mul_add,
          mul_smul_comm, smul_mul_assoc, hbc, mul_smul_comm, mul_smul_comm, pow_succ (gen .c) l]
        simp only [mul_assoc]
      rw [e1]
      exact zpow_smul_mem_positiveSpan _ (add_mem (mem_positiveSpan_of_mem (monomial_d_mem_upTo
        (by omega)))
        (zpow_smul_mem_positiveSpan _ (smul_mem_positiveSpan_of_mem _ (monomial_d_mem_upTo
          (by omega)))))
    · rw [mul_assoc, ← pow_succ]
      exact mem_positiveSpan_of_mem (monomial_d_mem_upTo (by omega))
    · rw [hc l n (d_pow_mul_c m)]
      exact smul_mem_positiveSpan_of_mem _ (monomial_d_mem_upTo (by omega))
    · rw [mul_assoc, b_pow_mul_d, mul_smul_comm, ← mul_assoc, mul_assoc (gen .c ^ l), ← pow_succ]
      exact smul_mem_positiveSpan_of_mem _ (monomial_d_mem_upTo (by omega))

/-- Right multiplication by a generator keeps combinations of the canonical basis positive. -/
lemma mul_gen_mem_positiveSpan {x : CoordinateSL2 q} (hx : x ∈ canonicalBasis q) (e : Entry) :
    x * gen e ∈ positiveSpan q (canonicalBasis q) := by
  obtain ⟨k, hk⟩ : ∃ k, x ∈ monomialsUpTo q k := by
    rcases hx with ⟨l, m, n, rfl⟩ | ⟨l, m, n, -, rfl⟩
    exacts [⟨_, monomial_a_mem_upTo le_rfl⟩, ⟨_, monomial_d_mem_upTo le_rfl⟩]
  refine AddSubmonoid.closure_mono ?_ (mul_gen_mem_positiveSpan_upTo hk e)
  rintro _ ⟨j, z, ⟨l, m, n, -, rfl | ⟨-, rfl⟩⟩, rfl⟩
  exacts [⟨j, _, monomial_a_mem l m n, rfl⟩, ⟨j, _, monomial_d_mem l m n, rfl⟩]

/-- Combinations of the canonical basis with coefficients in `ℕ[q, q⁻¹]` are closed under
products. -/
theorem mul_mem_positiveSpan {x y : CoordinateSL2 q}
    (hx : x ∈ positiveSpan q (canonicalBasis q)) (hy : y ∈ positiveSpan q (canonicalBasis q)) :
    x * y ∈ positiveSpan q (canonicalBasis q) := by
  have hgen : ∀ e z, z ∈ positiveSpan q (canonicalBasis q) →
      z * gen e ∈ positiveSpan q (canonicalBasis q) := fun e z hz => by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨k, b, hb, rfl⟩ := hz
      rw [smul_mul_assoc]
      exact zpow_smul_mem_positiveSpan k (mul_gen_mem_positiveSpan hb e)
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  have hpow : ∀ e n z, z ∈ positiveSpan q (canonicalBasis q) →
      z * gen e ^ n ∈ positiveSpan q (canonicalBasis q) := fun e n => by
    induction n with
    | zero => simp
    | succ n ih => intro z hz; rw [pow_succ, ← mul_assoc]; exact hgen e _ (ih z hz)
  induction hy using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨k, b, hb, rfl⟩ := hz
    rw [mul_smul_comm]
    refine zpow_smul_mem_positiveSpan k ?_
    rcases hb with ⟨l, m, n, rfl⟩ | ⟨l, m, n, -, rfl⟩ <;> rw [← mul_assoc, ← mul_assoc] <;>
      exact hpow _ n _ (hpow _ m _ (hpow _ l _ hx))
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb

end CoordinateSL2

end Canon

end

import Canon.NumberTheory.NumberField.Ideal.Splitting
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Norm.Defs

open Ideal UniqueFactorizationMonoid

namespace IdealSplittingSanity

/-- The coordinates `z ↦ (re z, im z)` of `ℤ[i]` over `ℤ`. -/
private def coordEquiv : GaussianInt ≃ₗ[ℤ] (Fin 2 → ℤ) where
  toFun z := ![z.re, z.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp [zsmul_eq_mul]
  left_inv z := by simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The basis `1, i` of `ℤ[i]` over `ℤ`. -/
private noncomputable def gaussBasis : Module.Basis (Fin 2) ℤ GaussianInt :=
  Module.Basis.ofEquivFun coordEquiv

local instance : Module.Free ℤ GaussianInt := Module.Free.of_basis gaussBasis

local instance : Module.Finite ℤ GaussianInt := Module.Finite.of_basis gaussBasis

/-- The norm of `ℤ[i]/ℤ` is `re² + im²`. -/
private theorem algebraNorm_eq (z : GaussianInt) :
    Algebra.norm ℤ z = z.re * z.re + z.im * z.im := by
  classical
  rw [Algebra.norm_eq_matrix_det gaussBasis, Matrix.det_fin_two]
  simp [Algebra.leftMulMatrix_eq_repr_mul, gaussBasis, coordEquiv]

/-- The norm of the principal ideal `(z)` of `ℤ[i]`. -/
private theorem absNorm_span (z : GaussianInt) :
    absNorm (span {z}) = (z.re * z.re + z.im * z.im).natAbs := by
  rw [absNorm_span_singleton, algebraNorm_eq]

/-- `pℤ[i]` is the principal ideal `(p)` of `ℤ[i]`. -/
private theorem map_span_int (n : ℤ) :
    (span {n}).map (algebraMap ℤ GaussianInt) = span {(n : GaussianInt)} := by
  rw [map_span, Set.image_singleton, algebraMap_int_eq, eq_intCast]

/-- A prime of `ℤ[i]` containing a prime number `q` lies over `(q)`. -/
private theorem liesOver_of_mem {P : Ideal GaussianInt} [P.IsPrime] {q : ℤ}
    (hq : (span {q}).IsMaximal) (h : (q : GaussianInt) ∈ P) : P.LiesOver (span {q}) := by
  refine ⟨hq.eq_of_le IsPrime.ne_top' ?_⟩
  rw [span_le, Set.singleton_subset_iff, SetLike.mem_coe, under_def, mem_comap]
  simpa using h

/-- A prime of `ℤ[i]` lying over `(q)` contains `q`. -/
private theorem mem_of_liesOver' (P : Ideal GaussianInt) (q : ℤ) [P.LiesOver (span {q})] :
    (q : GaussianInt) ∈ P := by
  simpa using (mem_of_liesOver P (span {q}) q).mp (mem_span_singleton_self q)

/-- A nonzero prime of `ℤ[i]` is maximal, and a prime containing it equals it. -/
private theorem eq_of_le {Q P : Ideal GaussianInt} [hP : P.IsPrime] (hQ : Q.IsPrime)
    (hQ0 : Q ≠ ⊥) (h : Q ≤ P) : P = Q :=
  ((hQ.isMaximal hQ0).eq_of_le hP.ne_top h).symm

private theorem maximal_two : (span {(2 : ℤ)}).IsMaximal := by
  simpa using Int.ideal_span_isMaximal_of_prime 2

private theorem maximal_three : (span {(3 : ℤ)}).IsMaximal := by
  simpa using Int.ideal_span_isMaximal_of_prime 3

private theorem maximal_five : (span {(5 : ℤ)}).IsMaximal := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  simpa using Int.ideal_span_isMaximal_of_prime 5

/-- The prime `(1 + i)` above `2`. -/
private def P2 : Ideal GaussianInt := span {⟨1, 1⟩}

/-- The prime `(3)` of `ℤ[i]`. -/
private def P3 : Ideal GaussianInt := span {3}

/-- The primes `(2 + i)` and `(2 − i)` above `5`. -/
private def Q5 : Ideal GaussianInt := span {⟨2, 1⟩}

private def Q5' : Ideal GaussianInt := span {⟨2, -1⟩}

private theorem P2_isPrime : P2.IsPrime :=
  isPrime_of_irreducible_absNorm (by rw [P2, absNorm_span]; exact Nat.prime_two)

private theorem P3_isPrime : P3.IsPrime := by
  rw [P3, span_singleton_prime (by decide)]
  simpa using GaussianInt.prime_of_nat_prime_of_mod_four_eq_three 3 (by norm_num)

private theorem Q5_isPrime : Q5.IsPrime :=
  isPrime_of_irreducible_absNorm (by rw [Q5, absNorm_span]; exact Nat.prime_five)

private theorem Q5'_isPrime : Q5'.IsPrime :=
  isPrime_of_irreducible_absNorm (by rw [Q5', absNorm_span]; exact Nat.prime_five)

private theorem P2_ne_bot : P2 ≠ ⊥ := by rw [P2, Ne, span_singleton_eq_bot]; decide
private theorem P3_ne_bot : P3 ≠ ⊥ := by rw [P3, Ne, span_singleton_eq_bot]; decide
private theorem Q5_ne_bot : Q5 ≠ ⊥ := by rw [Q5, Ne, span_singleton_eq_bot]; decide
private theorem Q5'_ne_bot : Q5' ≠ ⊥ := by rw [Q5', Ne, span_singleton_eq_bot]; decide

/-- `2ℤ[i] = (1 + i)²`. -/
private theorem map_two : (span {(2 : ℤ)}).map (algebraMap ℤ GaussianInt) = P2 ^ 2 := by
  rw [map_span_int, P2, span_singleton_pow, span_singleton_eq_span_singleton]
  refine ⟨Units.mkOfMulEqOne ⟨0, 1⟩ ⟨0, -1⟩ (by ext <;> simp), ?_⟩
  ext <;> simp [sq]

private theorem map_three : (span {(3 : ℤ)}).map (algebraMap ℤ GaussianInt) = P3 := by
  rw [map_span_int, P3]; simp

/-- `5ℤ[i] = (2 + i)(2 − i)`. -/
private theorem map_five : (span {(5 : ℤ)}).map (algebraMap ℤ GaussianInt) = Q5 * Q5' := by
  rw [map_span_int, Q5, Q5', span_singleton_mul_span_singleton]
  congr 1

private theorem Q5_ne_Q5' : Q5 ≠ Q5' := by
  intro h
  have : (⟨2, -1⟩ : GaussianInt) ∈ Q5 := h ▸ mem_span_singleton_self _
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp this
  rw [Zsqrtd.ext_iff] at hc
  simp at hc
  omega

/-- No prime of `ℤ[i]` lies over the unit ideal of `ℤ`. -/
private theorem primesOver_top : (⊤ : Ideal ℤ).primesOver GaussianInt = ∅ := by
  ext P
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨hP, hPo⟩
  exact IsPrime.ne_top' (hPo.over ▸ rfl : P.under ℤ = ⊤)

/-- In the trivial extension `ℤ/ℤ` the only prime over `(2)` is `(2)`. -/
private theorem eq_of_mem_primesOver_self {P : Ideal ℤ}
    (hP : P ∈ (span {(2 : ℤ)}).primesOver ℤ) : P = span {2} := by
  have := hP.2.over
  rwa [under_def, Algebra.algebraMap_self, comap_id, eq_comm] at this

/-- `e((2)/(2)) = 1` in the trivial extension `ℤ/ℤ`. -/
private theorem ramificationIdx_self : (span {(2 : ℤ)}).ramificationIdx ℤ = 1 := by
  have := maximal_two.isPrime
  exact ramificationIdx_eq_one _ ℤ

/-- `f((2)/(2)) = 1` in the trivial extension `ℤ/ℤ`. -/
private theorem inertiaDeg_self : (span {(2 : ℤ)}).inertiaDeg ℤ = 1 := by
  have := maximal_two.isPrime
  have : (span {(2 : ℤ)}).LiesOver (span {(2 : ℤ)}) :=
    ⟨by rw [under_def, Algebra.algebraMap_self, comap_id]⟩
  have h := natAbs_pow_inertiaDeg (2 : ℤ) (span {(2 : ℤ)})
  rw [absNorm_span_singleton, Algebra.norm_self] at h
  exact Nat.pow_right_injective le_rfl (h.trans (pow_one 2).symm)

private theorem normalizedFactors_prime {P : Ideal GaussianInt} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    normalizedFactors P = {P} := by
  rw [normalizedFactors_irreducible (prime_of_isPrime h0 hP).irreducible, normalize_eq]

local instance : P2.LiesOver (span {(2 : ℤ)}) :=
  have := P2_isPrime
  liesOver_of_mem maximal_two (by
    rw [P2, mem_span_singleton']; exact ⟨⟨1, -1⟩, by ext <;> simp⟩)

local instance : P3.LiesOver (span {(3 : ℤ)}) :=
  have := P3_isPrime
  liesOver_of_mem maximal_three (by rw [P3]; simp)

local instance : Q5.LiesOver (span {(5 : ℤ)}) :=
  have := Q5_isPrime
  liesOver_of_mem maximal_five (by
    rw [Q5, mem_span_singleton']; exact ⟨⟨2, -1⟩, by ext <;> simp⟩)

local instance : Q5'.LiesOver (span {(5 : ℤ)}) :=
  have := Q5'_isPrime
  liesOver_of_mem maximal_five (by
    rw [Q5', mem_span_singleton']; exact ⟨⟨2, 1⟩, by ext <;> simp⟩)

private theorem ramificationIdx_P3 : P3.ramificationIdx ℤ = 1 := by
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(3 : ℤ)}) P3
    (by rw [map_three]; exact P3_ne_bot), map_three, normalizedFactors_prime P3_isPrime P3_ne_bot,
    Multiset.count_singleton_self]

private theorem ramificationIdx_Q5 : Q5.ramificationIdx ℤ = 1 := by
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(5 : ℤ)}) Q5
    (by rw [map_five]; exact mul_ne_zero Q5_ne_bot Q5'_ne_bot), map_five,
    normalizedFactors_mul Q5_ne_bot Q5'_ne_bot, normalizedFactors_prime Q5_isPrime Q5_ne_bot,
    normalizedFactors_prime Q5'_isPrime Q5'_ne_bot]
  simp [Q5_ne_Q5']

private theorem ramificationIdx_Q5' : Q5'.ramificationIdx ℤ = 1 := by
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(5 : ℤ)}) Q5'
    (by rw [map_five]; exact mul_ne_zero Q5_ne_bot Q5'_ne_bot), map_five,
    normalizedFactors_mul Q5_ne_bot Q5'_ne_bot, normalizedFactors_prime Q5_isPrime Q5_ne_bot,
    normalizedFactors_prime Q5'_isPrime Q5'_ne_bot]
  simp [Q5_ne_Q5'.symm]

private theorem inertiaDeg_Q5 : Q5.inertiaDeg ℤ = 1 := by
  have := Q5_isPrime
  have h := natAbs_pow_inertiaDeg (5 : ℤ) Q5
  rw [show absNorm Q5 = 5 ^ 1 by rw [Q5, absNorm_span]; norm_num] at h
  exact Nat.pow_right_injective (by norm_num) h

private theorem inertiaDeg_Q5' : Q5'.inertiaDeg ℤ = 1 := by
  have := Q5'_isPrime
  have h := natAbs_pow_inertiaDeg (5 : ℤ) Q5'
  rw [show absNorm Q5' = 5 ^ 1 by rw [Q5', absNorm_span]; norm_num] at h
  exact Nat.pow_right_injective (by norm_num) h

/-- In `ℤ[i]`, `(1 + i)` divides
`(2)`, that is, `(1 + i)` is a prime of `ℤ[i]` lying over `(2)` (`(2) = (1 + i)²`).
Catalogue: nt-def-a-prime-ideal-lying-over-dividing-another. -/
theorem one_add_I_mem_primesOver_two :
    span {(⟨1, 1⟩ : GaussianInt)} ∈ (span {(2 : ℤ)}).primesOver GaussianInt :=
  ⟨P2_isPrime, inferInstanceAs (P2.LiesOver _)⟩

/-- The numerical norm of `(p) ⊆ ℤ` is `p`
(`|ℤ/pℤ| = p`), for every prime number `p` and indeed every natural number.
Catalogue: nt-def-numerical-norm-of-an-ideal. -/
theorem absNorm_span_natCast (p : ℕ) : absNorm (span {(p : ℤ)}) = p := by
  rw [absNorm_span_singleton, Algebra.norm_self]
  simp

/-- `(2) = (1 + i)²` in `ℤ[i]`, so
`e((1 + i)/(2)) = 2`.
Catalogue: nt-def-ramification-index-2. -/
theorem ramificationIdx_one_add_I :
    (span {(⟨1, 1⟩ : GaussianInt)}).ramificationIdx ℤ = 2 := by
  show P2.ramificationIdx ℤ = 2
  rw [IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(2 : ℤ)}) P2
    (by rw [map_two]; exact pow_ne_zero 2 P2_ne_bot), map_two, normalizedFactors_pow,
    normalizedFactors_prime P2_isPrime P2_ne_bot]
  simp

/-- `ℤ[i]/(3) ≅ 𝔽₉`, so `f((3)/(3)) = 2`.
Catalogue: nt-def-ramification-index-2. -/
theorem inertiaDeg_three : (span {(3 : GaussianInt)}).inertiaDeg ℤ = 2 := by
  show P3.inertiaDeg ℤ = 2
  have := P3_isPrime
  have h := natAbs_pow_inertiaDeg (3 : ℤ) P3
  rw [show absNorm P3 = 3 ^ 2 by rw [P3, absNorm_span]; norm_num] at h
  exact Nat.pow_right_injective (by norm_num) h

/-- `(2)` ramifies in `ℤ[i]`.
Catalogue: nt-def-ramification-index-2. -/
theorem isRamifiedIn_two : (span {(2 : ℤ)}).IsRamifiedIn GaussianInt :=
  ⟨P2, one_add_I_mem_primesOver_two, by rw [P2, ramificationIdx_one_add_I]; norm_num⟩

/-- Non-instance for `nt-def-ramification-index-2`: `(3)` is unramified in `ℤ[i]` (the only
prime above it is `(3)`, with `e = 1`).
Catalogue: nt-def-ramification-index-2. -/
theorem not_isRamifiedIn_three : ¬ (span {(3 : ℤ)}).IsRamifiedIn GaussianInt := by
  rintro ⟨P, ⟨hP, hPo⟩, he⟩
  have h3 := mem_of_liesOver' P 3
  have : P = P3 := eq_of_le P3_isPrime P3_ne_bot (by
    rw [P3, span_le, Set.singleton_subset_iff]; simpa using h3)
  subst this
  rw [ramificationIdx_P3] at he
  exact lt_irrefl 1 he

/-- Degenerate case for `nt-def-ramification-index-2`: in the trivial extension `ℤ/ℤ`
(`n = 1`, so `Σ eᵢfᵢ = 1` forces `e = 1`) the prime `(2)` is unramified.
Catalogue: nt-def-ramification-index-2. -/
theorem not_isRamifiedIn_self : ¬ (span {(2 : ℤ)}).IsRamifiedIn ℤ := by
  rintro ⟨P, hP, he⟩
  rw [eq_of_mem_primesOver_self hP, ramificationIdx_self] at he
  exact lt_irrefl 1 he

/-- Degenerate case for `nt-def-ramification-index-2`: the unit ideal of `ℤ` is not ramified in
`ℤ[i]`, since no prime lies over it (junk value outside the sources' hypotheses).
Catalogue: nt-def-ramification-index-2. -/
theorem not_isRamifiedIn_top : ¬ (⊤ : Ideal ℤ).IsRamifiedIn GaussianInt := by
  rintro ⟨P, hP, -⟩
  rw [primesOver_top] at hP
  exact hP

/-- `(5) = (2 + i)(2 − i)` splits completely in
`ℤ[i]`: both primes above `5` have `e = f = 1`.
Catalogue: nt-def-split-and-inert-primes. -/
theorem splitsCompletelyIn_five : (span {(5 : ℤ)}).SplitsCompletelyIn GaussianInt := by
  rintro P ⟨hP, hPo⟩
  have h5 := mem_of_liesOver' P 5
  have hf : ((5 : ℤ) : GaussianInt) = ⟨2, 1⟩ * ⟨2, -1⟩ := by ext <;> simp
  rw [hf] at h5
  rcases hP.mem_or_mem h5 with h | h
  · have : P = Q5 := eq_of_le Q5_isPrime Q5_ne_bot (by
      rw [Q5, span_le, Set.singleton_subset_iff]; exact h)
    subst this
    exact ⟨ramificationIdx_Q5, inertiaDeg_Q5⟩
  · have : P = Q5' := eq_of_le Q5'_isPrime Q5'_ne_bot (by
      rw [Q5', span_le, Set.singleton_subset_iff]; exact h)
    subst this
    exact ⟨ramificationIdx_Q5', inertiaDeg_Q5'⟩

/-- Non-instance for `nt-def-split-and-inert-primes`: `(3)` does not split completely in
`ℤ[i]`: it is unramified, but its residue degree is `2`.
Catalogue: nt-def-split-and-inert-primes. -/
theorem not_splitsCompletelyIn_three : ¬ (span {(3 : ℤ)}).SplitsCompletelyIn GaussianInt := by
  intro h
  have := (h P3 ⟨P3_isPrime, inferInstance⟩).2
  rw [P3, inertiaDeg_three] at this
  exact absurd this (by norm_num)

/-- Non-instance for `nt-def-split-and-inert-primes`: `(2)` does not split completely in
`ℤ[i]`: its residue degree is `1`, but it ramifies.
Catalogue: nt-def-split-and-inert-primes. -/
theorem not_splitsCompletelyIn_two : ¬ (span {(2 : ℤ)}).SplitsCompletelyIn GaussianInt := by
  intro h
  have := (h P2 one_add_I_mem_primesOver_two).1
  rw [P2, ramificationIdx_one_add_I] at this
  exact absurd this (by norm_num)

/-- `(3)` is inert in `ℤ[i]`: `3ℤ[i]` is prime.
Catalogue: nt-def-split-and-inert-primes. -/
theorem isInertIn_three : (span {(3 : ℤ)}).IsInertIn GaussianInt := by
  rw [IsInertIn, map_three]
  exact P3_isPrime

/-- Non-instance for `nt-def-split-and-inert-primes`: `(2)` is not inert in `ℤ[i]`, although
exactly one prime lies above it: `2ℤ[i] = (1 + i)²` is not prime.
Catalogue: nt-def-split-and-inert-primes. -/
theorem not_isInertIn_two : ¬ (span {(2 : ℤ)}).IsInertIn GaussianInt := by
  intro h
  rw [IsInertIn, map_two] at h
  have h2 := h.mem_of_pow_mem 2 (show (⟨1, 1⟩ : GaussianInt) ^ 2 ∈ P2 ^ 2 by
    rw [P2, span_singleton_pow]; exact mem_span_singleton_self _)
  rw [← map_two, map_span_int, mem_span_singleton'] at h2
  obtain ⟨c, hc⟩ := h2
  rw [Zsqrtd.ext_iff] at hc
  simp at hc
  omega

/-- Non-instance for `nt-def-split-and-inert-primes`: `(5)` is not inert in `ℤ[i]`:
`5 = (2 + i)(2 − i)` and `5 ∤ 2 ± i`.
Catalogue: nt-def-split-and-inert-primes. -/
theorem not_isInertIn_five : ¬ (span {(5 : ℤ)}).IsInertIn GaussianInt := by
  intro h
  rw [IsInertIn, map_span_int] at h
  have hf : ((5 : ℤ) : GaussianInt) = ⟨2, 1⟩ * ⟨2, -1⟩ := by ext <;> simp
  have hm : (⟨2, 1⟩ * ⟨2, -1⟩ : GaussianInt) ∈ span {((5 : ℤ) : GaussianInt)} := by
    rw [← hf]; exact mem_span_singleton_self _
  rcases h.mem_or_mem hm with h' | h' <;>
  · obtain ⟨c, hc⟩ := mem_span_singleton'.mp h'
    rw [Zsqrtd.ext_iff] at hc
    simp at hc
    omega

/-- Degenerate case for `nt-def-split-and-inert-primes`: in the trivial extension `ℤ/ℤ`
(`n = 1`) the prime `(2)` splits completely, with `e = f = 1` at its only prime `(2)`.
Catalogue: nt-def-split-and-inert-primes. -/
theorem splitsCompletelyIn_self : (span {(2 : ℤ)}).SplitsCompletelyIn ℤ := by
  intro P hP
  rw [eq_of_mem_primesOver_self hP]
  exact ⟨ramificationIdx_self, inertiaDeg_self⟩

/-- Degenerate case for `nt-def-split-and-inert-primes`: in the trivial extension `ℤ/ℤ` the
prime `(2)` is inert, since `(2)ℤ = (2)` is prime.
Catalogue: nt-def-split-and-inert-primes. -/
theorem isInertIn_self : (span {(2 : ℤ)}).IsInertIn ℤ := by
  rw [IsInertIn, Algebra.algebraMap_self, map_id]
  exact maximal_two.isPrime

/-- Degenerate case for `nt-def-split-and-inert-primes`: the unit ideal of `ℤ` splits completely
in `ℤ[i]` vacuously, no prime lying over it (junk value outside the sources' hypotheses).
Catalogue: nt-def-split-and-inert-primes. -/
theorem splitsCompletelyIn_top : (⊤ : Ideal ℤ).SplitsCompletelyIn GaussianInt := by
  intro P hP
  rw [primesOver_top] at hP
  exact hP.elim

/-- Degenerate case for `nt-def-split-and-inert-primes`: the unit ideal of `ℤ` is not inert in
`ℤ[i]`, since `⊤ℤ[i] = ⊤` is not prime (junk value outside the sources' hypotheses).
Catalogue: nt-def-split-and-inert-primes. -/
theorem not_isInertIn_top : ¬ (⊤ : Ideal ℤ).IsInertIn GaussianInt := by
  rw [IsInertIn, Ideal.map_top]
  exact fun h ↦ h.ne_top rfl

end IdealSplittingSanity

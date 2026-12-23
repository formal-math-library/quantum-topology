/-
The symmetry of the quantum 6j-symbols under complements of colours at a root of unity.
-/
import Canon.TuraevViro.Admissible
import Canon.TuraevViro.Coefficient
import Canon.Lemmas.TuraevViro.QNumber
import Canon.Lemmas.TuraevViro.RootOfUnity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Complements of colours in the `6j`-symbols at a root of unity

At the level `r` the complement of a colour `i` is `r - 2 - i`.  For an odd `r` and a primitive
`2r`-th root of unity `A`, the quantum `6j`-symbol of an admissible 6-tuple does not change when
the three colours that meet at a vertex of the tetrahedron are replaced by their complements.
The proof reflects the summation index, `z ↦ T₁ + (r - 2) - z`: six of the seven factorials of the
denominator are permuted, and the two remaining factorials are exchanged by
`[n]! [r - 1 - n]! = (-1)^n [r - 1]!`.

Admissibility of triples is stable under the permutations and complements used for this.
-/

namespace TuraevViro

open QuantumGroup

variable {K : Type*} [Field K]

/-- Admissibility is invariant under cyclic permutation of the colours. -/
theorem Admissible.rotate {r i j k : ℕ} (h : Admissible r i j k) : Admissible r j k i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h2, h3, h1, by omega, by omega, by omega,
    by rwa [show j + k + i = i + j + k by ring], by omega⟩

/-- Admissibility does not depend on the order of the last two colours. -/
theorem Admissible.swap_right {r i j k : ℕ} (h : Admissible r i j k) : Admissible r i k j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h1, h3, h2, by omega, by omega, by omega,
    by rwa [show i + k + j = i + j + k by ring], by omega⟩

/-- If `(i, j, k)` is admissible at the level `r`, so is `(r - 2 - i, r - 2 - j, k)`. -/
theorem Admissible.sub_sub {r i j k : ℕ} (h : Admissible r i j k) :
    Admissible r (r - 2 - i) (r - 2 - j) k := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by omega, by omega, h3, by omega, by omega, by omega, ?_, by omega⟩
  rw [Nat.even_iff] at h7 ⊢
  omega

/-- The term of the sum defining a quantum `6j`-symbol, as a function of the summation index `z`,
of the four half sums `T₁, …, T₄` over the faces and of the three half sums `Q₁, Q₂, Q₃` over the
quadrilaterals. -/
def sixJTerm (v : Kˣ) (T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z : ℕ) : K :=
  (-1) ^ z * qFactorial v (z + 1) /
    (qFactorial v (z - T₁) * qFactorial v (z - T₂) * qFactorial v (z - T₃) *
      qFactorial v (z - T₄) * qFactorial v (Q₁ - z) * qFactorial v (Q₂ - z) *
      qFactorial v (Q₃ - z))

/-- A term of the sum of a `6j`-symbol vanishes unless `z ≤ r - 2`, when `[r]_v = 0`. -/
theorem lt_of_sixJTerm_ne_zero {v : Kˣ} {N : ℕ} (h : qInt v ((N + 2 : ℕ) : ℤ) = (0 : K))
    {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z : ℕ} (hz : sixJTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z ≠ 0) : z ≤ N := by
  by_contra hcon
  apply hz
  unfold sixJTerm
  rw [qFactorial_eq_zero_of_qInt_eq_zero (by omega) h (show N + 2 ≤ z + 1 by omega)]
  simp

/-- The reflection `z ↦ T₁ + (r - 2) - z` of the summation index matches the terms of two sums of
`6j`-symbols whose half sums are related by `Q_b' + T_(5-b) = T₁ + (r - 2)` and
`T_a' + Q_(5-a) = T₁ + (r - 2)`, at a root of unity of odd order `r = N + 2`. -/
theorem sixJTerm_reflect {v : Kˣ} {N : ℕ} (hN : Odd N) (hv : v ^ (N + 2) = 1)
    (hne : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (hq : ∀ n, n < N + 2 → qFactorial v n ≠ (0 : K))
    {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ T₂' T₃' T₄' Q₁' Q₂' Q₃' : ℕ}
    (h1 : Q₁' + T₄ = T₁ + N) (h2 : Q₂' + T₃ = T₁ + N) (h3 : Q₃' + T₂ = T₁ + N)
    (h4 : T₂' + Q₃ = T₁ + N) (h5 : T₃' + Q₂ = T₁ + N) (h6 : T₄' + Q₁ = T₁ + N)
    {z : ℕ} (hz1 : T₁ ≤ z) (hz2 : z ≤ N) :
    sixJTerm v T₁ T₂' T₃' T₄' Q₁' Q₂' Q₃' (T₁ + N - z) =
      sixJTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z := by
  have e1 : T₁ + N - z - T₁ = N + 2 - 1 - (z + 1) := by omega
  have e2 : T₁ + N - z - T₂' = Q₃ - z := by omega
  have e3 : T₁ + N - z - T₃' = Q₂ - z := by omega
  have e4 : T₁ + N - z - T₄' = Q₁ - z := by omega
  have e5 : Q₁' - (T₁ + N - z) = z - T₄ := by omega
  have e6 : Q₂' - (T₁ + N - z) = z - T₃ := by omega
  have e7 : Q₃' - (T₁ + N - z) = z - T₂ := by omega
  have e8 : T₁ + N - z + 1 = N + 2 - 1 - (z - T₁) := by omega
  have n1 := hq (N + 2 - 1 - (z + 1)) (by omega)
  have n2 := hq (z - T₁) (by omega)
  have E1 := qFactorial_mul_qFactorial_sub_of_pow_eq_one (K := K) hv hne
    (show z - T₁ < N + 2 by omega)
  have E2 := qFactorial_mul_qFactorial_sub_of_pow_eq_one (K := K) hv hne
    (show z + 1 < N + 2 by omega)
  obtain ⟨u, rfl⟩ := hN
  have s1 : (-1 : K) ^ (T₁ + (2 * u + 1) - z) * (-1) ^ (z - T₁) = -1 := by
    rw [← pow_add, show T₁ + (2 * u + 1) - z + (z - T₁) = 2 * u + 1 by omega, pow_succ, pow_mul]
    norm_num
  have s2 : (-1 : K) ^ z * (-1) ^ (z + 1) = -1 := by
    rw [← pow_add, show z + (z + 1) = 2 * z + 1 by omega, pow_succ, pow_mul]
    norm_num
  have key : (-1 : K) ^ (T₁ + (2 * u + 1) - z) *
        qFactorial v (2 * u + 1 + 2 - 1 - (z - T₁)) / qFactorial v (2 * u + 1 + 2 - 1 - (z + 1)) =
      (-1) ^ z * qFactorial v (z + 1) / qFactorial v (z - T₁) := by
    rw [div_eq_div_iff n1 n2]
    linear_combination (-1 : K) ^ (T₁ + (2 * u + 1) - z) * E1 - (-1 : K) ^ z * E2 +
      qFactorial v (2 * u + 1 + 2 - 1) * (s1 - s2)
  unfold sixJTerm
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  rw [show qFactorial v (2 * u + 1 + 2 - 1 - (z + 1)) * qFactorial v (Q₃ - z) *
        qFactorial v (Q₂ - z) * qFactorial v (Q₁ - z) * qFactorial v (z - T₄) *
        qFactorial v (z - T₃) * qFactorial v (z - T₂) =
      qFactorial v (2 * u + 1 + 2 - 1 - (z + 1)) * (qFactorial v (z - T₂) *
        qFactorial v (z - T₃) * qFactorial v (z - T₄) * qFactorial v (Q₁ - z) *
        qFactorial v (Q₂ - z) * qFactorial v (Q₃ - z)) by ring,
    show qFactorial v (z - T₁) * qFactorial v (z - T₂) * qFactorial v (z - T₃) *
        qFactorial v (z - T₄) * qFactorial v (Q₁ - z) * qFactorial v (Q₂ - z) *
        qFactorial v (Q₃ - z) =
      qFactorial v (z - T₁) * (qFactorial v (z - T₂) *
        qFactorial v (z - T₃) * qFactorial v (z - T₄) * qFactorial v (Q₁ - z) *
        qFactorial v (Q₂ - z) * qFactorial v (Q₃ - z)) by ring,
    ← div_div _ (qFactorial v (2 * u + 1 + 2 - 1 - (z + 1))),
    ← div_div _ (qFactorial v (z - T₁)), key]

/-- At a root of unity `v` of odd order `r = N + 2`, two sums of `6j`-symbols whose half sums are
related by `Q_b' + T_(5-b) = T₁ + (r - 2)` and `T_a' + Q_(5-a) = T₁ + (r - 2)` are equal. -/
theorem sum_sixJTerm_reflect {v : Kˣ} {N : ℕ} (hN : Odd N) (hv : v ^ (N + 2) = 1)
    (hne : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (hq : ∀ n, n < N + 2 → qFactorial v n ≠ (0 : K))
    {T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ T₂' T₃' T₄' Q₁' Q₂' Q₃' : ℕ}
    (h1 : Q₁' + T₄ = T₁ + N) (h2 : Q₂' + T₃ = T₁ + N) (h3 : Q₃' + T₂ = T₁ + N)
    (h4 : T₂' + Q₃ = T₁ + N) (h5 : T₃' + Q₂ = T₁ + N) (h6 : T₄' + Q₁ = T₁ + N) :
    ∑ z ∈ Finset.Icc (max (max T₁ T₂') (max T₃' T₄')) (min (min Q₁' Q₂') Q₃'),
        sixJTerm v T₁ T₂' T₃' T₄' Q₁' Q₂' Q₃' z =
      ∑ z ∈ Finset.Icc (max (max T₁ T₂) (max T₃ T₄)) (min (min Q₁ Q₂) Q₃),
        sixJTerm v T₁ T₂ T₃ T₄ Q₁ Q₂ Q₃ z := by
  have h0 : qInt v ((N + 2 : ℕ) : ℤ) = (0 : K) := qInt_natCast_eq_zero_of_pow_eq_one hv hne
  symm
  refine Finset.sum_bij_ne_zero (fun z _ _ => T₁ + N - z) ?_ ?_ ?_ ?_
  · intro z hz hz'
    have hb := lt_of_sixJTerm_ne_zero h0 hz'
    simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hz ⊢
    omega
  · intro z₁ hz₁ hz₁' z₂ hz₂ hz₂' h
    have hb₁ := lt_of_sixJTerm_ne_zero h0 hz₁'
    have hb₂ := lt_of_sixJTerm_ne_zero h0 hz₂'
    have h' : T₁ + N - z₁ = T₁ + N - z₂ := h
    omega
  · intro z' hz' hne'
    have hb := lt_of_sixJTerm_ne_zero h0 hne'
    simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hz'
    have hmem : T₁ + N - z' ∈ Finset.Icc (max (max T₁ T₂) (max T₃ T₄)) (min (min Q₁ Q₂) Q₃) := by
      simp only [Finset.mem_Icc, max_le_iff, le_min_iff]
      omega
    have hterm := sixJTerm_reflect hN hv hne hq h1 h2 h3 h4 h5 h6
      (show T₁ ≤ T₁ + N - z' by omega) (show T₁ + N - z' ≤ N by omega)
    rw [show T₁ + N - (T₁ + N - z') = z' by omega] at hterm
    exact ⟨T₁ + N - z', hmem, by rw [← hterm]; exact hne',
      show T₁ + N - (T₁ + N - z') = z' by omega⟩
  · intro z hz hz'
    have hb := lt_of_sixJTerm_ne_zero h0 hz'
    simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at hz
    exact (sixJTerm_reflect hN hv hne hq h1 h2 h3 h4 h5 h6 (by omega) hb).symm

/-- The relations between the half sums of a 6-tuple `(i, j, k, l, m, n)` and those of the 6-tuple
`(i, j, k, N - l, N - m, N - n)`, for colours `l, m, n ≤ N` and four faces of even sum. -/
theorem half_sums_sub_sub_sub {N i j k l m n : ℕ} (hl : l ≤ N) (hm : m ≤ N) (hn : n ≤ N)
    (e1 : Even (i + j + k)) (e2 : Even (i + m + n)) (e3 : Even (j + l + n))
    (e4 : Even (k + l + m)) :
    ((i + j + (N - l) + (N - m)) / 2 + (k + l + m) / 2 = (i + j + k) / 2 + N ∧
      (i + k + (N - l) + (N - n)) / 2 + (j + l + n) / 2 = (i + j + k) / 2 + N ∧
      (j + k + (N - m) + (N - n)) / 2 + (i + m + n) / 2 = (i + j + k) / 2 + N) ∧
    (i + (N - m) + (N - n)) / 2 + (j + k + m + n) / 2 = (i + j + k) / 2 + N ∧
      (j + (N - l) + (N - n)) / 2 + (i + k + l + n) / 2 = (i + j + k) / 2 + N ∧
      (k + (N - l) + (N - m)) / 2 + (i + j + l + m) / 2 = (i + j + k) / 2 + N := by
  obtain ⟨a, ha⟩ := e1
  obtain ⟨b, hb⟩ := e2
  obtain ⟨c, hc⟩ := e3
  obtain ⟨d, hd⟩ := e4
  obtain ⟨l', rfl⟩ : ∃ l', N = l + l' := ⟨N - l, by omega⟩
  obtain ⟨m', hm'⟩ : ∃ m', l + l' = m + m' := ⟨l + l' - m, by omega⟩
  obtain ⟨n', hn'⟩ : ∃ n', l + l' = n + n' := ⟨l + l' - n, by omega⟩
  rw [show l + l' - l = l' by omega, show l + l' - m = m' by omega,
    show l + l' - n = n' by omega]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> omega

/-- At a primitive `2r`-th root of unity `A`, `r` odd, the `6j`-symbol of an admissible 6-tuple
does not change when the three colours `l, m, n` that meet at a vertex are replaced by their
complements `r - 2 - l`, `r - 2 - m`, `r - 2 - n`. -/
theorem sixJ_sub_sub_sub {A : Kˣ} {r : ℕ} (hr : Odd r) (hA : IsPrimitiveRoot A (2 * r))
    {i j k l m n : ℕ} (h1 : Admissible r i j k) (h2 : Admissible r i m n)
    (h3 : Admissible r j l n) (h4 : Admissible r k l m) :
    sixJ A i j k (r - 2 - l) (r - 2 - m) (r - 2 - n) = sixJ A i j k l m n := by
  have hq := qIntNeZero_of_isPrimitiveRoot_two_mul hr hA
  obtain ⟨N, rfl⟩ : ∃ N, r = N + 2 := ⟨r - 2, by have := h1.1; omega⟩
  have hN : Odd N := by
    obtain ⟨t, ht⟩ := hr
    exact ⟨t - 1, by omega⟩
  have hv : (A ^ 2) ^ (N + 2) = 1 := by rw [← pow_mul, hA.pow_eq_one]
  have hne := val_sq_sub_val_inv_sq_ne_zero_of_isPrimitiveRoot (K := K)
    (show 3 ≤ N + 2 by obtain ⟨t, ht⟩ := hN; omega) hA
  obtain ⟨⟨r1, r2, r3⟩, r4, r5, r6⟩ := half_sums_sub_sub_sub (N := N) (i := i) (j := j)
    (k := k) (l := l) (m := m) (n := n) (by have := h3.2.1; omega) (by have := h2.2.1; omega)
    (by have := h2.2.2.1; omega) h1.2.2.2.2.2.2.1 h2.2.2.2.2.2.2.1 h3.2.2.2.2.2.2.1
    h4.2.2.2.2.2.2.1
  rw [Nat.add_sub_cancel]
  exact sum_sixJTerm_reflect hN hv hne (fun n hn => hq.qFactorial_ne_zero hn) r1 r2 r3 r4 r5 r6

end TuraevViro

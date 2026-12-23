/-
Lusztig's braid element of quantum `sl₂` is invertible on modules with finitely many weights.
-/
import Canon.QuantumGroup.WeightBraiding
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.QuantumGroup.DividedPower
import Mathlib.Algebra.Module.BigOperators

/-!
# The inverse of Lusztig's braid element

Let `V` be a vector space over a field `k` with operators `E`, `F`, `K`, `K'` satisfying the
relations of quantum `sl₂` at a parameter `v` which is not a root of unity,

* `K * K' = 1 = K' * K`, `K * E = v ^ 2 • (E * K)`, `K * F = v ^ (-2) • (F * K)`,
* `E * F - F * E = (v - v⁻¹)⁻¹ • (K - K')`,

and with weight projections `P n`, `n : ℤ`: orthogonal idempotents, finitely many of them
non-zero, with sum `1` and `K * P n = v ^ n • P n`.  Lusztig's braid element
`T = braidElt v E^(•) F^(•) P` is then invertible, and its inverse is given by the same formula
for the exchanged data, `braidElt v⁻¹ F^(•) E^(•) (P ∘ neg)`.

The proof computes both elements on the strings `F^(j) η` of primitive weight vectors `η`
(`K η = v ^ N η`, `E η = 0`), where they act by explicit monomials, and shows that the strings
span `V`.

## Main results

* `QuantumGroup.sum_qBinomial_mul_qBinomial`: the `q`-Vandermonde identity
  `∑_{c ≤ j} (-1)^c v^(c (M + 1 - B)) [M + c choose c] [B choose j - c] =
  (-1)^j v^((M + 1) j) [M + j - B choose j]` for `B ≤ M + j`.
* `QuantumGroup.sum_braidElt_coeff`: the scalar by which the braid element acts on the `j`-th
  vector of a string of highest weight `N` is `(-1)^(N + j) v^(N - 2 j + j (N - j + 1))`.
* `QuantumGroup.dividedPower_apply_dividedPower_apply`: the commutation formula for
  `E^(r) F^(s)` on a weight vector.
* `QuantumGroup.mem_of_apply_mem_of_weight_neg`: a vector `z` of negative weight lies in every
  submodule stable under `E` and `F` that contains `E z`; in particular non-zero primitive
  vectors have weight `≥ 0` (`QuantumGroup.weight_nonneg_of_primitive`).
* `QuantumGroup.span_dividedPower_apply_primitive_eq_top`: the strings span `V`.
* `QuantumGroup.braidElt_apply_dividedPower_apply_primitive`:
  `T (F^(j) η) = (-1)^(N + j) v^(N - 2 j + j (N - j + 1)) F^(N-j) η` for `j ≤ N`.
* `QuantumGroup.braidElt_mul_braidElt_inv`, `QuantumGroup.braidElt_inv_mul_braidElt`: the two
  braid elements are mutually inverse.
-/

namespace QuantumGroup

section QIdentity

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- Pascal recurrence for the alternating sums
`W(B, j) = ∑_{c ≤ j} (-1)^c v^(c (M + 1 - B)) [M + c choose c] [B choose j - c]`:
`W(B + 1, j + 1) = v^(-(j + 1)) W(B, j + 1) + v^(B - j) W(B, j)`. -/
theorem sum_qBinomial_mul_qBinomial_succ (M B j : ℕ) :
    ∑ c ∈ Finset.range (j + 1 + 1), (-1 : R) ^ c *
        ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - (B + 1 : ℕ))) : Rˣ) : R) *
          qBinomial v (M + c) c * qBinomial v (B + 1) (j + 1 - c) =
      ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) * ∑ c ∈ Finset.range (j + 1 + 1), (-1 : R) ^ c *
          ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - B)) : Rˣ) : R) *
            qBinomial v (M + c) c * qBinomial v B (j + 1 - c) +
        ((v ^ ((B : ℤ) - j) : Rˣ) : R) * ∑ c ∈ Finset.range (j + 1), (-1 : R) ^ c *
          ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - B)) : Rˣ) : R) *
            qBinomial v (M + c) c * qBinomial v B (j - c) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ _ (j + 1), mul_add, Finset.mul_sum,
    Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hcj : c ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    have e : j + 1 - c = (j - c) + 1 := by omega
    have h1 : ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - (B + 1 : ℕ))) : Rˣ) : R) *
        ((v ^ (-(((j - c : ℕ) : ℤ) + 1)) : Rˣ) : R) =
        ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) * ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - B)) : Rˣ) : R) := by
      rw [val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl]
      refine val_zpow_congr v ?_
      rw [Nat.cast_sub hcj]
      push_cast
      ring
    have h2 : ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - (B + 1 : ℕ))) : Rˣ) : R) *
        ((v ^ ((B : ℤ) - ((j - c : ℕ) : ℤ)) : Rˣ) : R) =
        ((v ^ ((B : ℤ) - j) : Rˣ) : R) * ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - B)) : Rˣ) : R) := by
      rw [val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl]
      refine val_zpow_congr v ?_
      rw [Nat.cast_sub hcj]
      push_cast
      ring
    rw [e, qBinomial_succ_succ]
    linear_combination ((-1 : R) ^ c * qBinomial v (M + c) c * qBinomial v B (j - c + 1)) * h1 +
      ((-1 : R) ^ c * qBinomial v (M + c) c * qBinomial v B (j - c)) * h2
  · have h1 : ((v ^ (((j + 1 : ℕ) : ℤ) * ((M : ℤ) + 1 - (B + 1 : ℕ))) : Rˣ) : R) =
        ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) *
          ((v ^ (((j + 1 : ℕ) : ℤ) * ((M : ℤ) + 1 - B)) : Rˣ) : R) := by
      rw [val_zpow_mul_val_zpow v rfl]
      refine val_zpow_congr v ?_
      push_cast
      ring
    rw [Nat.sub_self, qBinomial_zero_right, qBinomial_zero_right, h1]
    ring

/-- A `q`-Vandermonde identity: for `B ≤ M + j`,
`∑_{c ≤ j} (-1)^c v^(c (M + 1 - B)) [M + c choose c] [B choose j - c] =
(-1)^j v^((M + 1) j) [M + j - B choose j]`. -/
theorem sum_qBinomial_mul_qBinomial (M : ℕ) : ∀ B j : ℕ, B ≤ M + j →
    ∑ c ∈ Finset.range (j + 1), (-1 : R) ^ c *
        ((v ^ ((c : ℤ) * ((M : ℤ) + 1 - B)) : Rˣ) : R) *
          qBinomial v (M + c) c * qBinomial v B (j - c) =
      (-1 : R) ^ j * ((v ^ (((M : ℤ) + 1) * j) : Rˣ) : R) * qBinomial v (M + j - B) j := by
  intro B
  induction B with
  | zero =>
    intro j _
    rw [Finset.sum_eq_single j]
    · rw [Nat.sub_self, qBinomial_zero_right, Nat.sub_zero, mul_one]
      congr 2
      refine val_zpow_congr v ?_
      push_cast
      ring
    · intro c hc hcj
      have hlt : c < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)) hcj
      obtain ⟨d, hd⟩ : ∃ d, j - c = d + 1 := ⟨j - c - 1, by omega⟩
      rw [hd, qBinomial_zero_succ, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) h
  | succ B ih =>
    intro j hB
    rcases j with _ | j
    · simp
    · obtain ⟨n, hn⟩ : ∃ n, M + j = B + n := ⟨M + j - B, by omega⟩
      have e1 : M + (j + 1) - B = n + 1 := by omega
      have e2 : M + (j + 1) - (B + 1) = n := by omega
      have e3 : M + j - B = n := by omega
      rw [sum_qBinomial_mul_qBinomial_succ, ih (j + 1) (by omega), ih j (by omega), e1, e2, e3,
        qBinomial_succ_succ']
      have hn' : (n : ℤ) = (M : ℤ) + j - B := by omega
      have h1 : ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) *
          ((v ^ ((j : ℤ) + 1) : Rˣ) : R) = 1 := by
        rw [mul_comm]
        exact val_zpow_mul_neg v _
      have h2 : ((v ^ (-((j : ℤ) + 1)) : Rˣ) : R) *
          ((v ^ (((M : ℤ) + 1) * ((j + 1 : ℕ) : ℤ)) : Rˣ) : R) *
            ((v ^ (-((n : ℤ) - (j : ℤ))) : Rˣ) : R) =
          ((v ^ ((B : ℤ) - j) : Rˣ) : R) * ((v ^ (((M : ℤ) + 1) * (j : ℤ)) : Rˣ) : R) := by
        rw [val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl, val_zpow_mul_val_zpow v rfl]
        refine val_zpow_congr v ?_
        rw [hn']
        push_cast
        ring
      rw [pow_succ]
      linear_combination ((-1 : R) ^ j * (-1) *
          ((v ^ (((M : ℤ) + 1) * ((j + 1 : ℕ) : ℤ)) : Rˣ) : R) * qBinomial v n (j + 1)) * h1 +
        ((-1 : R) ^ j * (-1) * qBinomial v n j) * h2

/-- The scalar by which Lusztig's braid element acts on the `j`-th vector of a string of highest
weight `N`: the double sum over `a`, `c ≤ j` of
`(-1)^b u^(b - a c) [N - j + c choose c] [b + j - c choose b] [j choose a]`, where
`b = N - 2 j + a + c` (terms with negative `b` are absent), equals
`(-1)^(N + j) u^(N - 2 j + j (N - j + 1))`. -/
theorem sum_braidElt_coeff (u : Rˣ) {N j : ℕ} (hj : j ≤ N) :
    ∑ a ∈ Finset.range (j + 1), ∑ c ∈ Finset.range (j + 1),
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : R) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : Rˣ) : R)) *
          (qBinomial u (N - j + c) c *
            qBinomial u (((N : ℤ) - 2 * j + a + c).toNat + (j - c))
              ((N : ℤ) - 2 * j + a + c).toNat *
            qBinomial u j a)
       else 0) =
      (-1 : R) ^ (N + j) * ((u ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : Rˣ) : R) := by
  have key : ∀ a ∈ Finset.range (j + 1), ∀ c ∈ Finset.range (j + 1),
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : R) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : Rˣ) : R)) *
          (qBinomial u (N - j + c) c *
            qBinomial u (((N : ℤ) - 2 * j + a + c).toNat + (j - c))
              ((N : ℤ) - 2 * j + a + c).toNat *
            qBinomial u j a)
       else 0) =
      ((-1 : R) ^ N * ((u ^ ((N : ℤ) - 2 * j) : Rˣ) : R) *
          ((-1 : R) ^ a * ((u ^ (a : ℤ) : Rˣ) : R) * qBinomial u j a)) *
        ((-1 : R) ^ c * ((u ^ ((c : ℤ) * (((N - j : ℕ) : ℤ) + 1 - (N - j + a : ℕ))) : Rˣ) : R) *
          qBinomial u (N - j + c) c * qBinomial u (N - j + a) (j - c)) := by
    intro a _ c hc
    have hcj : c ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, (N : ℤ) - 2 * j + a + c = b := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      rw [hb, Int.toNat_natCast]
      have hb1 : b + (j - c) = N - j + a := by omega
      have hb2 : b = N - j + a - (j - c) := by omega
      have hb3 : j - c ≤ N - j + a := by omega
      have hb4 : b + 2 * j = N + a + c := by omega
      have hs : (-1 : R) ^ b = (-1) ^ N * (-1) ^ a * (-1) ^ c := by
        rw [← pow_add, ← pow_add, ← hb4, pow_add, pow_mul]
        simp
      have hp : ((u ^ ((b : ℤ) - a * c) : Rˣ) : R) = ((u ^ ((N : ℤ) - 2 * j) : Rˣ) : R) *
          ((u ^ (a : ℤ) : Rˣ) : R) *
            ((u ^ ((c : ℤ) * (((N - j : ℕ) : ℤ) + 1 - (N - j + a : ℕ))) : Rˣ) : R) := by
        rw [val_zpow_mul_val_zpow u rfl, val_zpow_mul_val_zpow u rfl]
        refine val_zpow_congr u ?_
        rw [← hb]
        push_cast
        ring
      have hq : qBinomial u (N - j + a) b = qBinomial u (N - j + a) (j - c) := by
        rw [hb2]
        exact qBinomial_symm u hb3
      rw [hb1, hq, hs, hp]
      ring
    · have hlt : N - j + a < j - c := by omega
      rw [qBinomial_eq_zero_of_lt u hlt, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl (key a ha)]
  have inner : ∀ a ∈ Finset.range (j + 1),
      ∑ c ∈ Finset.range (j + 1), ((-1 : R) ^ N * ((u ^ ((N : ℤ) - 2 * j) : Rˣ) : R) *
          ((-1 : R) ^ a * ((u ^ (a : ℤ) : Rˣ) : R) * qBinomial u j a)) *
        ((-1 : R) ^ c * ((u ^ ((c : ℤ) * (((N - j : ℕ) : ℤ) + 1 - (N - j + a : ℕ))) : Rˣ) : R) *
          qBinomial u (N - j + c) c * qBinomial u (N - j + a) (j - c)) =
      ((-1 : R) ^ N * ((u ^ ((N : ℤ) - 2 * j) : Rˣ) : R) *
          ((-1 : R) ^ a * ((u ^ (a : ℤ) : Rˣ) : R) * qBinomial u j a)) *
        ((-1 : R) ^ j * ((u ^ ((((N - j : ℕ) : ℤ) + 1) * j) : Rˣ) : R) *
          qBinomial u (j - a) j) := by
    intro a ha
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [← Finset.mul_sum, sum_qBinomial_mul_qBinomial u (N - j) (N - j + a) j (by omega)]
    have e : N - j + j - (N - j + a) = j - a := by omega
    rw [e]
  rw [Finset.sum_congr rfl inner, Finset.sum_eq_single 0]
  · have hp : ((u ^ ((N : ℤ) - 2 * j) : Rˣ) : R) * ((u ^ ((((N - j : ℕ) : ℤ) + 1) * j) : Rˣ) : R) =
        ((u ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : Rˣ) : R) := by
      rw [val_zpow_mul_val_zpow u rfl]
      refine val_zpow_congr u ?_
      rw [Nat.cast_sub hj]
      ring
    rw [← hp, pow_add]
    simp
    ring
  · intro a ha ha0
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hlt : j - a < j := by omega
    rw [qBinomial_eq_zero_of_lt u hlt]
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h

end QIdentity

section Weight

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V}

/-- If `v` is not a root of unity then its integer powers are pairwise distinct. -/
theorem zpow_injective_of_not_isRoot (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1) {m n : ℤ}
    (h : (v : k) ^ m = (v : k) ^ n) : m = n := by
  by_contra hne
  have h1 : v ^ (m - n) = 1 := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val, Units.val_one, zpow_sub₀ v.ne_zero, h,
      div_self (zpow_ne_zero _ v.ne_zero)]
  have h2 : v ^ (m - n).natAbs = 1 := by
    rcases Int.natAbs_eq (m - n) with h3 | h3
    · rw [← zpow_natCast, ← h3, h1]
    · rw [← zpow_natCast]
      have : ((m - n).natAbs : ℤ) = -(m - n) := by omega
      rw [this, zpow_neg, h1, inv_one]
  exact hv _ (by omega) h2

/-- If `K X = c X K` then `X` sends an eigenvector of `K` of eigenvalue `a` to an eigenvector of
eigenvalue `c a`. -/
theorem apply_apply_of_mul_eq_smul_mul {X : Module.End k V} {c a : k} (hX : K * X = c • (X * K))
    {z : V} (hz : K z = a • z) : K (X z) = (c * a) • X z := by
  have h := congrArg (fun T : Module.End k V => T z) hX
  simp only [Module.End.mul_apply, LinearMap.smul_apply, hz, map_smul] at h
  rw [h, smul_smul]

/-- If `K X = v ^ d X K` then `X ^ s` sends a vector of weight `n` (an eigenvector of `K` of
eigenvalue `v ^ n`) to a vector of weight `n + s d`. -/
theorem apply_pow_apply_of_mul_eq_smul_mul {X : Module.End k V} {d : ℤ}
    (hX : K * X = (v : k) ^ d • (X * K)) {z : V} {n : ℤ} (hz : K z = (v : k) ^ n • z) (s : ℕ) :
    K ((X ^ s) z) = (v : k) ^ (n + s * d) • (X ^ s) z := by
  induction s with
  | zero => simpa using hz
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, apply_apply_of_mul_eq_smul_mul hX ih,
      ← zpow_add₀ v.ne_zero]
    congr 2
    push_cast
    ring

/-- If `K X = v ^ d X K` then the divided power `X^(s)` sends a vector of weight `n` to a vector
of weight `n + s d`. -/
theorem apply_dividedPower_apply_of_mul_eq_smul_mul {X : Module.End k V} {d : ℤ}
    (hX : K * X = (v : k) ^ d • (X * K)) {z : V} {n : ℤ} (hz : K z = (v : k) ^ n • z) (s : ℕ) :
    K (dividedPowerB v X s z) = (v : k) ^ (n + s * d) • dividedPowerB v X s z := by
  rw [dividedPowerB, LinearMap.smul_apply, map_smul, apply_pow_apply_of_mul_eq_smul_mul hX hz,
    smul_comm]

/-- On a vector of weight `n` the inverse `K'` of `K` acts by `v ^ (-n)`. -/
theorem inv_apply_of_apply_eq_zpow_smul (hK'K : K' * K = 1) {z : V} {n : ℤ}
    (hz : K z = (v : k) ^ n • z) : K' z = (v : k) ^ (-n) • z := by
  have h := congrArg (fun T : Module.End k V => T z) hK'K
  simp only [Module.End.mul_apply, hz, map_smul, Module.End.one_apply] at h
  have h2 : (v : k) ^ (-n) • ((v : k) ^ n • K' z) = (v : k) ^ (-n) • z := by rw [h]
  rwa [smul_smul, ← zpow_add₀ v.ne_zero, neg_add_cancel, zpow_zero, one_smul] at h2

/-- A vector killed by `X` is killed by every positive divided power of `X`. -/
theorem dividedPower_succ_apply_eq_zero {X : Module.End k V} {η : V} (h : X η = 0) (s : ℕ) :
    dividedPowerB v X (s + 1) η = 0 := by
  rw [dividedPowerB, LinearMap.smul_apply, pow_succ, Module.End.mul_apply, h, map_zero, smul_zero]

/-- The commutation formula for divided powers on a vector `z` of weight `n`:
`E^(r) F^(s) z = ∑_t (∏_{i < t} [n + r - s - i] / [i + 1]) F^(s-t) E^(r-t) z`. -/
theorem dividedPower_apply_dividedPower_apply (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {z : V} {n : ℤ}
    (hz : K z = (v : k) ^ n • z) (r s : ℕ) :
    dividedPowerB v E r (dividedPowerB v F s z) =
      ∑ t ∈ Finset.range (min r s + 1),
        (∏ i ∈ Finset.range t, (qInt v ((i : ℤ) + 1))⁻¹ * qInt v (n + r - s - i)) •
          dividedPowerB v F (s - t) (dividedPowerB v E (r - t) z) := by
  rw [← Module.End.mul_apply, KBinomial.dividedPower_mul_dividedPower hv hKK' hK'K hKE hKF hEF,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htr : t ≤ r := by
    have := Finset.mem_range.mp ht
    omega
  have hw : K (dividedPowerB v E (r - t) z) =
      (v : k) ^ (n + ((r - t : ℕ) : ℤ) * 2) • dividedPowerB v E (r - t) z :=
    apply_dividedPower_apply_of_mul_eq_smul_mul hKE hz _
  have hw' := inv_apply_of_apply_eq_zpow_smul hK'K hw
  have h := KBinomial.kBinom_smul_eq (K := K) (K' := K') hv
    (x := dividedPowerB v E (r - t) z) _ hw hw' (2 * (t : ℤ) - r - s) t
  rw [Module.End.smul_def] at h
  rw [Module.End.mul_apply, Module.End.mul_apply, h, map_smul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 2
  rw [Nat.cast_sub htr]
  ring

/-- On a primitive vector `η` of weight `n` (so `K η = v ^ n η` and `E η = 0`):
`E^(a) F^(i) η = (∏_{t < a} [n + a - i - t] / [t + 1]) F^(i-a) η` for `a ≤ i`, and `0` for
`a > i`. -/
theorem dividedPower_apply_dividedPower_apply_of_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {η : V} {n : ℤ}
    (hη : K η = (v : k) ^ n • η) (hE : E η = 0) (a i : ℕ) :
    dividedPowerB v E a (dividedPowerB v F i η) =
      if a ≤ i then
        (∏ t ∈ Finset.range a, (qInt v ((t : ℤ) + 1))⁻¹ * qInt v (n + a - i - t)) •
          dividedPowerB v F (i - a) η
      else 0 := by
  rw [dividedPower_apply_dividedPower_apply hv hKK' hK'K hKE hKF hEF hη]
  split_ifs with h
  · rw [min_eq_left h, Finset.sum_eq_single a]
    · rw [Nat.sub_self, dividedPower_zero, Module.End.one_apply]
    · intro t ht hta
      have hlt : t < a := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) hta
      obtain ⟨d, hd⟩ : ∃ d, a - t = d + 1 := ⟨a - t - 1, by omega⟩
      rw [hd, dividedPower_succ_apply_eq_zero hE, map_zero, smul_zero]
    · intro h'
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) h'
  · refine Finset.sum_eq_zero fun t ht => ?_
    have hlt : t < a := by
      have := Finset.mem_range.mp ht
      omega
    obtain ⟨d, hd⟩ : ∃ d, a - t = d + 1 := ⟨a - t - 1, by omega⟩
    rw [hd, dividedPower_succ_apply_eq_zero hE, map_zero, smul_zero]

/-- On a primitive vector `η` of weight `N ≥ 0`:
`E^(a) F^(i) η = [N + a - i choose a] F^(i-a) η` for `a ≤ i ≤ N + a`. -/
theorem dividedPower_apply_dividedPower_apply_of_primitive_nat
    (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {η : V} {N : ℕ}
    (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {a i : ℕ} (hai : a ≤ i)
    (hi : i ≤ N + a) :
    dividedPowerB v E a (dividedPowerB v F i η) =
      qBinomial v (N + a - i) a • dividedPowerB v F (i - a) η := by
  rw [dividedPower_apply_dividedPower_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE,
    if_pos hai, ← KBinomial.prod_qInt_eq_qBinomial hv]
  congr 1
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 2
  rw [Nat.cast_sub hi]
  push_cast
  ring

/-- Applying `E` to the string of a primitive vector `η` of weight `n`:
`E F^(i+1) η = [n - i] F^(i) η`. -/
theorem apply_dividedPower_succ_apply_of_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {η : V} {n : ℤ}
    (hη : K η = (v : k) ^ n • η) (hE : E η = 0) (i : ℕ) :
    E (dividedPowerB v F (i + 1) η) = qInt v (n - i) • dividedPowerB v F i η := by
  have h := dividedPower_apply_dividedPower_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE
    1 (i + 1)
  rw [dividedPower_one, if_pos (Nat.le_add_left 1 i)] at h
  rw [h]
  simp only [Finset.prod_range_one, Nat.cast_zero, zero_add, qInt_one, inv_one, one_mul,
    Nat.add_sub_cancel, sub_zero]
  congr 2
  push_cast
  ring


/-- A submodule stable under `X` is stable under the powers of `X`. -/
theorem pow_apply_mem {X : Module.End k V} {W : Submodule k V}
    (hX : ∀ w ∈ W, X w ∈ W) (s : ℕ) {w : V} (hw : w ∈ W) : (X ^ s) w ∈ W := by
  induction s with
  | zero => simpa using hw
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hX _ ih

/-- A submodule stable under `X` is stable under the divided powers of `X`. -/
theorem dividedPower_apply_mem {X : Module.End k V} {W : Submodule k V}
    (hX : ∀ w ∈ W, X w ∈ W) (s : ℕ) {w : V} (hw : w ∈ W) : dividedPowerB v X s w ∈ W := by
  rw [dividedPowerB, LinearMap.smul_apply]
  exact W.smul_mem _ (pow_apply_mem hX s hw)

/-- If a submodule is stable under `X` and contains `X z`, then it contains the positive divided
powers of `X` applied to `z`. -/
theorem dividedPower_succ_apply_mem {X : Module.End k V} {W : Submodule k V}
    (hX : ∀ w ∈ W, X w ∈ W) {z : V} (hz : X z ∈ W) (s : ℕ) :
    dividedPowerB v X (s + 1) z ∈ W := by
  rw [dividedPowerB, LinearMap.smul_apply, pow_succ, Module.End.mul_apply]
  exact W.smul_mem _ (pow_apply_mem hX s hz)

/-- If `X ^ M = 0` then the divided powers `X^(a)` vanish for `a ≥ M`. -/
theorem dividedPower_eq_zero_of_pow_eq_zero {X : Module.End k V} {M : ℕ} (h : X ^ M = 0) {a : ℕ}
    (ha : M ≤ a) : dividedPowerB v X a = 0 := by
  rw [dividedPowerB, ← Nat.sub_add_cancel ha, pow_add, h, mul_zero, smul_zero]

/-- Vectors of negative weight.  Let `W` be a submodule stable under `E` and `F` and let `z` be a
vector of weight `n < 0` killed by a divided power of `F`.  If `E z` lies in `W` then so does
`z`. -/
theorem mem_of_apply_mem_of_weight_neg (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {W : Submodule k V}
    (hEW : ∀ w ∈ W, E w ∈ W) (hFW : ∀ w ∈ W, F w ∈ W) {z : V} {n : ℤ} (hn : n < 0)
    (hz : K z = (v : k) ^ n • z) {m : ℕ} (hm : dividedPowerB v F m z = 0) (hEz : E z ∈ W) :
    z ∈ W := by
  have h := dividedPower_apply_dividedPower_apply hv hKK' hK'K hKE hKF hEF hz m m
  rw [hm, map_zero, min_self, Finset.sum_range_succ, Nat.sub_self, dividedPower_zero,
    dividedPower_zero, Module.End.one_apply, Module.End.one_apply] at h
  have hc : (∏ i ∈ Finset.range m, (qInt v ((i : ℤ) + 1))⁻¹ * qInt v (n + m - m - i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (inv_ne_zero (KBinomial.qInt_ne_zero hv (by omega)))
        (KBinomial.qInt_ne_zero hv (by omega))
  have hsum : ∑ t ∈ Finset.range m,
      (∏ i ∈ Finset.range t, (qInt v ((i : ℤ) + 1))⁻¹ * qInt v (n + m - m - i)) •
        dividedPowerB v F (m - t) (dividedPowerB v E (m - t) z) ∈ W := by
    refine W.sum_mem fun t ht => W.smul_mem _ (dividedPower_apply_mem hFW _ ?_)
    obtain ⟨d, hd⟩ : ∃ d, m - t = d + 1 := ⟨m - t - 1, by have := Finset.mem_range.mp ht; omega⟩
    rw [hd]
    exact dividedPower_succ_apply_mem hEW hEz d
  rw [← W.smul_mem_iff hc, eq_neg_of_add_eq_zero_right h.symm]
  exact W.neg_mem hsum

end Weight

section Projections

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- When the weight projections are finitely many and sum to `1`, every vector is the sum of its
weight components. -/
theorem sum_proj_apply (hPfin : {n | P n ≠ 0}.Finite) (hPsum : ∑ᶠ n, P n = 1) (x : V) :
    ∑ l ∈ hPfin.toFinset, P l x = x := by
  have h := congrArg (fun T : Module.End k V => T x) hPsum
  rw [finsum_eq_sum_of_support_subset _ (s := hPfin.toFinset) (by
    intro l hl
    simpa using hl)] at h
  simpa [LinearMap.sum_apply] using h

/-- A vector of weight `n` is fixed by the projection `P n` and killed by the other weight
projections. -/
theorem proj_apply_of_weight (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) {z : V} {n : ℤ}
    (hz : K z = (v : k) ^ n • z) (m : ℤ) : P m z = if m = n then z else 0 := by
  have hne : ∀ m, m ≠ n → P m z = 0 := by
    intro m hmn
    by_cases hm : m ∈ hPfin.toFinset
    · have h1 : P m (K z) = (v : k) ^ m • P m z := by
        conv_lhs => rw [← sum_proj_apply hPfin hPsum z]
        rw [map_sum, map_sum, Finset.sum_eq_single m]
        · have h2 := congrArg (fun T : Module.End k V => T z) (hP3 m)
          have h3 := congrArg (fun T : Module.End k V => T z) (hP1 m m)
          simp only [Module.End.mul_apply, LinearMap.smul_apply, if_true] at h2 h3
          rw [h2, map_smul, h3]
        · intro l _ hlm
          have h2 := congrArg (fun T : Module.End k V => T z) (hP3 l)
          have h3 := congrArg (fun T : Module.End k V => T z) (hP1 m l)
          simp only [Module.End.mul_apply, LinearMap.smul_apply, if_neg (Ne.symm hlm),
            LinearMap.zero_apply] at h2 h3
          rw [h2, map_smul, h3, smul_zero]
        · intro h
          exact absurd hm h
      rw [hz, map_smul] at h1
      have h4 : ((v : k) ^ n - (v : k) ^ m) • P m z = 0 := by rw [sub_smul, h1, sub_self]
      rcases smul_eq_zero.mp h4 with h5 | h5
      · exact absurd (zpow_injective_of_not_isRoot hv (sub_eq_zero.mp h5)).symm hmn
      · exact h5
    · have h0 : P m = 0 := by
        by_contra h
        exact hm (hPfin.mem_toFinset.mpr h)
      rw [h0, LinearMap.zero_apply]
  split_ifs with h
  · subst h
    have h1 := sum_proj_apply hPfin hPsum z
    rw [Finset.sum_eq_single m (fun l _ hl => hne l hl)] at h1
    · exact h1
    · intro hm
      have h0 : P m = 0 := by
        by_contra h
        exact hm (hPfin.mem_toFinset.mpr h)
      rw [h0, LinearMap.zero_apply]
  · exact hne m h

/-- With finitely many weights, a vector whose weight is large in absolute value vanishes. -/
theorem eq_zero_of_weight_natAbs_gt (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) {z : V} {n : ℤ}
    (hz : K z = (v : k) ^ n • z) (hn : hPfin.toFinset.sup Int.natAbs < n.natAbs) : z = 0 := by
  have h := proj_apply_of_weight hv hP1 hPfin hPsum hP3 hz n
  rw [if_pos rfl] at h
  have h0 : P n = 0 := by
    by_contra hne
    have hmem : n ∈ hPfin.toFinset := hPfin.mem_toFinset.mpr hne
    exact absurd (Finset.le_sup (f := Int.natAbs) hmem) (not_le.mpr hn)
  rw [← h, h0, LinearMap.zero_apply]

/-- With finitely many weights, an operator `X` with `K X = v ^ d X K`, `d ≠ 0`, is nilpotent. -/
theorem exists_pow_eq_zero_of_mul_eq_smul_mul (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) {X : Module.End k V}
    {d : ℤ} (hd : d ≠ 0) (hX : K * X = (v : k) ^ d • (X * K)) : ∃ M : ℕ, X ^ M = 0 := by
  refine ⟨2 * hPfin.toFinset.sup Int.natAbs + 1, LinearMap.ext fun x => ?_⟩
  rw [LinearMap.zero_apply, ← sum_proj_apply hPfin hPsum x, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  have hw : K (P l x) = (v : k) ^ l • P l x := by
    have h2 := congrArg (fun T : Module.End k V => T x) (hP3 l)
    simpa only [Module.End.mul_apply, LinearMap.smul_apply] using h2
  have hl' : l.natAbs ≤ hPfin.toFinset.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hl
  refine eq_zero_of_weight_natAbs_gt hv hP1 hPfin hPsum hP3
    (apply_pow_apply_of_mul_eq_smul_mul hX hw _) ?_
  generalize hPfin.toFinset.sup Int.natAbs = B at hl' ⊢
  rcases lt_or_gt_of_ne hd with h | h
  · have h1 : ((2 * B + 1 : ℕ) : ℤ) * d ≤ ((2 * B + 1 : ℕ) : ℤ) * (-1) :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · have h1 : ((2 * B + 1 : ℕ) : ℤ) * 1 ≤ ((2 * B + 1 : ℕ) : ℤ) * d :=
      mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

end Projections

section Strings

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V} {P : ℤ → Module.End k V}

/-- **Strings span.**  A module over quantum `sl₂` with finitely many weights is spanned by the
vectors `F^(j) η`, where `η` runs over the primitive weight vectors (`K η = v ^ n η`,
`E η = 0`). -/
theorem span_dividedPower_apply_primitive_eq_top (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K'))
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) :
    Submodule.span k {x : V | ∃ (n : ℤ) (η : V) (j : ℕ),
      K η = (v : k) ^ n • η ∧ E η = 0 ∧ x = dividedPowerB v F j η} = ⊤ := by
  set W := Submodule.span k {x : V | ∃ (n : ℤ) (η : V) (j : ℕ),
      K η = (v : k) ^ n • η ∧ E η = 0 ∧ x = dividedPowerB v F j η} with hW
  have hFW : ∀ w ∈ W, F w ∈ W := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => F w ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro x ⟨n, η, j, hη, hE, rfl⟩
      rw [← Module.End.mul_apply, KBinomial.mul_dividedPower hv, LinearMap.smul_apply]
      exact W.smul_mem _ (Submodule.subset_span ⟨n, η, j + 1, hη, hE, rfl⟩)
    · rw [map_zero]
      exact W.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact W.smul_mem _ hx
  have hEW : ∀ w ∈ W, E w ∈ W := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ => E w ∈ W) ?_ ?_ ?_ ?_ hw
    · rintro x ⟨n, η, j, hη, hE, rfl⟩
      rcases j with _ | i
      · rw [dividedPower_zero, Module.End.one_apply, hE]
        exact W.zero_mem
      · rw [apply_dividedPower_succ_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE]
        exact W.smul_mem _ (Submodule.subset_span ⟨n, η, i, hη, hE, rfl⟩)
    · rw [map_zero]
      exact W.zero_mem
    · intro x y _ _ hx hy
      rw [map_add]
      exact W.add_mem hx hy
    · intro c x _ hx
      rw [map_smul]
      exact W.smul_mem _ hx
  obtain ⟨M, hM⟩ := exists_pow_eq_zero_of_mul_eq_smul_mul hv hP1 hPfin hPsum hP3 (d := -2)
    (by norm_num) hKF
  -- on `W`, the operator `E` is onto the part of weight `m ≥ 1`
  have hsurj : ∀ m : ℤ, 1 ≤ m → ∀ w ∈ W,
      ∃ y ∈ W, K y = (v : k) ^ (m - 2) • y ∧ E y = P m w := by
    intro m hm w hw
    refine Submodule.span_induction
      (p := fun w _ => ∃ y ∈ W, K y = (v : k) ^ (m - 2) • y ∧ E y = P m w) ?_ ?_ ?_ ?_ hw
    · rintro x ⟨n, η, j, hη, hE, rfl⟩
      have hx : K (dividedPowerB v F j η) = (v : k) ^ (n + j * (-2)) • dividedPowerB v F j η :=
        apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη j
      rw [proj_apply_of_weight hv hP1 hPfin hPsum hP3 hx m]
      split_ifs with h
      · refine ⟨(qInt v (n - j))⁻¹ • dividedPowerB v F (j + 1) η,
          W.smul_mem _ (Submodule.subset_span ⟨n, η, j + 1, hη, hE, rfl⟩), ?_, ?_⟩
        · rw [map_smul, apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη (j + 1), smul_comm]
          congr 2
          push_cast
          omega
        · rw [map_smul, apply_dividedPower_succ_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE,
            smul_smul, inv_mul_cancel₀ (KBinomial.qInt_ne_zero hv (by omega)), one_smul]
      · exact ⟨0, W.zero_mem, by rw [map_zero, smul_zero], by rw [map_zero]⟩
    · exact ⟨0, W.zero_mem, by rw [map_zero, smul_zero], by rw [map_zero, map_zero]⟩
    · rintro x y _ _ ⟨y1, h1, h1', h1''⟩ ⟨y2, h2, h2', h2''⟩
      exact ⟨y1 + y2, W.add_mem h1 h2, by rw [map_add, h1', h2', smul_add],
        by rw [map_add, map_add, h1'', h2'']⟩
    · rintro c x _ ⟨y, h1, h1', h1''⟩
      exact ⟨c • y, W.smul_mem _ h1, by rw [map_smul, h1', smul_comm],
        by rw [map_smul, map_smul, h1'']⟩
  -- every weight vector lies in `W`, by downward induction on the weight
  have hwt : ∀ d : ℕ, ∀ n : ℤ, ((hPfin.toFinset.sup Int.natAbs : ℕ) : ℤ) < n + d →
      ∀ z, K z = (v : k) ^ n • z → z ∈ W := by
    intro d
    induction d with
    | zero =>
      intro n hn z hz
      rw [eq_zero_of_weight_natAbs_gt hv hP1 hPfin hPsum hP3 hz (by omega)]
      exact W.zero_mem
    | succ d ih =>
      intro n hn z hz
      have hEzw : K (E z) = (v : k) ^ (n + 2) • E z := by
        rw [apply_apply_of_mul_eq_smul_mul hKE hz, ← zpow_add₀ v.ne_zero, add_comm]
      have hEz : E z ∈ W := ih (n + 2) (by push_cast at hn ⊢; omega) (E z) hEzw
      rcases lt_or_ge n 0 with hneg | hnn
      · exact mem_of_apply_mem_of_weight_neg hv hKK' hK'K hKE hKF hEF hEW hFW hneg hz (m := M)
          (by rw [dividedPower_eq_zero_of_pow_eq_zero hM le_rfl, LinearMap.zero_apply]) hEz
      · obtain ⟨y, hyW, hy, hEy⟩ := hsurj (n + 2) (by omega) (E z) hEz
        rw [proj_apply_of_weight hv hP1 hPfin hPsum hP3 hEzw (n + 2), if_pos rfl] at hEy
        rw [add_sub_cancel_right] at hy
        have hprim : z - y ∈ W := Submodule.subset_span ⟨n, z - y, 0,
          by rw [map_sub, hz, hy, smul_sub], by rw [map_sub, hEy, sub_self],
          by rw [dividedPower_zero, Module.End.one_apply]⟩
        have h := W.add_mem hprim hyW
        rwa [sub_add_cancel] at h
  rw [eq_top_iff]
  intro x _
  rw [← sum_proj_apply hPfin hPsum x]
  refine W.sum_mem fun l _ => hwt (hPfin.toFinset.sup Int.natAbs + l.natAbs + 1) l
    (by omega) _ ?_
  have h2 := congrArg (fun T : Module.End k V => T x) (hP3 l)
  simpa only [Module.End.mul_apply, LinearMap.smul_apply] using h2

end Strings

section BraidElt

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The value of Lusztig's braid element on a vector `z` of weight `n`, as a finite double sum:
when the operators `e a` and `f a` vanish for `a ≥ M`, it is the sum over `a`, `c < M` of
`(-1)^b u^(b - a c) e a (f b (e c z))` with `b = n + a + c` (terms with negative `b` are
absent). -/
theorem braidElt_apply_of_weight (u : kˣ) (e f : ℕ → Module.End k V) (P : ℤ → Module.End k V)
    {M : ℕ} (he : ∀ a, M ≤ a → e a = 0) (hf : ∀ a, M ≤ a → f a = 0) {z : V} {n : ℤ}
    (hz : ∀ m, P m z = if m = n then z else 0) :
    braidElt u e f P z = ∑ a ∈ Finset.range M, ∑ c ∈ Finset.range M,
      if 0 ≤ n + a + c then
        ((-1 : k) ^ (n + a + c).toNat * ((u ^ (((n + a + c).toNat : ℤ) - a * c) : kˣ) : k)) •
          e a (f (n + a + c).toNat (e c z))
      else 0 := by
  have hsupp : Function.support (fun x : ℕ × ℕ × ℕ => braidTerm u e f P x.1 x.2.1 x.2.2) ⊆
      ↑(Finset.range M ×ˢ Finset.range M ×ˢ Finset.range M) := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hmem
    apply hx
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hmem
    unfold braidTerm
    rcases hmem with h | h | h
    · rw [he _ h, zero_mul, zero_mul, zero_mul, smul_zero]
    · rw [hf _ h, mul_zero, zero_mul, zero_mul, smul_zero]
    · rw [he _ h, mul_zero, zero_mul, smul_zero]
  have hterm : ∀ a b c : ℕ, braidTerm u e f P a b c z =
      if (b : ℤ) = n + a + c then
        ((-1 : k) ^ b * ((u ^ ((b : ℤ) - a * c) : kˣ) : k)) • e a (f b (e c z))
      else 0 := by
    intro a b c
    rw [braidTerm, LinearMap.smul_apply, Module.End.mul_apply, Module.End.mul_apply,
      Module.End.mul_apply, hz]
    by_cases h : (b : ℤ) = n + a + c
    · rw [if_pos (by omega), if_pos h]
    · rw [if_neg (by omega), if_neg h, map_zero, map_zero, map_zero, smul_zero]
  rw [braidElt, finsum_eq_sum_of_support_subset _ hsupp, LinearMap.sum_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [hterm]
  split_ifs with h
  · obtain ⟨b0, hb0⟩ : ∃ b0 : ℕ, n + a + c = b0 := ⟨_, (Int.toNat_of_nonneg h).symm⟩
    rw [hb0, Int.toNat_natCast, Finset.sum_eq_single b0]
    · rw [if_pos rfl]
    · intro b _ hb
      rw [if_neg (by exact_mod_cast hb)]
    · intro hb
      rw [if_pos rfl, hf b0 (by simpa using hb), LinearMap.zero_apply, map_zero, smul_zero]
  · exact Finset.sum_eq_zero fun b _ => if_neg (by omega)

end BraidElt

section ClosedForm

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V}

/-- **The braid element on a string.**  Let `η` be a primitive vector of weight `N ≥ 0` in a
module over quantum `sl₂`.  Lusztig's braid element with parameter `u` (where `u` is `v` or
`v⁻¹`, so that the Gaussian binomial coefficients of `u` and `v` agree) sends `F^(j) η` to
`(-1)^(N + j) u^(N - 2 j + j (N - j + 1)) F^(N-j) η`, for `j ≤ N`. -/
theorem braidElt_apply_dividedPower_apply_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {u : kˣ}
    (hu : ∀ n m, qBinomial u n m = qBinomial v n m) {P : ℤ → Module.End k V} {M : ℕ}
    (hEM : ∀ a, M ≤ a → dividedPowerB v E a = 0) (hFM : ∀ a, M ≤ a → dividedPowerB v F a = 0)
    {η : V} {N : ℕ} (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0)
    (hP : ∀ (j : ℕ) (m : ℤ), P m (dividedPowerB v F j η) =
      if m = (N : ℤ) - 2 * j then dividedPowerB v F j η else 0) {j : ℕ} (hj : j ≤ N) :
    braidElt u (dividedPowerB v E) (dividedPowerB v F) P (dividedPowerB v F j η) =
      ((-1 : k) ^ (N + j) * ((u ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB v F (N - j) η := by
  have hEM' : ∀ a, max M (j + 1) ≤ a → dividedPowerB v E a = 0 :=
    fun a ha => hEM a (le_trans (le_max_left _ _) ha)
  have hFM' : ∀ a, max M (j + 1) ≤ a → dividedPowerB v F a = 0 :=
    fun a ha => hFM a (le_trans (le_max_left _ _) ha)
  have hsub : Finset.range (j + 1) ⊆ Finset.range (max M (j + 1)) :=
    Finset.range_subset_range.mpr (le_max_right _ _)
  -- the terms with `c ≤ j`
  have hterm : ∀ a c : ℕ, c ≤ j →
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : kˣ) : k)) •
          dividedPowerB v E a (dividedPowerB v F ((N : ℤ) - 2 * j + a + c).toNat
            (dividedPowerB v E c (dividedPowerB v F j η)))
       else 0) =
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : kˣ) : k)) *
          (qBinomial u (N - j + c) c *
            qBinomial u (((N : ℤ) - 2 * j + a + c).toNat + (j - c))
              ((N : ℤ) - 2 * j + a + c).toNat *
            qBinomial u j a)
       else 0) • dividedPowerB v F (N - j) η := by
    intro a c hc
    split_ifs with h
    · obtain ⟨b, hb⟩ : ∃ b : ℕ, (N : ℤ) - 2 * j + a + c = b := ⟨_, (Int.toNat_of_nonneg h).symm⟩
      rw [hb, Int.toNat_natCast]
      have e1 : N + c - j = N - j + c := by omega
      have e2 : N + a - (b + (j - c)) = j := by omega
      have e3 : b + (j - c) - a = N - j := by omega
      rw [dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hE
          hc (by omega), map_smul, ← Module.End.mul_apply (dividedPowerB v F b),
        dividedPower_mul_dividedPower v F (KBinomial.qFactorial_ne_zero hv _),
        LinearMap.smul_apply, map_smul, map_smul,
        dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hE
          (by omega) (by omega), e1, e2, e3, smul_smul, smul_smul, smul_smul, hu, hu, hu]
      congr 1
      ring
    · rw [zero_smul]
  -- the terms with `c > j` vanish
  have hzero : ∀ a c : ℕ, j < c →
      (if 0 ≤ (N : ℤ) - 2 * j + a + c then
        ((-1 : k) ^ ((N : ℤ) - 2 * j + a + c).toNat *
          ((u ^ ((((N : ℤ) - 2 * j + a + c).toNat : ℤ) - a * c) : kˣ) : k)) •
          dividedPowerB v E a (dividedPowerB v F ((N : ℤ) - 2 * j + a + c).toNat
            (dividedPowerB v E c (dividedPowerB v F j η)))
       else 0) = 0 := by
    intro a c hc
    rw [dividedPower_apply_dividedPower_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE,
      if_neg (not_le.mpr hc), map_zero, map_zero, smul_zero, ite_self]
  rw [braidElt_apply_of_weight u _ _ P hEM' hFM' (hP j), ← sum_braidElt_coeff u hj,
    Finset.sum_smul]
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_smul, ← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun c hc =>
        hterm a c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
    · intro c _ hc
      exact hzero a c (by simpa using hc)
  · intro a _ ha
    have haj : j < a := by simpa using ha
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_eq_zero fun c hc => ?_
      rw [hterm a c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)),
        qBinomial_eq_zero_of_lt u haj, mul_zero, mul_zero, ite_self, zero_smul]
    · intro c _ hc
      exact hzero a c (by simpa using hc)

end ClosedForm

section Inverse

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {v : kˣ}
  {E F K K' : Module.End k V}

/-- A non-zero primitive vector killed by a divided power of `F` has weight `n ≥ 0`. -/
theorem weight_nonneg_of_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {η : V} {n : ℤ}
    (hη : K η = (v : k) ^ n • η) (hE : E η = 0) {m : ℕ} (hm : dividedPowerB v F m η = 0)
    (h0 : η ≠ 0) : 0 ≤ n := by
  by_contra hneg
  have h := mem_of_apply_mem_of_weight_neg hv hKK' hK'K hKE hKF hEF (W := ⊥)
    (fun w hw => by rw [(Submodule.mem_bot k).mp hw, map_zero]; exact Submodule.zero_mem _)
    (fun w hw => by rw [(Submodule.mem_bot k).mp hw, map_zero]; exact Submodule.zero_mem _)
    (not_le.mp hneg) hη hm (by rw [hE]; exact Submodule.zero_mem _)
  exact h0 ((Submodule.mem_bot k).mp h)

/-- The string of a primitive vector `η` of weight `N ≥ 0` stops after `N` steps: `F^(j) η = 0`
for `j > N`, when `F` is nilpotent. -/
theorem dividedPower_apply_primitive_eq_zero (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K')) {η : V} {N : ℕ}
    (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {m : ℕ} (hm : dividedPowerB v F m = 0)
    {j : ℕ} (hj : N < j) : dividedPowerB v F j η = 0 := by
  have h1 : dividedPowerB v F (N + 1) η = 0 := by
    have hw := apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη (N + 1)
    have hEz : E (dividedPowerB v F (N + 1) η) = 0 := by
      rw [apply_dividedPower_succ_apply_of_primitive hv hKK' hK'K hKE hKF hEF hη hE, sub_self,
        qInt_zero, zero_smul]
    have h := mem_of_apply_mem_of_weight_neg hv hKK' hK'K hKE hKF hEF (W := ⊥)
      (fun w hw => by rw [(Submodule.mem_bot k).mp hw, map_zero]; exact Submodule.zero_mem _)
      (fun w hw => by rw [(Submodule.mem_bot k).mp hw, map_zero]; exact Submodule.zero_mem _)
      (n := (N : ℤ) + ((N + 1 : ℕ) : ℤ) * (-2)) (by push_cast; omega) hw (m := m)
      (by rw [hm, LinearMap.zero_apply]) (by rw [hEz]; exact Submodule.zero_mem _)
    exact (Submodule.mem_bot k).mp h
  have h2 : (F ^ (N + 1)) η = 0 := by
    rw [← qFactorial_smul_dividedPower v F (KBinomial.qFactorial_ne_zero hv (N + 1)),
      LinearMap.smul_apply, h1, smul_zero]
  rw [dividedPowerB, LinearMap.smul_apply, ← Nat.sub_add_cancel (Nat.succ_le_of_lt hj), pow_add,
    Module.End.mul_apply, h2, map_zero, smul_zero]

variable {P : ℤ → Module.End k V}

/-- The braid element for the exchanged data on a string: for a primitive vector `η` of weight
`N ≥ 0` and `j ≤ N`, the element `braidElt v⁻¹ F^(•) E^(•) (P ∘ neg)` sends `F^(N-j) η` to
`(-1)^(N + j) v^(-(N - 2 j + j (N - j + 1))) F^(j) η`. -/
theorem braidElt_inv_apply_dividedPower_apply_primitive (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K'))
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) {M : ℕ}
    (hEM : ∀ a, M ≤ a → dividedPowerB v E a = 0) (hFM : ∀ a, M ≤ a → dividedPowerB v F a = 0)
    {η : V} {N : ℕ} (hη : K η = (v : k) ^ (N : ℤ) • η) (hE : E η = 0) {j : ℕ} (hj : j ≤ N) :
    braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n))
        (dividedPowerB v F (N - j) η) =
      ((-1 : k) ^ (N + j) * ((v⁻¹ ^ ((N : ℤ) - 2 * j + j * ((N : ℤ) - j + 1)) : kˣ) : k)) •
        dividedPowerB v F j η := by
  -- the lowest weight vector of the string is primitive for the exchanged operators
  have hξw : K (dividedPowerB v F N η) =
      (v : k) ^ ((N : ℤ) + (N : ℤ) * (-2)) • dividedPowerB v F N η :=
    apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη N
  have hξK' : K' (dividedPowerB v F N η) = (v : k) ^ (N : ℤ) • dividedPowerB v F N η := by
    rw [inv_apply_of_apply_eq_zpow_smul hK'K hξw]
    congr 2
    ring
  have hξF : F (dividedPowerB v F N η) = 0 := by
    rw [← Module.End.mul_apply, KBinomial.mul_dividedPower hv, LinearMap.smul_apply,
      dividedPower_apply_primitive_eq_zero hv hKK' hK'K hKE hKF hEF hη hE (hFM M le_rfl)
        (Nat.lt_succ_self N), smul_zero]
  have hK'F := KBinomial.K'_mul_F hKK' hK'K hKF
  have hK'E := KBinomial.K'_mul_E hKK' hK'K hKE
  have hFE : F * E - E * F = ((v : k) - (v : k)⁻¹)⁻¹ • (K' - K) := by
    rw [← neg_sub, hEF, ← smul_neg, neg_sub]
  -- the string of the exchanged operators is the same string, read backwards
  have hstr : ∀ i : ℕ, i ≤ N →
      dividedPowerB v E i (dividedPowerB v F N η) = dividedPowerB v F (N - i) η := by
    intro i hi
    rw [dividedPower_apply_dividedPower_apply_of_primitive_nat hv hKK' hK'K hKE hKF hEF hη hE hi
      (Nat.le_add_right N i), Nat.add_sub_cancel_left, qBinomial_self, one_smul]
  have hP' : ∀ (i : ℕ) (m : ℤ), P (-m) (dividedPowerB v E i (dividedPowerB v F N η)) =
      if m = (N : ℤ) - 2 * i then dividedPowerB v E i (dividedPowerB v F N η) else 0 := by
    intro i m
    rw [proj_apply_of_weight hv hP1 hPfin hPsum hP3
      (apply_dividedPower_apply_of_mul_eq_smul_mul hKE hξw i) (-m)]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> omega
  have h := braidElt_apply_dividedPower_apply_primitive (E := F) (F := E) (K := K') (K' := K) hv
    hK'K hKK' hK'F hK'E hFE (u := v⁻¹) (fun n m => qBinomial_inv v n m)
    (P := fun n => P (-n)) hFM hEM hξK' hξF hP' hj
  rwa [hstr j hj, hstr (N - j) (Nat.sub_le N j), Nat.sub_sub_self hj] at h

/-- Lusztig's braid element and the braid element of the exchanged data are mutually inverse on
every vector of a module over quantum `sl₂` with finitely many weights. -/
theorem braidElt_inv_apply_braidElt_apply_and (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K'))
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) (z : V) :
    braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n))
        (braidElt v (dividedPowerB v E) (dividedPowerB v F) P z) = z ∧
      braidElt v (dividedPowerB v E) (dividedPowerB v F) P
        (braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n)) z) = z := by
  obtain ⟨ME, hME⟩ := exists_pow_eq_zero_of_mul_eq_smul_mul hv hP1 hPfin hPsum hP3 (d := 2)
    (by norm_num) hKE
  obtain ⟨MF, hMF⟩ := exists_pow_eq_zero_of_mul_eq_smul_mul hv hP1 hPfin hPsum hP3 (d := -2)
    (by norm_num) hKF
  have hEM : ∀ a, max ME MF ≤ a → dividedPowerB v E a = 0 :=
    fun a ha => dividedPower_eq_zero_of_pow_eq_zero hME (le_trans (le_max_left _ _) ha)
  have hFM : ∀ a, max ME MF ≤ a → dividedPowerB v F a = 0 :=
    fun a ha => dividedPower_eq_zero_of_pow_eq_zero hMF (le_trans (le_max_right _ _) ha)
  have hz : z ∈ Submodule.span k {x : V | ∃ (n : ℤ) (η : V) (j : ℕ),
      K η = (v : k) ^ n • η ∧ E η = 0 ∧ x = dividedPowerB v F j η} := by
    rw [span_dividedPower_apply_primitive_eq_top hv hKK' hK'K hKE hKF hEF hP1 hPfin hPsum hP3]
    exact Submodule.mem_top
  refine Submodule.span_induction
    (p := fun z _ => braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n))
        (braidElt v (dividedPowerB v E) (dividedPowerB v F) P z) = z ∧
      braidElt v (dividedPowerB v E) (dividedPowerB v F) P
        (braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n)) z) = z)
    ?_ ?_ ?_ ?_ hz
  · rintro x ⟨n, η, j, hη, hE, rfl⟩
    by_cases h0 : η = 0
    · rw [h0, map_zero]
      exact ⟨by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le
      (weight_nonneg_of_primitive hv hKK' hK'K hKE hKF hEF hη hE (m := max ME MF)
        (by rw [hFM _ le_rfl, LinearMap.zero_apply]) h0)
    rcases le_or_gt j N with hj | hj
    · -- the scalars of the two braid elements on the string are inverse to each other
      have hscal : ∀ i : ℕ,
          ((-1 : k) ^ (N + i) * ((v ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k)) *
            ((-1 : k) ^ (N + i) *
              ((v⁻¹ ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k)) = 1 := by
        intro i
        have h1 : ((v ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k) *
            ((v⁻¹ ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k) = 1 := by
          rw [← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one]
        have h2 : (-1 : k) ^ (N + i) * (-1 : k) ^ (N + i) = 1 := by
          rw [← pow_add, Even.neg_one_pow ⟨N + i, rfl⟩]
        linear_combination ((v ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k) *
          ((v⁻¹ ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k) * h2 + h1
      have hP : ∀ (j : ℕ) (m : ℤ), P m (dividedPowerB v F j η) =
          if m = (N : ℤ) - 2 * j then dividedPowerB v F j η else 0 := by
        intro j m
        rw [proj_apply_of_weight hv hP1 hPfin hPsum hP3
          (apply_dividedPower_apply_of_mul_eq_smul_mul hKF hη j) m]
        refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl <;> omega
      have hT : ∀ i : ℕ, i ≤ N →
          braidElt v (dividedPowerB v E) (dividedPowerB v F) P (dividedPowerB v F i η) =
            ((-1 : k) ^ (N + i) * ((v ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k)) •
              dividedPowerB v F (N - i) η := fun i hi =>
        braidElt_apply_dividedPower_apply_primitive hv hKK' hK'K hKE hKF hEF (u := v)
          (fun _ _ => rfl) hEM hFM hη hE hP hi
      have hT' : ∀ i : ℕ, i ≤ N →
          braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n))
              (dividedPowerB v F (N - i) η) =
            ((-1 : k) ^ (N + i) *
              ((v⁻¹ ^ ((N : ℤ) - 2 * i + i * ((N : ℤ) - i + 1)) : kˣ) : k)) •
                dividedPowerB v F i η := fun i hi =>
        braidElt_inv_apply_dividedPower_apply_primitive hv hKK' hK'K hKE hKF hEF hP1 hPfin hPsum
          hP3 hEM hFM hη hE hi
      constructor
      · rw [hT j hj, map_smul, hT' j hj, smul_smul, hscal, one_smul]
      · have h := hT' (N - j) (Nat.sub_le N j)
        rw [Nat.sub_sub_self hj] at h
        rw [h, map_smul, hT (N - j) (Nat.sub_le N j), Nat.sub_sub_self hj, smul_smul, mul_comm,
          hscal, one_smul]
    · rw [dividedPower_apply_primitive_eq_zero hv hKK' hK'K hKE hKF hEF hη hE (hFM _ le_rfl) hj]
      exact ⟨by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩
  · exact ⟨by rw [map_zero, map_zero], by rw [map_zero, map_zero]⟩
  · rintro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨by rw [map_add, map_add, hx1, hy1], by rw [map_add, map_add, hx2, hy2]⟩
  · rintro c x _ ⟨hx1, hx2⟩
    exact ⟨by rw [map_smul, map_smul, hx1], by rw [map_smul, map_smul, hx2]⟩

/-- **Lusztig's braid element is invertible**: on a module over quantum `sl₂` with finitely many
weights, at a parameter `v` which is not a root of unity, the braid element followed by the braid
element of the exchanged data (`E` and `F` exchanged, `v` inverted, weights negated) is the
identity. -/
theorem braidElt_mul_braidElt_inv (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K'))
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) :
    braidElt v (dividedPowerB v E) (dividedPowerB v F) P *
      braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n)) = 1 :=
  LinearMap.ext fun z =>
    (braidElt_inv_apply_braidElt_apply_and hv hKK' hK'K hKE hKF hEF hP1 hPfin hPsum hP3 z).2

/-- **Lusztig's braid element is invertible**, other order: the braid element of the exchanged
data followed by the braid element is the identity. -/
theorem braidElt_inv_mul_braidElt (hv : ∀ n : ℕ, n ≠ 0 → v ^ n ≠ 1)
    (hKK' : K * K' = 1) (hK'K : K' * K = 1) (hKE : K * E = (v : k) ^ (2 : ℤ) • (E * K))
    (hKF : K * F = (v : k) ^ (-2 : ℤ) • (F * K))
    (hEF : E * F - F * E = ((v : k) - (v : k)⁻¹)⁻¹ • (K - K'))
    (hP1 : ∀ m n, P m * P n = if m = n then P n else 0) (hPfin : {n | P n ≠ 0}.Finite)
    (hPsum : ∑ᶠ n, P n = 1) (hP3 : ∀ n, K * P n = (v : k) ^ n • P n) :
    braidElt v⁻¹ (dividedPowerB v F) (dividedPowerB v E) (fun n => P (-n)) *
      braidElt v (dividedPowerB v E) (dividedPowerB v F) P = 1 :=
  LinearMap.ext fun z =>
    (braidElt_inv_apply_braidElt_apply_and hv hKK' hK'K hKE hKF hEF hP1 hPfin hPsum hP3 z).1

end Inverse

end QuantumGroup

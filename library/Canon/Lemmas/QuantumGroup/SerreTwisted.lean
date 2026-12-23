/-
The quantum Serre element as an iterated twisted commutator.
-/
import Canon.QuantumGroup.Basic
import Canon.Lemmas.QuantumGroup.TwistedAd
import Canon.Lemmas.QuantumGroup.QNumber
import Mathlib.Tactic.LinearCombination

/-!
# The quantum Serre element as an iterated twisted commutator

`QuantumGroup.qSerre k v n x z`, the sum `∑ (-1)^l [n choose l]_v x^(n-l) z x^l`, is the iterated
twisted commutator of `x` on `z` with twists `v^(1-n), v^(3-n), …, v^(n-1)`
(`QuantumGroup.qSerre_eq_twAd`).  Consequences: the behaviour of quantum Serre elements under
sums of commuting-up-to-scalar elements (coproduct), under right multiplication by
commuting-up-to-scalar elements and in the opposite algebra (antipode).
-/

namespace QuantumGroup

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- The iterated twisted commutator with twists `v^a, v^(a+2), …, v^(a+2(m-1))` as a sum of
monomials `x^(m-l) z x^l` with Gaussian binomial coefficients. -/
theorem twAd_serreTwists_eq_sum (v : kˣ) (a : ℤ) (x z : B) (m : ℕ) :
    twAd x (serreTwists ((v ^ a : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) m) z =
      ∑ l ∈ Finset.range (m + 1),
        ((-1 : k) ^ l * ((v ^ ((l : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) * qBinomial v m l) •
          (x ^ (m - l) * z * x ^ l) := by
  induction m with
  | zero => simp [qBinomial]
  | succ m ih =>
    rw [serreTwists_succ, twAd_cons, ih, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    -- the first sum, extended by a vanishing term and with the term `l = 0` split off
    have e1 : ∑ l ∈ Finset.range (m + 1),
          x * ((-1 : k) ^ l * ((v ^ ((l : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) * qBinomial v m l) •
            (x ^ (m - l) * z * x ^ l) =
        ∑ l ∈ Finset.range (m + 1),
          ((-1 : k) ^ (l + 1) * ((v ^ (((l + 1 : ℕ) : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) *
            qBinomial v m (l + 1)) • (x ^ (m - l) * z * x ^ (l + 1)) + x ^ (m + 1) * z := by
      have : ∑ l ∈ Finset.range (m + 1),
          x * ((-1 : k) ^ l * ((v ^ ((l : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) * qBinomial v m l) •
            (x ^ (m - l) * z * x ^ l) =
          ∑ l ∈ Finset.range (m + 1 + 1),
            ((-1 : k) ^ l * ((v ^ ((l : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) * qBinomial v m l) •
              (x ^ (m + 1 - l) * z * x ^ l) := by
        rw [Finset.sum_range_succ _ (m + 1), qBinomial_eq_zero_of_lt v (Nat.lt_succ_self m)]
        simp only [mul_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
        rw [mul_smul_comm, Nat.succ_sub hl', pow_succ']
        simp only [mul_assoc]
      rw [this, Finset.sum_range_succ']
      simp
    rw [e1, Finset.sum_range_succ' _ (m + 1)]
    simp only [Nat.succ_sub_succ, Nat.sub_zero]
    have e3 : ((-1 : k) ^ 0 * ((v ^ (((0 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 + a)) : kˣ) : k) *
        qBinomial v (m + 1) 0) • (x ^ (m + 1) * z * x ^ 0) = x ^ (m + 1) * z := by
      simp [qBinomial]
    rw [e3, add_sub_right_comm]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, smul_smul, mul_assoc (x ^ (m - l) * z), ← pow_succ, ← sub_smul]
    congr 1
    have h1 : ((v ^ (((l + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 + a)) : kˣ) : k) *
        ((v ^ (-((l : ℤ) + 1)) : kˣ) : k) =
        ((v ^ (((l + 1 : ℕ) : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      push_cast
      ring
    have h2 : ((v ^ (((l + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) - 1 + a)) : kˣ) : k) *
        ((v ^ ((m : ℤ) - (l : ℤ)) : kˣ) : k) =
        ((v ^ a : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ m *
          ((v ^ ((l : ℤ) * ((m : ℤ) - 1 + a)) : kˣ) : k) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul,
        ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 2
      push_cast
      ring
    simp only [qBinomial]
    linear_combination (-((-1 : k) ^ (l + 1) * qBinomial v m (l + 1))) * h1 -
      ((-1 : k) ^ (l + 1) * qBinomial v m l) * h2

/-- **The quantum Serre element is an iterated twisted commutator**, with twists
`v^(1-n), v^(3-n), …, v^(n-1)`. -/
theorem qSerre_eq_twAd (v : kˣ) (n : ℕ) (x z : B) :
    qSerre k v n x z =
      twAd x (serreTwists ((v ^ (1 - (n : ℤ)) : kˣ) : k) ((v ^ (2 : ℤ) : kˣ) : k) n) z := by
  rw [twAd_serreTwists_eq_sum, qSerre]
  refine Finset.sum_congr rfl fun l _ => ?_
  have : (l : ℤ) * ((n : ℤ) - 1 + (1 - (n : ℤ))) = 0 := by ring
  rw [this, zpow_zero, Units.val_one, mul_one]

/-- **Quantum Serre elements of sums.** If `x y = v² y x`, `x w = v^(-m) w x` and
`y z = v^m z y`, then the quantum Serre element with exponent `m + 1` of `(x + y, z + w)` is
the sum of those of `(x, z)` and `(y, w)`. -/
theorem qSerre_add_add (v : kˣ) (m : ℕ) {x y z w : B}
    (hxy : x * y = ((v ^ (2 : ℤ) : kˣ) : k) • (y * x))
    (hxw : x * w = ((v ^ (-(m : ℤ)) : kˣ) : k) • (w * x))
    (hyz : y * z = ((v ^ (m : ℤ) : kˣ) : k) • (z * y)) :
    qSerre k v (m + 1) (x + y) (z + w) = qSerre k v (m + 1) x z + qSerre k v (m + 1) y w := by
  have h1 : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
  rw [qSerre_eq_twAd, qSerre_eq_twAd, qSerre_eq_twAd, h1]
  refine twAd_add_add (p' := ((v ^ (-2 : ℤ) : kˣ) : k)) ?_ m hxy hxw ?_
  · rw [← Units.val_mul, ← zpow_add]; simp
  · have : ((v ^ (-(m : ℤ)) : kˣ) : k) * ((v ^ (2 : ℤ) : kˣ) : k) ^ m = ((v ^ (m : ℤ) : kˣ) : k) := by
      rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
      congr 2
      ring
    rw [this]
    exact hyz

/-- If the quantum Serre element of `(x, z)` vanishes, so does that of `(x * g, z * h)`, when
`g` commutes with `x` up to `a` and with `z` up to `b`, `h` commutes with `x` up to `b`, and `g`,
`h` commute. -/
theorem qSerre_mul_right_eq_zero (v : kˣ) (n : ℕ) {x z g h : B} {a b : k}
    (hgx : g * x = a • (x * g)) (hgz : g * z = b • (z * g)) (hhx : h * x = b • (x * h))
    (hgh : g * h = h * g) (h0 : qSerre k v n x z = 0) : qSerre k v n (x * g) (z * h) = 0 := by
  rw [qSerre_eq_twAd] at h0 ⊢
  exact twAd_mul_right_eq_zero hgx hgz hhx hgh h0

/-- If the quantum Serre element of `(x, z)` vanishes, so does that of their images in the
opposite algebra: the quantum Serre relation is stable under reversing products. -/
theorem qSerre_op_eq_zero (v : kˣ) (n : ℕ) {x z : B} (h0 : qSerre k v n x z = 0) :
    qSerre k v n (MulOpposite.op x) (MulOpposite.op z) = 0 := by
  rw [qSerre_eq_twAd] at h0 ⊢
  rw [twAd_op]
  cases n with
  | zero => simpa using h0
  | succ m =>
    have h1 : (1 : ℤ) - ((m + 1 : ℕ) : ℤ) = -(m : ℤ) := by push_cast; ring
    rw [h1] at h0 ⊢
    obtain ⟨s, hs⟩ := twAdR_serreTwists (k := k) x z (v ^ (-(m : ℤ))) (v ^ (2 : ℤ)) m (by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add]
      have : -(m : ℤ) + (-(m : ℤ) + 2 * (m : ℤ)) = 0 := by ring
      rw [this, zpow_zero])
    rw [hs, h0, smul_zero, MulOpposite.op_zero]

end QuantumGroup

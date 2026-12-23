import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Cone
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.LeftExponents
import Canon.Lemmas.QuantumAffine.ScreeningOperator
import Canon.Lemmas.QuantumAffine.StringExponent

/-!
# The chain of a string

For a string of `n` variables at node `i` from `b` the chain is formed by the string times
`A_{i,b r^{2n-1}}⁻¹ ⋯ A_{i,b r^{2m+1}}⁻¹`, `m ≤ n`, where `r = q_i`. Their sum is killed by the
screening operator of the node: it lifts the q-character of the Kirillov–Reshetikhin module of
`𝔰𝔩₂`.

## Main statements

* `QuantumGroup.QuantumAffine.screeningOperator_chainSum`.
-/

open AddMonoidAlgebra

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ) (i : I)

/-- The exponent of `A_{i,b r} A_{i,b r^3} ⋯ A_{i,b r^{2t-1}}`, with `r = q_i`. -/
noncomputable def rootString (b : ℂˣ) (t : ℕ) : I × ℂˣ →₀ ℤ :=
  ∑ u ∈ Finset.range t, aExponent C q i (b * qPow C q i ^ (2 * u) * qPow C q i)

/-- The exponents of the chain of a string: the string times the inverses of the factors `A` at
the points `b r^{2u+1}`, `m ≤ u < n`. -/
noncomputable def chainExponent (n : ℕ) (b : ℂˣ) (m : ℕ) : I × ℂˣ →₀ ℤ :=
  stringExponent (qPow C q i) i n b - rootString C q i b n + rootString C q i b m

/-- The sum of the monomials of the chain of a string. -/
noncomputable def chainSum (n : ℕ) (b : ℂˣ) : QCharacterRing I :=
  ∑ m ∈ Finset.range (n + 1), single (chainExponent C q i n b m) 1

/-- The top of the chain is the string. -/
theorem chainExponent_self (n : ℕ) (b : ℂˣ) :
    chainExponent C q i n b n = stringExponent (qPow C q i) i n b := by
  rw [chainExponent, sub_add_cancel]

/-- The chain below its top. -/
theorem chainExponent_mem_belowSet {n : ℕ} (b : ℂˣ) {m : ℕ} (hm : m < n) :
    chainExponent C q i n b m ∈ belowSet C q (stringExponent (qPow C q i) i n b)
      {aExponent C q i (b * qPow C q i ^ (2 * n) * (qPow C q i)⁻¹)} := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  refine ⟨_, rfl, rootString C q i b m - rootString C q i b p, ?_, ?_⟩
  · rw [rootString, rootString, ← Finset.sum_range_add_sum_Ico _ (Nat.lt_succ_iff.mp hm),
      sub_add_cancel_left, ← Finset.sum_neg_distrib]
    exact sum_mem fun u _ => neg_aExponent_mem_lowerCone C q i _
  · rw [chainExponent, rootString, Finset.sum_range_succ, ← rootString,
      show b * qPow C q i ^ (2 * (p + 1)) * (qPow C q i)⁻¹ =
        b * qPow C q i ^ (2 * p) * qPow C q i by
          rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, pow_succ, pow_succ, ← mul_assoc,
            ← mul_assoc, mul_inv_cancel_right]]
    abel

/-- The rest of the chain below its top. -/
theorem chainSum_sub_single_mem (n : ℕ) (b : ℂˣ) :
    chainSum C q i n b - single (stringExponent (qPow C q i) i n b) 1 ∈
      supported ℤ ℤ (belowSet C q (stringExponent (qPow C q i) i n b)
        {x | n ≠ 0 ∧ x = aExponent C q i (b * qPow C q i ^ (2 * n) * (qPow C q i)⁻¹)}) := by
  rw [chainSum, Finset.sum_range_succ, chainExponent_self, add_sub_cancel_right]
  refine sum_mem fun m hm => fun {x} hx => ?_
  obtain rfl := Finset.mem_singleton.mp (Finsupp.support_single_subset hx)
  have hmn := Finset.mem_range.mp hm
  obtain ⟨_, rfl, y, hy, he⟩ := chainExponent_mem_belowSet C q i b hmn
  exact ⟨_, ⟨by omega, rfl⟩, y, hy, he⟩

/-- The identity behind the vanishing: for a symmetric kernel the rows cancel. -/
theorem sum_range_symmetric_eq_zero {G : Type*} [AddCommGroup G] (h : ℕ → ℕ → G)
    (hsymm : ∀ m t, h m t = h t m) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (∑ t ∈ Finset.range m, (h m t + h m (t + 1)) -
      ∑ t ∈ Finset.range n, h m (t + 1)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hold : ∀ m, ∑ t ∈ Finset.range (n + 1), h m (t + 1) =
        ∑ t ∈ Finset.range n, h m (t + 1) + h m (n + 1) :=
      fun m => Finset.sum_range_succ _ n
    rw [Finset.sum_range_succ, Finset.sum_add_distrib, add_sub_cancel_right,
      Finset.sum_congr rfl fun m _ => congrArg (_ - ·) (hold m)]
    simp only [sub_add_eq_sub_sub]
    rw [Finset.sum_sub_distrib, ih, zero_sub,
      Finset.sum_congr rfl fun m _ => hsymm (n + 1) m, neg_add_cancel]

/-- Moving the symbol of the screening module along a string. -/
theorem mk_single_mul_pow (b : ℂˣ) (t : ℕ) :
    (Submodule.Quotient.mk (Finsupp.single (b * qPow C q i ^ (2 * t)) 1) : ScreeningModule C q i) =
      (single (rootString C q i b t) 1 : QCharacterRing I) •
        Submodule.Quotient.mk (Finsupp.single b 1) := by
  induction t with
  | zero => simp [rootString, ← one_def]
  | succ t ih =>
    have hrel : (Submodule.Quotient.mk
          (Finsupp.single (b * qPow C q i ^ (2 * t) * qPow C q i ^ 2) 1) : ScreeningModule C q i) =
        (single (aExponent C q i (b * qPow C q i ^ (2 * t) * qPow C q i)) 1 : QCharacterRing I) •
          Submodule.Quotient.mk (Finsupp.single (b * qPow C q i ^ (2 * t)) 1) := by
      rw [← Submodule.Quotient.mk_smul, Finsupp.smul_single, smul_eq_mul, mul_one,
        Submodule.Quotient.eq]
      exact Submodule.subset_span ⟨_, rfl⟩
    rw [show b * qPow C q i ^ (2 * (t + 1)) = b * qPow C q i ^ (2 * t) * qPow C q i ^ 2 by
      rw [mul_add, pow_add, ← mul_assoc], hrel, ih, ← mul_smul, single_mul_single, one_mul,
      rootString, rootString, Finset.sum_range_succ, add_comm]

/-- **The chain of a string is killed by the screening operator of its node.** -/
theorem screeningOperator_chainSum (n : ℕ) (b : ℂˣ) :
    screeningOperator C q i (chainSum C q i n b) = 0 := by
  set S : ℕ → ScreeningModule C q i := fun t =>
    Submodule.Quotient.mk (Finsupp.single (b * qPow C q i ^ (2 * t)) 1) with hS
  have hstr : screeningSum C q i (nodeExponent i (stringExponent (qPow C q i) i n b)) =
      ∑ t ∈ Finset.range n, S t := by
    rw [stringExponent, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [nodeExponent_single, if_pos rfl, screeningSum_single, one_smul, hS]
  have hroot : ∀ m, screeningSum C q i (nodeExponent i (rootString C q i b m)) =
      ∑ t ∈ Finset.range m, (S t + S (t + 1)) := fun m => by
    rw [rootString, map_sum, map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      simp only [screeningSum_aExponent, hS]
      rw [show b * qPow C q i ^ (2 * (t + 1)) =
        b * qPow C q i ^ (2 * t) * qPow C q i ^ 2 by rw [mul_add, pow_add, ← mul_assoc]]
  set h : ℕ → ℕ → ScreeningModule C q i := fun m t =>
    (single (chainExponent C q i n b m + rootString C q i b t) 1 : QCharacterRing I) •
      Submodule.Quotient.mk (Finsupp.single b 1) with hh
  have hterm : ∀ m t, (single (chainExponent C q i n b m) 1 : QCharacterRing I) • S t = h m t :=
    fun m t => by
      rw [hS]; dsimp only
      rw [mk_single_mul_pow, ← mul_smul, single_mul_single, one_mul]
  rw [chainSum, map_sum, ← sum_range_symmetric_eq_zero h (fun m t => by
    simp only [hh, chainExponent, add_right_comm _ (rootString C q i b m)]) n]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [screeningOperator_single, one_smul]
  nth_rw 2 [chainExponent]
  rw [map_add, map_sub, map_add, map_sub, hstr, hroot, hroot, Finset.sum_add_distrib (s := Finset.range n),
    sub_add_cancel_left, neg_add_eq_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  simp only [smul_add, hterm]

end QuantumGroup.QuantumAffine

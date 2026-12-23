import Canon.QuantumGroup.IdempotentedForm
import Canon.Lemmas.QuantumGroup.Idempotented
import Canon.Lemmas.QuantumGroup.IdempotentedTriangular
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.LaurentExpansion

/-!
# The canonical basis of the idempotented quantum group: lemmas

* `QuantumGroup.isOnePlusExpansion_one_add_X_zpow_iff`: `1 + q ^ m` lies in `1 + q ℤ[[q]]`
  exactly for `m > 0`; `QuantumGroup.isOnePlusExpansion_one_add_zpow_mul_iff`: the same for
  `(1 + q ^ m) / (1 - q ^ (2 d))²`.
* The products of divided powers `E_i^(a) 1_lam`, `F_i^(a) 1_lam` and the products of two
  generators as classes of words.
-/

namespace QuantumGroup

/-- `1 + q ^ m` has expansion in `1 + q ℤ[[q]]` for `m ≥ 1`. -/
theorem isOnePlusExpansion_one_add_X_pow {m : ℕ} (hm : m ≠ 0) :
    IsOnePlusExpansion (1 + (RatFunc.X : RatFunc ℚ) ^ m) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  refine ⟨PowerSeries.X ^ n, ?_⟩
  rw [map_add, map_one, map_pow, RatFunc.coe_X, map_pow, PowerSeries.map_X, ← pow_succ',
    map_pow, PowerSeries.coe_X]

/-- `q ^ m` does not have an expansion in `1 + q ℤ[[q]]` for `m ≥ 1`. -/
theorem not_isOnePlusExpansion_X_pow {m : ℕ} (hm : m ≠ 0) :
    ¬ IsOnePlusExpansion ((RatFunc.X : RatFunc ℚ) ^ m) := by
  intro h
  have h1 := h.coeff_zero
  rw [map_pow, RatFunc.coe_X, HahnSeries.single_pow, HahnSeries.coeff_single_of_ne] at h1
  · exact zero_ne_one h1
  · intro h0
    have h2 : (m : ℤ) = 0 := by simpa using h0.symm
    exact hm (by exact_mod_cast h2)

/-- `1 + q ^ m`, for an integer `m`, has expansion in `1 + q ℤ[[q]]` exactly when `m > 0`. -/
theorem isOnePlusExpansion_one_add_X_zpow_iff (m : ℤ) :
    IsOnePlusExpansion (1 + (RatFunc.X : RatFunc ℚ) ^ m) ↔ 0 < m := by
  constructor
  · intro h
    by_contra hm
    rcases (not_lt.1 hm).eq_or_lt with h0 | hneg
    · rw [h0, zpow_zero, one_add_one_eq_two] at h
      exact not_isOnePlusExpansion_two h
    · obtain ⟨N, hN, hN0⟩ : ∃ N : ℕ, m = -(N : ℤ) ∧ N ≠ 0 := ⟨(-m).toNat, by omega, by omega⟩
      have hX : (RatFunc.X : RatFunc ℚ) ^ N =
          (1 + RatFunc.X ^ N) * (1 + (RatFunc.X : RatFunc ℚ) ^ m)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ h.ne_zero, hN, mul_add, mul_one, zpow_neg, zpow_natCast,
          mul_inv_cancel₀ (pow_ne_zero _ RatFunc.X_ne_zero), add_comm]
      exact not_isOnePlusExpansion_X_pow hN0
        (hX ▸ (isOnePlusExpansion_one_add_X_pow hN0).mul h.inv)
  · intro hm
    obtain ⟨N, rfl, hN⟩ : ∃ N : ℕ, m = N ∧ N ≠ 0 := ⟨m.toNat, by omega, by omega⟩
    rw [zpow_natCast]
    exact isOnePlusExpansion_one_add_X_pow hN

/-- `(1 + q ^ m) / (1 - q ^ (2 d))²`, for `d ≥ 1` and an integer `m`, has expansion in
`1 + q ℤ[[q]]` exactly when `m > 0`. -/
theorem isOnePlusExpansion_one_add_zpow_mul_iff {d : ℕ} (hd : d ≠ 0) (m : ℤ) :
    IsOnePlusExpansion ((1 + (RatFunc.X : RatFunc ℚ) ^ m) *
      ((1 - ((RatFunc.X : RatFunc ℚ) ^ d) ^ 2)⁻¹) ^ 2) ↔ 0 < m := by
  have hu : IsOnePlusExpansion (((1 - ((RatFunc.X : RatFunc ℚ) ^ d) ^ 2)⁻¹) ^ 2) := by
    have h1 : IsOnePlusExpansion ((1 - ((RatFunc.X : RatFunc ℚ) ^ d) ^ 2)⁻¹) := by
      rw [← pow_mul]
      exact isOnePlusExpansion_inv_one_sub_X_pow (Nat.mul_ne_zero hd two_ne_zero)
    rw [pow_two]
    exact h1.mul h1
  rw [← isOnePlusExpansion_one_add_X_zpow_iff]
  constructor
  · intro h
    have h2 := h.mul hu.inv
    rwa [mul_assoc, mul_inv_cancel₀ hu.ne_zero, mul_one] at h2
  · intro h
    exact h.mul hu

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

namespace Udot

open UdotOver

/-- The weight of the word with `a` letters `(e, i)` is the weight of the divided power
`(e, i, a)`. -/
theorem wt_map_replicate (e : ℤˣ) (i : I) (a : ℕ) :
    wt α ((List.replicate a i).map fun j => (e, j)) = wtDiv α [(e, i, a)] := by
  induction a with
  | zero => simp [wt, wtDiv]
  | succ a ih =>
    rw [List.replicate_succ, List.map_cons, wt_cons, ih]
    simp [wtDiv, add_smul, add_mul, add_comm]

/-- The monomial of the word with `a` letters `(e, i)` is a power of the generator. -/
theorem word_map_replicate (e : ℤˣ) (i : I) (a : ℕ) :
    word (RatFunc ℚ) ((List.replicate a i).map fun j => (e, j)) =
      FreeAlgebra.ι (RatFunc ℚ) (e, i) ^ a := by
  simp [word]

/-- The monomial `θ_i ⋯ θ_i` of the free algebra `'f` is a power of the generator. -/
theorem lusztigWord_replicate (i : I) (a : ℕ) :
    LusztigFree.word (List.replicate a i) = FreeAlgebra.ι (RatFunc ℚ) i ^ a := by
  simp [LusztigFree.word]

/-- The divided power `E_i^(a) 1_lam` (for `e = 1`) or `F_i^(a) 1_lam` (for `e = -1`) is the
class of the power of the generator divided by the quantum factorial. -/
theorem divWord_singleton_eq_smul_wordClass (e : ℤˣ) (i : I) (a : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, a)] = mu)
    (hw' : lam + wt α ((List.replicate a i).map fun j => (e, j)) = mu) :
    divWord C α h (RatFunc ℚ) indeterminate [(e, i, a)] lam mu hw =
      Ring.inverse (qFactorial (indeterminate ^ C.d i) a : RatFunc ℚ) •
        wordClass C α h lam mu ((List.replicate a i).map fun j => (e, j)) hw' := by
  apply Subtype.ext
  change mkFrom C α h (RatFunc ℚ) indeterminate lam
      (divWordFree C (RatFunc ℚ) indeterminate [(e, i, a)]) =
    Ring.inverse (qFactorial (indeterminate ^ C.d i) a : RatFunc ℚ) •
      mkFrom C α h (RatFunc ℚ) indeterminate lam
        (word (RatFunc ℚ) ((List.replicate a i).map fun j => (e, j)))
  rw [← mkFrom_smul, divWordFree_singleton, word_map_replicate]
  rfl

/-- The product `E_{e i} E_{e' j} 1_lam` of two generators, as a product of divided powers
with exponents `1`, is the class of the word of two letters. -/
theorem divWord_pair_eq_wordClass (e e' : ℤˣ) (i j : I) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, 1), (e', j, 1)] = mu)
    (hw' : lam + wt α [(e, i), (e', j)] = mu) :
    divWord C α h (RatFunc ℚ) indeterminate [(e, i, 1), (e', j, 1)] lam mu hw =
      wordClass C α h lam mu [(e, i), (e', j)] hw' := by
  apply Subtype.ext
  change mkFrom C α h (RatFunc ℚ) indeterminate lam
      (divWordFree C (RatFunc ℚ) indeterminate [(e, i, 1), (e', j, 1)]) =
    mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [(e, i), (e', j)])
  simp [divWordFree, word]

/-- The idempotent `1_lam` is the class of the empty word. -/
theorem one_eq_wordClass (lam : X) (hw : lam + wt α ([] : List (ℤˣ × I)) = lam) :
    (one C α h (RatFunc ℚ) indeterminate lam : Hom C α h lam lam) =
      wordClass C α h lam lam [] hw :=
  Subtype.ext (congrArg (mkFrom C α h (RatFunc ℚ) indeterminate lam)
    (word_nil (RatFunc ℚ)).symm)

/-- The commutator relation in `U̇ 1_lam`: the class of `F_i E_i` minus the class of `E_i F_i`
is a multiple of the class of `1`. -/
theorem mkFrom_FE_sub_EF (i : I) (lam : X) :
    mkFrom C α h (RatFunc ℚ) indeterminate lam
        (FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i) * FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) -
      mkFrom C α h (RatFunc ℚ) indeterminate lam
        (FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i) * FreeAlgebra.ι (RatFunc ℚ) ((-1 : ℤˣ), i)) =
      (-(qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ)) •
        mkFrom C α h (RatFunc ℚ) indeterminate lam 1 := by
  have hw : lam + wtDiv α [((1 : ℤˣ), i, 1), ((-1 : ℤˣ), i, 1)] = lam := by simp [wtDiv]
  have hw' : lam + wtDiv α [((-1 : ℤˣ), i, 1), ((1 : ℤˣ), i, 1)] = lam := by simp [wtDiv]
  have h1 := congrArg Subtype.val
    (divWord_EF_sub_FE C α h (RatFunc ℚ) indeterminate i lam hw hw')
  have h2 : mkFrom C α h (RatFunc ℚ) indeterminate lam
        (divWordFree C (RatFunc ℚ) indeterminate [(1, i, 1), (-1, i, 1)]) -
      mkFrom C α h (RatFunc ℚ) indeterminate lam
        (divWordFree C (RatFunc ℚ) indeterminate [(-1, i, 1), (1, i, 1)]) =
      (qInt (indeterminate ^ C.d i) (h i lam) : RatFunc ℚ) •
        mkFrom C α h (RatFunc ℚ) indeterminate lam 1 := h1
  simp only [divWordFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    dividedPower_one] at h2
  rw [neg_smul, ← h2, neg_sub]

end Udot

end QuantumGroup

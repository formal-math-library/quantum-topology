import Canon.NumberTheory.Cyclotomic.ComplexRootOfUnity
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace ComplexRootOfUnitySanity

open Complex

/-! ### Examples -/

/-- `1` is a root of unity. -/
theorem isRootOfUnity_one : IsRootOfUnity 1 :=
  ⟨1, Nat.one_pos, one_pow 1⟩

/-- `-1` is a root of unity: its square is `1`. -/
theorem isRootOfUnity_neg_one : IsRootOfUnity (-1) :=
  ⟨2, Nat.two_pos, by norm_num⟩

/-- The imaginary unit is a root of unity: its fourth power is `1`. -/
theorem isRootOfUnity_I : IsRootOfUnity I :=
  ⟨4, by norm_num, I_pow_four⟩

/-- The standard `n`-th root `exp (2πi / n)` is a root of unity for every positive `n`. -/
theorem isRootOfUnity_exp {n : ℕ} (hn : 0 < n) : IsRootOfUnity (exp (2 * Real.pi * I / n)) :=
  ⟨n, hn, (isPrimitiveRoot_exp n hn.ne').pow_eq_one⟩

/-! ### Non-examples -/

/-- `0` is not a root of unity. -/
theorem not_isRootOfUnity_zero : ¬ IsRootOfUnity 0 := by
  rintro ⟨n, hn, h⟩
  rw [zero_pow hn.ne'] at h
  exact zero_ne_one h

/-- A root of unity has absolute value `1`. -/
theorem norm_eq_one_of_isRootOfUnity {ζ : ℂ} (h : IsRootOfUnity ζ) : ‖ζ‖ = 1 := by
  obtain ⟨n, hn, h⟩ := h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hn.ne').1 (by rw [← norm_pow, h, norm_one])

/-- `2` is not a root of unity: its powers grow. -/
theorem not_isRootOfUnity_two : ¬ IsRootOfUnity 2 := by
  intro h
  have h2 := norm_eq_one_of_isRootOfUnity h
  norm_num at h2

/-! ### Properties -/

/-- Being a root of unity is having finite order in the multiplicative monoid of `ℂ`. -/
theorem isRootOfUnity_iff_isOfFinOrder (ζ : ℂ) : IsRootOfUnity ζ ↔ IsOfFinOrder ζ :=
  isOfFinOrder_iff_pow_eq_one.symm

/-- A complex number is a root of unity exactly when it is a primitive `n`-th root of unity for
some positive `n`. -/
theorem isRootOfUnity_iff_exists_isPrimitiveRoot (ζ : ℂ) :
    IsRootOfUnity ζ ↔ ∃ n : ℕ, 0 < n ∧ IsPrimitiveRoot ζ n := by
  constructor
  · intro h
    have hfin := (isRootOfUnity_iff_isOfFinOrder ζ).1 h
    exact ⟨orderOf ζ, orderOf_pos_iff.2 hfin, IsPrimitiveRoot.orderOf ζ⟩
  · rintro ⟨n, hn, h⟩
    exact ⟨n, hn, h.pow_eq_one⟩

/-- The roots of unity are the numbers `exp (2πi k / n)` with `n` positive and `k < n`. -/
theorem isRootOfUnity_iff_exists_exp (ζ : ℂ) :
    IsRootOfUnity ζ ↔ ∃ n : ℕ, 0 < n ∧ ∃ k < n, exp (2 * Real.pi * I * (k / n)) = ζ := by
  constructor
  · rintro ⟨n, hn, h⟩
    have : NeZero n := ⟨hn.ne'⟩
    have hu : IsUnit ζ := IsUnit.of_pow_eq_one h hn.ne'
    obtain ⟨u, rfl⟩ := hu
    have hmem : u ∈ rootsOfUnity n ℂ := by
      rw [_root_.mem_rootsOfUnity]
      exact Units.ext (by simpa using h)
    obtain ⟨k, hk, hkn⟩ := (Complex.mem_rootsOfUnity n u).1 hmem
    exact ⟨n, hn, k, hk, hkn⟩
  · rintro ⟨n, hn, k, -, rfl⟩
    refine ⟨n, hn, ?_⟩
    rw [← exp_nat_mul, exp_eq_one_iff]
    refine ⟨k, ?_⟩
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    push_cast
    field_simp

/-- The product of two roots of unity is a root of unity. -/
theorem isRootOfUnity_mul {ζ ξ : ℂ} (hζ : IsRootOfUnity ζ) (hξ : IsRootOfUnity ξ) :
    IsRootOfUnity (ζ * ξ) := by
  obtain ⟨m, hm, h1⟩ := hζ
  obtain ⟨n, hn, h2⟩ := hξ
  refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
  rw [mul_pow, pow_mul, h1, one_pow, mul_comm m n, pow_mul, h2, one_pow, one_mul]

/-- The inverse of a root of unity is a root of unity. -/
theorem isRootOfUnity_inv {ζ : ℂ} (hζ : IsRootOfUnity ζ) : IsRootOfUnity ζ⁻¹ := by
  obtain ⟨m, hm, h1⟩ := hζ
  exact ⟨m, hm, by rw [inv_pow, h1, inv_one]⟩

/-- Every power of a root of unity is a root of unity. -/
theorem isRootOfUnity_pow {ζ : ℂ} (hζ : IsRootOfUnity ζ) (k : ℕ) : IsRootOfUnity (ζ ^ k) := by
  obtain ⟨m, hm, h1⟩ := hζ
  exact ⟨m, hm, by rw [← pow_mul, mul_comm, pow_mul, h1, one_pow]⟩

/-! ### The order -/

/-- The order is Mathlib's `orderOf`. -/
theorem rootOfUnityOrder_eq_orderOf (ζ : ℂ) : rootOfUnityOrder ζ = orderOf ζ := by
  unfold rootOfUnityOrder
  by_cases h : IsOfFinOrder ζ
  · refine le_antisymm (Nat.sInf_le ⟨orderOf_pos_iff.2 h, pow_orderOf_eq_one ζ⟩) ?_
    have hne : {n : ℕ | 0 < n ∧ ζ ^ n = 1}.Nonempty :=
      ⟨orderOf ζ, orderOf_pos_iff.2 h, pow_orderOf_eq_one ζ⟩
    obtain ⟨hpos, hpow⟩ := Nat.sInf_mem hne
    exact orderOf_le_of_pow_eq_one hpos hpow
  · rw [orderOf_eq_zero h]
    have hempty : {n : ℕ | 0 < n ∧ ζ ^ n = 1} = ∅ :=
      Set.eq_empty_of_forall_notMem fun n hn => h (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn⟩)
    rw [hempty, Nat.sInf_empty]

/-- For a root of unity the order is positive and `ζ` raised to it is `1`. -/
theorem rootOfUnityOrder_spec {ζ : ℂ} (h : IsRootOfUnity ζ) :
    0 < rootOfUnityOrder ζ ∧ ζ ^ rootOfUnityOrder ζ = 1 :=
  Nat.sInf_mem (s := {n : ℕ | 0 < n ∧ ζ ^ n = 1}) h

/-- The order is at most every positive exponent that sends `ζ` to `1`. -/
theorem rootOfUnityOrder_le {ζ : ℂ} {m : ℕ} (hm : 0 < m) (h : ζ ^ m = 1) :
    rootOfUnityOrder ζ ≤ m :=
  Nat.sInf_le (s := {n : ℕ | 0 < n ∧ ζ ^ n = 1}) ⟨hm, h⟩

/-- A complex number is a root of unity exactly when its order is positive. -/
theorem isRootOfUnity_iff_rootOfUnityOrder_pos (ζ : ℂ) :
    IsRootOfUnity ζ ↔ 0 < rootOfUnityOrder ζ := by
  rw [rootOfUnityOrder_eq_orderOf, orderOf_pos_iff, isRootOfUnity_iff_isOfFinOrder]

/-- The order of `1` is `1`. -/
theorem rootOfUnityOrder_one : rootOfUnityOrder 1 = 1 := by
  rw [rootOfUnityOrder_eq_orderOf, orderOf_one]

/-- The order of `-1` is `2`. -/
theorem rootOfUnityOrder_neg_one : rootOfUnityOrder (-1) = 2 := by
  rw [rootOfUnityOrder_eq_orderOf, orderOf_neg_one, ringChar.eq_zero, if_neg (by norm_num)]

/-- The order of the imaginary unit is `4`. -/
theorem rootOfUnityOrder_I : rootOfUnityOrder I = 4 := by
  rw [rootOfUnityOrder_eq_orderOf]
  have h : IsPrimitiveRoot I 4 := by
    have h4 := isPrimitiveRoot_exp 4 (by norm_num)
    have hI : exp (2 * Real.pi * I / (4 : ℕ)) = I := by
      rw [show 2 * (Real.pi : ℂ) * I / (4 : ℕ) = (Real.pi : ℂ) / 2 * I by push_cast; ring]
      exact exp_pi_div_two_mul_I
    rwa [hI] at h4
  exact h.eq_orderOf.symm

/-- The standard `n`-th root `exp (2πi / n)` has order `n`. -/
theorem rootOfUnityOrder_exp {n : ℕ} (hn : 0 < n) :
    rootOfUnityOrder (exp (2 * Real.pi * I / n)) = n := by
  rw [rootOfUnityOrder_eq_orderOf]
  exact (isPrimitiveRoot_exp n hn.ne').eq_orderOf.symm

/-- On a number that is not a root of unity the order takes its default value `0`. -/
theorem rootOfUnityOrder_two : rootOfUnityOrder 2 = 0 := by
  rw [rootOfUnityOrder_eq_orderOf, orderOf_eq_zero_iff, ← isRootOfUnity_iff_isOfFinOrder]
  exact not_isRootOfUnity_two

end ComplexRootOfUnitySanity

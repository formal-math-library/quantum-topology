import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp

/-!
# The exponential of a locally nilpotent inner derivation

For an element `x` of an algebra over a commutative `ℚ`-algebra whose commutator `ad x` is locally
nilpotent, `exp (ad x)` is an algebra automorphism, with inverse `exp (-ad x)`.

## Main definitions

* `Canon.ExpAdjoint.expAd`: the finitely supported series `∑ (ad x)^n / n!`.
* `Canon.ExpAdjoint.adNilSubalgebra`: the elements killed by a power of `ad x`.
* `Canon.ExpAdjoint.expAdEquiv`: the automorphism.
-/

noncomputable section

open Finset

namespace Canon.ExpAdjoint

variable {k A : Type*} [CommRing k] [Algebra ℚ k] [Ring A] [Algebra k A]

variable (k) in
/-- The scalar `1 / n!`. -/
def invFact (n : ℕ) : k := algebraMap ℚ k ((n.factorial : ℚ)⁻¹)

variable (k) in
/-- The commutator `ad x : a ↦ x * a - a * x` as a linear map. -/
def adjoint (x : A) : Module.End k A := LinearMap.mulLeft k x - LinearMap.mulRight k x

omit [Algebra ℚ k] in
/-- The value of `ad x`. -/
@[simp] lemma adjoint_apply (x a : A) : adjoint k x a = x * a - a * x := rfl

omit [Algebra ℚ k] in
/-- `ad x` is linear in `x`. -/
lemma adjoint_neg (x : A) : adjoint k (-x) = -adjoint k x := by
  ext a
  simp [neg_sub]
  abel

omit [Algebra ℚ k] in
/-- `ad x` is a derivation of the product. -/
lemma ad_mul (x a b : A) :
    adjoint k x (a * b) = adjoint k x a * b + a * adjoint k x b := by
  simp only [adjoint_apply]
  noncomm_ring

omit [Algebra ℚ k] in
/-- The Leibniz formula for the powers of `ad x`. -/
lemma ad_pow_mul (x a b : A) (n : ℕ) :
    (adjoint k x ^ n) (a * b) = ∑ ij ∈ antidiagonal n,
      n.choose ij.1 • ((adjoint k x ^ ij.1) a * (adjoint k x ^ ij.2) b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul
      (M := A) (fun i j => (adjoint k x ^ i) a * (adjoint k x ^ j) b) n]
    rw [pow_succ', Module.End.mul_apply, ih, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun ij h => ?_
    rw [map_nsmul, ad_mul, nsmul_add, add_comm, pow_succ', pow_succ',
      Nat.choose_symm_of_eq_add (mem_antidiagonal.1 h).symm]
    rfl

variable (k) in
/-- The elements killed by a power of `ad x` form a subalgebra. -/
def adNilSubalgebra (x : A) : Subalgebra k A where
  carrier := {a | ∃ n, (adjoint k x ^ n) a = 0}
  mul_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    refine ⟨m + n, ?_⟩
    rw [ad_pow_mul]
    refine sum_eq_zero fun ij h => ?_
    rw [mem_antidiagonal] at h
    rcases le_or_gt m ij.1 with hm | hm
    · rw [Module.End.pow_map_zero_of_le hm ha, zero_mul, smul_zero]
    · rw [Module.End.pow_map_zero_of_le (show n ≤ ij.2 by omega) hb, mul_zero, smul_zero]
  add_mem' := by
    rintro a b ⟨m, ha⟩ ⟨n, hb⟩
    exact ⟨m + n, by rw [map_add, Module.End.pow_map_zero_of_le (by omega) ha,
      Module.End.pow_map_zero_of_le (by omega) hb, add_zero]⟩
  algebraMap_mem' r := ⟨1, by simp [adjoint_apply, Algebra.commutes]⟩

omit [Algebra ℚ k] in
/-- The powers of `ad (-x)` differ from those of `ad x` by signs. -/
lemma ad_neg_pow (x a : A) (n : ℕ) :
    (adjoint k (-x) ^ n) a = (-1 : k) ^ n • (adjoint k x ^ n) a := by
  rw [adjoint_neg, ← neg_one_smul k (adjoint k x), smul_pow, LinearMap.smul_apply]

variable (k) in
/-- `exp (ad x)` at `a`: the series `∑ (ad x)^n a / n!`, meant for `a` killed by a power. -/
def expAd (x a : A) : A := ∑ᶠ n : ℕ, invFact k n • (adjoint k x ^ n) a

/-- The series of `exp (ad x)` may be cut off where the power vanishes. -/
lemma expAd_eq_sum {x a : A} {N : ℕ} (h : (adjoint k x ^ N) a = 0) :
    expAd k x a = ∑ n ∈ range N, invFact k n • (adjoint k x ^ n) a := by
  refine finsum_eq_sum_of_support_subset _ fun n hn => ?_
  rw [coe_range, Set.mem_Iio]
  by_contra hN
  exact hn (by simp only [Module.End.pow_map_zero_of_le (not_lt.1 hN) h, smul_zero])

/-- `(n.choose p) / n! = 1 / (p! q!)` for `p + q = n`. -/
lemma invFact_mul_choose {p q n : ℕ} (h : p + q = n) :
    invFact k n * (n.choose p : k) = invFact k p * invFact k q := by
  subst h
  rw [← map_natCast (algebraMap ℚ k), invFact, invFact, invFact, ← map_mul, ← map_mul]
  congr 1
  have e : ((p + q).choose p : ℚ) * p.factorial * q.factorial = ((p + q).factorial : ℚ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h
  have h1 : (p.factorial : ℚ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  have h2 : (q.factorial : ℚ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have h3 : ((p + q).factorial : ℚ) ≠ 0 := by exact_mod_cast (p + q).factorial_ne_zero
  field_simp
  linear_combination e

/-- `exp (ad x)` is multiplicative on elements killed by powers of `ad x`. -/
lemma expAd_mul {x a b : A} (ha : a ∈ adNilSubalgebra k x) (hb : b ∈ adNilSubalgebra k x) :
    expAd k x (a * b) = expAd k x a * expAd k x b := by
  obtain ⟨P, hP⟩ := ha
  obtain ⟨Q, hQ⟩ := hb
  have hab : (adjoint k x ^ (P + Q)) (a * b) = 0 := by
    rw [ad_pow_mul]
    refine sum_eq_zero fun ij h => ?_
    rw [mem_antidiagonal] at h
    rcases le_or_gt P ij.1 with hm | hm
    · rw [Module.End.pow_map_zero_of_le hm hP, zero_mul, smul_zero]
    · rw [Module.End.pow_map_zero_of_le (show Q ≤ ij.2 by omega) hQ, mul_zero, smul_zero]
  set F : ℕ × ℕ → A := fun ij => (invFact k ij.1 • (adjoint k x ^ ij.1) a) *
    (invFact k ij.2 • (adjoint k x ^ ij.2) b) with hF
  have lhs : expAd k x (a * b) = ∑ n ∈ range (P + Q), ∑ ij ∈ antidiagonal n, F ij := by
    rw [expAd_eq_sum hab]
    refine sum_congr rfl fun n _ => ?_
    rw [ad_pow_mul, smul_sum]
    refine sum_congr rfl fun ij h => ?_
    simp only [F]
    rw [smul_mul_smul_comm, ← invFact_mul_choose (mem_antidiagonal.1 h), mul_smul,
      Nat.cast_smul_eq_nsmul]
  rw [lhs, expAd_eq_sum hP, expAd_eq_sum hQ, sum_mul_sum, ← sum_product',
    ← sum_biUnion (fun m _ n _ hmn => ?_)]
  · symm
    refine sum_subset (fun ij h => ?_) fun ij _ hn => ?_
    · simp only [mem_product, mem_range] at h
      simp only [mem_biUnion, mem_range, mem_antidiagonal]
      exact ⟨ij.1 + ij.2, by omega, rfl⟩
    · simp only [mem_product, mem_range, not_and_or, not_lt] at hn
      rcases hn with h | h
      · simp [Module.End.pow_map_zero_of_le h hP]
      · simp [Module.End.pow_map_zero_of_le h hQ]
  · exact disjoint_left.2 fun ij h1 h2 => hmn <| by
      rw [mem_antidiagonal] at h1 h2
      omega

/-- `exp (ad x)` fixes what commutes with `x`. -/
lemma expAd_of_ad_eq_zero {x a : A} (h : adjoint k x a = 0) : expAd k x a = a := by
  rw [expAd_eq_sum (N := 1) (by simpa using h)]
  simp [invFact]

/-- `exp (-ad x)` is a left inverse of `exp (ad x)`. -/
lemma expAd_neg_expAd {x a : A} (h : a ∈ adNilSubalgebra k x) :
    expAd k (-x) (expAd k x a) = a := by
  obtain ⟨N, hN⟩ := h
  set f : Module.End k A := adjoint k x with hf
  have hneg : (adjoint k (-x) ^ N) (expAd k x a) = 0 := by
    rw [ad_neg_pow, expAd_eq_sum hN, map_sum, sum_eq_zero, smul_zero]
    intro n _
    rw [map_smul, ← Module.End.mul_apply, ← pow_add,
      Module.End.pow_map_zero_of_le (by omega) hN, smul_zero]
  rw [expAd_eq_sum hneg, expAd_eq_sum hN]
  set F : ℕ × ℕ → A := fun ij => (invFact k ij.1 * invFact k ij.2 * (-1) ^ ij.1) •
    (f ^ (ij.1 + ij.2)) a with hF
  trans ∑ n ∈ range (N + N), ∑ ij ∈ antidiagonal n, F ij
  · trans ∑ ij ∈ range N ×ˢ range N, F ij
    · rw [sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [ad_neg_pow, map_sum, smul_sum, smul_sum]
      refine sum_congr rfl fun q _ => ?_
      rw [map_smul, smul_smul, smul_smul]
      simp only [F, hf, pow_add, Module.End.mul_apply]
      congr 1
      ring
    · rw [← sum_biUnion (fun m _ n _ hmn => ?_)]
      · refine sum_subset (fun ij h => ?_) fun ij _ hn => ?_
        · simp only [mem_product, mem_range] at h
          simp only [mem_biUnion, mem_range, mem_antidiagonal]
          exact ⟨ij.1 + ij.2, by omega, rfl⟩
        · simp only [mem_product, mem_range, not_and_or, not_lt] at hn
          simp only [hF]
          rw [Module.End.pow_map_zero_of_le (show N ≤ ij.1 + ij.2 by omega) hN, smul_zero]
      · exact disjoint_left.2 fun ij h1 h2 => hmn <| by
          rw [mem_antidiagonal] at h1 h2
          omega
  · have key : ∀ n, ∑ ij ∈ antidiagonal n, F ij =
        (invFact k n * ((-1 : k) + 1) ^ n) • (f ^ n) a := fun n => by
      rw [(Commute.all _ _).add_pow' n, mul_sum, sum_smul]
      refine sum_congr rfl fun ij h => ?_
      rw [mem_antidiagonal] at h
      simp only [F]
      rw [← invFact_mul_choose h, h, nsmul_eq_mul, one_pow, mul_one, mul_assoc]
    rcases N with _ | N
    · simpa using hN.symm
    · rw [sum_congr rfl fun n _ => key n, show N + 1 + (N + 1) = N + 1 + N + 1 by omega,
        sum_range_succ', sum_eq_zero fun n _ => by simp,
        zero_add]
      simp [invFact]

/-- The automorphism `exp (ad x)` of an algebra on which `ad x` is locally nilpotent. -/
def expAdEquiv (x : A) (h : adNilSubalgebra k x = ⊤) : A ≃ₐ[k] A :=
  have h' : ∀ a, a ∈ adNilSubalgebra k x := fun a => h.symm ▸ Algebra.mem_top
  have hn : ∀ a, a ∈ adNilSubalgebra k (-x) := fun a =>
    (h' a).imp fun n hn => by rw [ad_neg_pow, hn, smul_zero]
  { toFun := expAd k x
    invFun := expAd k (-x)
    left_inv := fun a => expAd_neg_expAd (h' a)
    right_inv := fun a => by simpa using expAd_neg_expAd (hn a)
    map_mul' := fun a b => expAd_mul (h' a) (h' b)
    map_add' := fun a b => by
      obtain ⟨m, hm⟩ := h' a
      obtain ⟨n, hn⟩ := h' b
      have hm' := Module.End.pow_map_zero_of_le (Nat.le_add_right m n) hm
      have hn' := Module.End.pow_map_zero_of_le (Nat.le_add_left n m) hn
      rw [expAd_eq_sum (N := m + n) (by rw [map_add, hm', hn', add_zero]), expAd_eq_sum hm',
        expAd_eq_sum hn', ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [map_add, smul_add]
    commutes' := fun r => expAd_of_ad_eq_zero (by
      simp [adjoint_apply, Algebra.commutes]) }

/-- The value of the automorphism is the series. -/
@[simp] lemma expAdEquiv_apply (x : A) (h : adNilSubalgebra k x = ⊤) (a : A) :
    expAdEquiv x h a = expAd k x a := rfl

/-- On a string `(ad x) (w (n + 1)) = (r - n) • w n` the exponential of `-ad x` carries the top
vector to the alternating sum. -/
lemma expAd_string {x : A} {r : ℕ} {w : ℕ → A}
    (h : ∀ n < r, adjoint k x (w (n + 1)) = ((r - n : ℕ) : k) • w n)
    (h0 : adjoint k x (w 0) = 0) :
    expAd k x (w r) = ∑ n ∈ range (r + 1), w n := by
  have key : ∀ p ≤ r, (adjoint k x ^ p) (w r) = (p.factorial : k) • w (r - p) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      intro hp
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 + p := ⟨r - p - 1, by omega⟩
      rw [pow_succ', Module.End.mul_apply, ih (by omega), map_smul,
        show m + 1 + p - p = m + 1 by omega, h m (by omega), smul_smul,
        show m + 1 + p - m = p + 1 by omega, show m + 1 + p - (p + 1) = m by omega,
        ← Nat.cast_mul, mul_comm, Nat.factorial_succ]
  have hN : (adjoint k x ^ (r + 1)) (w r) = 0 := by
    rw [pow_succ', Module.End.mul_apply, key r le_rfl, map_smul, Nat.sub_self, h0, smul_zero]
  rw [expAd_eq_sum hN, ← sum_range_reflect]
  refine sum_congr rfl fun p hp => ?_
  rw [mem_range] at hp
  rw [key _ (by omega), smul_smul, ← map_natCast (algebraMap ℚ k), invFact, ← map_mul,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero _), map_one, one_smul,
    show r + 1 - 1 - p = r - p by omega, show r - (r - p) = p by omega]

end Canon.ExpAdjoint

end

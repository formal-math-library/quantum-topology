/-
The exponential of a locally nilpotent derivation.
-/
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The exponential of a locally nilpotent derivation

Over a field of characteristic zero the exponential series of a locally nilpotent derivation
of an algebra is an algebra automorphism.

The algebra need not be commutative, and the derivation is given as a linear endomorphism `D`
with `D (x * y) = D x * y + x * D y`; it is locally nilpotent when every element is killed by
some power of `D`.

* `QuantumGroup.Classical.pow_apply_mul`: the general Leibniz rule for `D ^ n (x * y)`;
* `QuantumGroup.Classical.exists_algHom_exp`: `x ↦ ∑ₙ Dⁿ x / n!` is an algebra endomorphism;
* `QuantumGroup.Classical.exists_algEquiv_exp`: it is an automorphism, with inverse the
  exponential series of `-D`.
-/

namespace QuantumGroup

namespace Classical

open Finset

section Sums

/-- A double sum over a square, whose terms vanish from the last antidiagonal of the square on,
is the sum over the earlier antidiagonals. -/
theorem sum_range_sum_range_eq_sum_antidiagonal {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M)
    (N : ℕ) (hF : ∀ m n, N ≤ m + n → F m n = 0) :
    ∑ m ∈ range N, ∑ n ∈ range N, F m n = ∑ s ∈ range N, ∑ p ∈ antidiagonal s, F p.1 p.2 := by
  rw [← sum_product', ← sum_filter_of_ne (p := fun p : ℕ × ℕ => p.1 + p.2 < N)
    (fun p _ hp => not_le.mp fun hle => hp (hF p.1 p.2 hle)),
    ← sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2) (t := range N)
      (fun p hp => mem_range.mpr (mem_filter.mp hp).2)]
  refine sum_congr rfl fun s hs => sum_congr ?_ fun _ _ => rfl
  ext ⟨m, n⟩
  have := mem_range.mp hs
  simp only [mem_filter, mem_product, mem_range, mem_antidiagonal]
  omega

/-- In a field of characteristic zero, `(i + j choose i) / (i + j)! = 1 / (i! j!)`. -/
theorem inv_factorial_mul_choose (K : Type*) [Field K] [CharZero K] (i j : ℕ) :
    ((i + j).factorial : K)⁻¹ * ((i + j).choose i : K) =
      (i.factorial : K)⁻¹ * (j.factorial : K)⁻¹ := by
  have h : ((i + j).choose i : K) * j.factorial * i.factorial = (i + j).factorial := by
    have h0 := Nat.add_choose_mul_factorial_mul_factorial j i
    rw [add_comm j i] at h0
    exact_mod_cast h0
  have hi : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hj : (j.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hij : ((i + j).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (i + j).factorial_ne_zero
  rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hij, ← h]
  field_simp

end Sums

section Powers

variable {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]

/-- If a power of an endomorphism kills `x`, then so does every higher power. -/
theorem pow_apply_eq_zero_of_le (D : Module.End k B) {x : B} {N n : ℕ} (h : (D ^ N) x = 0)
    (hn : N ≤ n) : (D ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm, pow_add, Module.End.mul_apply, h, map_zero]

/-- A sum of multiples of the `Dⁿ x` over `n < M` may be cut at any `N ≤ M` such that `D ^ N`
kills `x`. -/
theorem sum_range_smul_pow_apply_eq (D : Module.End k B) (c : ℕ → k) {x : B} {N M : ℕ}
    (h : (D ^ N) x = 0) (hNM : N ≤ M) :
    ∑ n ∈ range M, c n • (D ^ n) x = ∑ n ∈ range N, c n • (D ^ n) x := by
  refine (sum_subset (range_mono hNM) fun n _ hn => ?_).symm
  rw [pow_apply_eq_zero_of_le D h (not_lt.mp fun hlt => hn (mem_range.mpr hlt)), smul_zero]

/-- The general Leibniz rule for the powers of a derivation of a ring that need not be
commutative. -/
theorem pow_apply_mul (D : Module.End k B) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (n : ℕ)
    (x y : B) :
    (D ^ n) (x * y) = ∑ p ∈ antidiagonal n, n.choose p.1 • ((D ^ p.1) x * (D ^ p.2) y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := B) (fun i j => (D ^ i) x * (D ^ j) y) n]
    simp only [pow_succ', Module.End.mul_apply, ih, map_sum, map_nsmul, hD, smul_add,
      sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]

end Powers

section Exp

variable {k : Type*} [Field k] [CharZero k] {B : Type*} [Ring B] [Algebra k B]

/-- The Leibniz rule for the divided powers `Dⁿ / n!` of a derivation. -/
theorem inv_factorial_smul_pow_apply_mul (D : Module.End k B)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) (n : ℕ) (x y : B) :
    (n.factorial : k)⁻¹ • (D ^ n) (x * y) = ∑ p ∈ antidiagonal n,
      ((p.1.factorial : k)⁻¹ • (D ^ p.1) x) * ((p.2.factorial : k)⁻¹ • (D ^ p.2) y) := by
  rw [pow_apply_mul D hD, smul_sum]
  refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
  obtain rfl : i + j = n := mem_antidiagonal.1 hij
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_factorial_mul_choose]

/-- The exponential series of a locally nilpotent derivation of an algebra over a field of
characteristic zero is an algebra endomorphism. -/
theorem exists_algHom_exp (D : Module.End k B) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hnil : ∀ x, ∃ n, (D ^ n) x = 0) :
    ∃ φ : B →ₐ[k] B,
      ∀ x N, (D ^ N) x = 0 → φ x = ∑ n ∈ range N, (n.factorial : k)⁻¹ • (D ^ n) x := by
  classical
  set f : B → B := fun x => ∑ n ∈ range (Nat.find (hnil x)), (n.factorial : k)⁻¹ • (D ^ n) x
  have key : ∀ x N, (D ^ N) x = 0 →
      f x = ∑ n ∈ range N, (n.factorial : k)⁻¹ • (D ^ n) x := fun x N h =>
    (sum_range_smul_pow_apply_eq D _ (Nat.find_spec (hnil x)) (Nat.find_min' (hnil x) h)).symm
  have hD1 : D 1 = 0 := by
    have h := hD 1 1
    simp only [mul_one, one_mul] at h
    exact left_eq_add.mp h
  have hone : f 1 = 1 := by
    rw [key 1 1 (by rw [pow_one, hD1])]
    simp
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨N₁, h₁⟩ := hnil x
    obtain ⟨N₂, h₂⟩ := hnil y
    have hx := pow_apply_eq_zero_of_le D h₁ (le_max_left N₁ N₂)
    have hy := pow_apply_eq_zero_of_le D h₂ (le_max_right N₁ N₂)
    rw [key x _ hx, key y _ hy, key (x + y) (max N₁ N₂) (by rw [map_add, hx, hy, add_zero]),
      ← sum_add_distrib]
    simp only [map_add, smul_add]
  have hsmul : ∀ (c : k) x, f (c • x) = c • f x := by
    intro c x
    obtain ⟨N, h⟩ := hnil x
    rw [key x N h, key (c • x) N (by rw [map_smul, h, smul_zero]), smul_sum]
    exact sum_congr rfl fun n _ => by rw [map_smul, smul_comm]
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    obtain ⟨N₁, h₁⟩ := hnil x
    obtain ⟨N₂, h₂⟩ := hnil y
    have hx := pow_apply_eq_zero_of_le D h₁ (Nat.le_add_right N₁ N₂)
    have hy := pow_apply_eq_zero_of_le D h₂ (Nat.le_add_left N₂ N₁)
    have hzero : ∀ m n, N₁ + N₂ ≤ m + n → (D ^ m) x * (D ^ n) y = 0 := by
      intro m n hmn
      rcases le_or_gt N₁ m with hm | hm
      · rw [pow_apply_eq_zero_of_le D h₁ hm, zero_mul]
      · rw [pow_apply_eq_zero_of_le D h₂ (by omega), mul_zero]
    have hxy : (D ^ (N₁ + N₂)) (x * y) = 0 := by
      rw [pow_apply_mul D hD]
      exact sum_eq_zero fun p hp => by
        rw [hzero p.1 p.2 (mem_antidiagonal.1 hp).ge, smul_zero]
    rw [key x _ hx, key y _ hy, key (x * y) _ hxy, sum_mul_sum,
      sum_range_sum_range_eq_sum_antidiagonal _ _ fun m n hmn => by
        rw [smul_mul_smul_comm, hzero m n hmn, smul_zero]]
    exact sum_congr rfl fun s _ => inv_factorial_smul_pow_apply_mul D hD s x y
  exact ⟨AlgHom.ofLinearMap ⟨⟨f, hadd⟩, hsmul⟩ hone hmul, key⟩

/-- Two exponential series of a locally nilpotent endomorphism with opposite parameters compose
to the identity. -/
theorem exp_apply_exp_apply_of_add_eq_zero (D : Module.End k B) (hnil : ∀ x, ∃ n, (D ^ n) x = 0)
    {a b : k} (hab : a + b = 0) (φ ψ : B →ₗ[k] B)
    (hφ : ∀ x N, (D ^ N) x = 0 →
      φ x = ∑ n ∈ range N, (a ^ n * (n.factorial : k)⁻¹) • (D ^ n) x)
    (hψ : ∀ x N, (D ^ N) x = 0 →
      ψ x = ∑ n ∈ range N, (b ^ n * (n.factorial : k)⁻¹) • (D ^ n) x) (x : B) :
    ψ (φ x) = x := by
  obtain ⟨N, h⟩ := hnil x
  have hn : ∀ n, (D ^ N) ((D ^ n) x) = 0 := fun n => by
    rw [← Module.End.mul_apply, ← pow_add, add_comm, pow_add, Module.End.mul_apply, h, map_zero]
  rw [hφ x N h, map_sum]
  simp only [map_smul, hψ _ N (hn _), smul_sum, smul_smul, ← Module.End.mul_apply, ← pow_add]
  rw [sum_range_sum_range_eq_sum_antidiagonal (fun n m =>
    (a ^ n * (n.factorial : k)⁻¹ * (b ^ m * (m.factorial : k)⁻¹)) • (D ^ (m + n)) x) N
    fun n m hnm => by rw [pow_apply_eq_zero_of_le D h (by omega), smul_zero]]
  have hs : ∀ s ∈ range N, ∑ p ∈ antidiagonal s,
      (a ^ p.1 * (p.1.factorial : k)⁻¹ * (b ^ p.2 * (p.2.factorial : k)⁻¹)) •
        (D ^ (p.2 + p.1)) x = ((a + b) ^ s * (s.factorial : k)⁻¹) • (D ^ s) x := by
    intro s _
    rw [(Commute.all a b).add_pow', sum_mul, sum_smul]
    refine sum_congr rfl fun ⟨i, j⟩ hij => ?_
    obtain rfl : i + j = s := mem_antidiagonal.1 hij
    rw [add_comm j i]
    congr 1
    dsimp only
    rw [nsmul_eq_mul]
    calc a ^ i * (i.factorial : k)⁻¹ * (b ^ j * (j.factorial : k)⁻¹)
        = a ^ i * b ^ j * ((i.factorial : k)⁻¹ * (j.factorial : k)⁻¹) := by ring
      _ = ((i + j).choose i : k) * (a ^ i * b ^ j) * ((i + j).factorial : k)⁻¹ := by
        rw [← inv_factorial_mul_choose k i j]
        ring
  rw [sum_congr rfl hs, hab]
  cases N with
  | zero => simpa using h.symm
  | succ N =>
    rw [sum_eq_single 0 (fun s _ hs0 => by rw [zero_pow hs0, zero_mul, zero_smul])
      (fun h0 => absurd (mem_range.mpr N.succ_pos) h0)]
    simp

/-- The exponential of a locally nilpotent derivation `D` of an algebra over a field of
characteristic zero is an algebra automorphism: `x ↦ ∑ₙ Dⁿ x / n!`, with inverse
`x ↦ ∑ₙ (-1)ⁿ Dⁿ x / n!`. -/
theorem exists_algEquiv_exp (D : Module.End k B) (hD : ∀ x y, D (x * y) = D x * y + x * D y)
    (hnil : ∀ x, ∃ n, (D ^ n) x = 0) :
    ∃ φ : B ≃ₐ[k] B,
      (∀ x N, (D ^ N) x = 0 → φ x = ∑ n ∈ range N, (n.factorial : k)⁻¹ • (D ^ n) x) ∧
      (∀ x N, (D ^ N) x = 0 →
        φ.symm x = ∑ n ∈ range N, ((-1 : k) ^ n * (n.factorial : k)⁻¹) • (D ^ n) x) := by
  have hD' : ∀ x y, (-D) (x * y) = (-D) x * y + x * (-D) y := fun x y => by
    simp only [LinearMap.neg_apply, hD, neg_add, neg_mul, mul_neg]
  have hpow : ∀ n x, ((-D) ^ n) x = (-1 : k) ^ n • (D ^ n) x := fun n x => by
    rw [← neg_one_smul k D, smul_pow, LinearMap.smul_apply]
  have hnil' : ∀ x, ∃ n, ((-D) ^ n) x = 0 := fun x => by
    obtain ⟨n, hn⟩ := hnil x
    exact ⟨n, by rw [hpow, hn, smul_zero]⟩
  obtain ⟨φ, hφ⟩ := exists_algHom_exp D hD hnil
  obtain ⟨ψ, hψ⟩ := exists_algHom_exp (-D) hD' hnil'
  have hφ' : ∀ x N, (D ^ N) x = 0 →
      φ x = ∑ n ∈ range N, ((1 : k) ^ n * (n.factorial : k)⁻¹) • (D ^ n) x := fun x N h => by
    simpa only [one_pow, one_mul] using hφ x N h
  have hψ' : ∀ x N, (D ^ N) x = 0 →
      ψ x = ∑ n ∈ range N, ((-1 : k) ^ n * (n.factorial : k)⁻¹) • (D ^ n) x := fun x N h => by
    rw [hψ x N (by rw [hpow, h, smul_zero])]
    exact sum_congr rfl fun n _ => by rw [hpow, smul_smul, mul_comm]
  have h₁ : ∀ x, ψ (φ x) = x :=
    exp_apply_exp_apply_of_add_eq_zero D hnil (add_neg_cancel 1) φ.toLinearMap ψ.toLinearMap
      hφ' hψ'
  have h₂ : ∀ x, φ (ψ x) = x :=
    exp_apply_exp_apply_of_add_eq_zero D hnil (neg_add_cancel 1) ψ.toLinearMap φ.toLinearMap
      hψ' hφ'
  exact ⟨AlgEquiv.ofAlgHom φ ψ (AlgHom.ext h₂) (AlgHom.ext h₁), hφ, hψ'⟩

end Exp

end Classical

end QuantumGroup

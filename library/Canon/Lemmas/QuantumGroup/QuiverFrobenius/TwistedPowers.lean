/-
Powers of elements that exchange with others up to scalars and lower terms.
-/
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Powers at a root of unity

If `u * d = α • (d * u) + e` and the remainder exchanges with `u` by another root of unity, then
`u ^ ℓ` commutes with `d`. If moreover `d * u = q • (u * d) + e`, with `e` exchanging with `u`
and `d` by `q` and `q⁻¹`, then `(e + (q - q⁻¹) • (u * d)) ^ ℓ` has only its two extreme terms.

Route: the source reads centrality off the commutation formulas; here the powers are computed
term by term.

* `QuantumGroup.QuiverFrobenius.commute_pow_of_two`, `commute_pow_of_three`: centrality.
* `QuantumGroup.QuiverFrobenius.pow_add_smul_mul`: the telescoping identity.
-/

open Finset
open scoped IsMulCommutative

namespace QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {B : Type*} [Ring B] [Algebra k B] {u d e f : B} {α β γ : k}

theorem pow_mul_of_one (h : u * d = α • (d * u)) (n : ℕ) :
    u ^ n * d = α ^ n • (d * u ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ u, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul,
      mul_assoc, ← pow_succ u, ← pow_succ' α]

theorem commute_pow_of_one {ℓ : ℕ} (hα : α ^ ℓ = 1) (h : u * d = α • (d * u)) :
    Commute (u ^ ℓ) d := by
  rw [commute_iff_eq, pow_mul_of_one h, hα, one_smul]

theorem pow_mul_of_two (hαβ : α ≠ β) (h1 : u * d = α • (d * u) + e)
    (h2 : u * e = β • (e * u)) (n : ℕ) :
    u ^ (n + 1) * d = α ^ (n + 1) • (d * u ^ (n + 1)) +
      ((α ^ (n + 1) - β ^ (n + 1)) / (α - β)) • (e * u ^ n) := by
  have hne := sub_ne_zero.2 hαβ
  induction n with
  | zero => simp [div_self hne, h1]
  | succ n ih =>
    rw [pow_succ' u (n + 1), mul_assoc, ih]
    simp only [mul_add, mul_smul_comm, ← mul_assoc, h1, h2, add_mul, smul_mul_assoc]
    simp only [mul_assoc, ← pow_succ']
    match_scalars <;> field_simp <;> ring

theorem commute_pow_of_two {ℓ : ℕ} (hℓ : 0 < ℓ) (hαβ : α ≠ β) (hα : α ^ ℓ = 1) (hβ : β ^ ℓ = 1)
    (h1 : u * d = α • (d * u) + e) (h2 : u * e = β • (e * u)) : Commute (u ^ ℓ) d := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
  rw [commute_iff_eq, pow_mul_of_two hαβ h1 h2, hα, hβ]
  simp

theorem pow_mul_of_three (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (h1 : u * d = α • (d * u) + e) (h2 : u * e = β • (e * u) + f) (h3 : u * f = γ • (f * u))
    (n : ℕ) :
    u ^ (n + 2) * d = α ^ (n + 2) • (d * u ^ (n + 2)) +
      ((α ^ (n + 2) - β ^ (n + 2)) / (α - β)) • (e * u ^ (n + 1)) +
      (((α ^ (n + 2) - γ ^ (n + 2)) / (α - γ) - (β ^ (n + 2) - γ ^ (n + 2)) / (β - γ)) /
        (α - β)) • (f * u ^ n) := by
  have h1' := sub_ne_zero.2 hαβ
  have h2' := sub_ne_zero.2 hαγ
  have h3' := sub_ne_zero.2 hβγ
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_zero, pow_one, mul_one, pow_two u, mul_assoc, h1, mul_add,
      mul_smul_comm]
    simp only [← mul_assoc, h1, h2, add_mul, smul_mul_assoc]
    match_scalars <;> field_simp <;> ring
  | succ n ih =>
    rw [pow_succ' u (n + 2), mul_assoc, ih]
    simp only [mul_add, mul_smul_comm, ← mul_assoc, h1, h2, h3, add_mul, smul_mul_assoc]
    simp only [mul_assoc, ← pow_succ']
    match_scalars <;> field_simp <;> ring

theorem commute_pow_of_three {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα : α ^ ℓ = 1) (hβ : β ^ ℓ = 1) (hγ : γ ^ ℓ = 1) (h1 : u * d = α • (d * u) + e)
    (h2 : u * e = β • (e * u) + f) (h3 : u * f = γ • (f * u)) : Commute (u ^ ℓ) d := by
  obtain ⟨n, rfl⟩ : ∃ n, ℓ = n + 2 := ⟨ℓ - 2, by omega⟩
  rw [commute_iff_eq, pow_mul_of_three hαβ hαγ hβγ h1 h2 h3, hα, hβ, hγ]
  simp

/-- In a commutative algebra, `∏ (s - ζ ^ m t) = s ^ n - t ^ n`. -/
theorem prod_sub_smul {A : Type*} [CommRing A] [Algebra k A] {ζ : k} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (s t : A) :
    ∏ m ∈ range n, (s - ζ ^ m • t) = s ^ n - t ^ n := by
  have h := X_pow_sub_C_eq_prod (hζ.map_of_injective (Polynomial.C_injective (R := k))) hn
    (α := (Polynomial.X : Polynomial k)) (a := Polynomial.X ^ n) rfl
  have h' := congrArg (Polynomial.eval₂ ((Polynomial.aeval t).toRingHom) s) h
  rw [Polynomial.eval₂_finsetProd] at h'
  simpa [← map_pow, Algebra.smul_def, Polynomial.aeval_X_pow] using h'.symm

/-- The telescoping identity: only the two extreme terms of the `ℓ`-th power survive. -/
theorem pow_add_smul_mul (q : kˣ) {ℓ : ℕ} (hℓ : Odd ℓ) (hq : IsPrimitiveRoot (q : k) ℓ)
    (hdu : d * u = (q : k) • (u * d) + e) (hue : u * e = (q : k) • (e * u))
    (hde : d * e = (↑q⁻¹ : k) • (e * d)) :
    (e + ((q : k) - ↑q⁻¹) • (u * d)) ^ ℓ =
      e ^ ℓ + ((q : k) - ↑q⁻¹) ^ ℓ • (u ^ ℓ * d ^ ℓ) := by
  set c : k := (q : k) - ↑q⁻¹
  set S := e + c • (u * d) with hS
  have hpe : u * d * e = e * (u * d) := by
    rw [mul_assoc, hde, mul_smul_comm, ← mul_assoc, hue, smul_mul_assoc, smul_smul, Units.inv_mul,
      one_smul, mul_assoc]
  have hSe : ∀ x ∈ ({S, e} : Set B), ∀ y ∈ ({S, e} : Set B), x * y = y * x := by
    have : S * e = e * S := by simp [hS, add_mul, mul_add, hpe]
    simp [this]
  have hup : (u * d) * u = (q : k) • (u * (u * d)) + (q : k) • (e * u) := by
    rw [mul_assoc, hdu, mul_add, mul_smul_comm, hue]
  have huS : u * S = (↑q⁻¹ : k) • (S * u) := by
    have hc : (↑q⁻¹ : k) * (q : k) = 1 := q.inv_mul
    simp only [hS, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hue, hup]
    match_scalars <;> grind
  have := Algebra.isMulCommutative_adjoin k hSe
  let s : Algebra.adjoin k ({S, e} : Set B) := ⟨S, Algebra.subset_adjoin (by simp)⟩
  let t : Algebra.adjoin k ({S, e} : Set B) := ⟨e, Algebra.subset_adjoin (by simp)⟩
  have key : ∀ n, c ^ n • (u ^ n * d ^ n) = (↑q⁻¹ : k) ^ (∑ m ∈ range n, m) •
      ((∏ m ∈ range n, (s - ((q : k) ^ 2) ^ m • t) : Algebra.adjoin k ({S, e} : Set B)) : B) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : u ^ n * (c • (u * d)) =
          (↑q⁻¹ : k) ^ n • ((S - ((q : k) ^ 2) ^ n • e) * u ^ n) := by
        rw [show c • (u * d) = S - e by simp [hS], mul_sub, pow_mul_of_one huS, pow_mul_of_one hue,
          sub_mul, smul_mul_assoc, smul_sub, smul_smul, ← pow_mul, two_mul, pow_add, ← mul_assoc,
          ← mul_pow, Units.inv_mul, one_pow, one_mul]
      calc c ^ (n + 1) • (u ^ (n + 1) * d ^ (n + 1))
          = c ^ n • ((u ^ n * (c • (u * d))) * d ^ n) := by
            simp only [pow_succ u, pow_succ' d, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc,
              pow_succ c]
        _ = (↑q⁻¹ : k) ^ n •
            ((S - ((q : k) ^ 2) ^ n • e) * (c ^ n • (u ^ n * d ^ n))) := by
            rw [hn, smul_mul_assoc, mul_assoc, mul_smul_comm, smul_comm]
        _ = _ := by
            rw [ih, mul_smul_comm, smul_smul, sum_range_succ, prod_range_succ,
              mul_comm (∏ _ ∈ _, _),
              Subalgebra.coe_mul, ← pow_add, add_comm]
            rfl
  have h := key ℓ
  rw [prod_sub_smul (hq.pow_of_coprime 2 (Nat.coprime_two_left.2 hℓ)) hℓ.pos] at h
  obtain ⟨m, hm⟩ := hℓ
  have hsum : ∑ i ∈ range ℓ, i = m * ℓ := by
    rw [sum_range_id, hm, Nat.add_sub_cancel, mul_comm (2 * m + 1), mul_assoc, mul_comm 2,
      Nat.mul_div_cancel _ (by norm_num)]
  rw [hsum, mul_comm m, pow_mul, Units.val_inv_eq_inv_val, inv_pow, hq.pow_eq_one, inv_one,
    one_pow, one_smul] at h
  rw [h]
  simp [s, t]

end QuantumGroup.QuiverFrobenius

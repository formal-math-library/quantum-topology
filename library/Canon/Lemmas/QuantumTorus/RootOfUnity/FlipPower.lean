/-
Powers of the images of a diagonal exchange at a root of unity of odd order.
-/
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Powers of flip products at a root of unity

Let `X` and `U` be elements of an algebra with `X U = q ^ (2 s) U X`. The diagonal exchange of
quantum Teichmüller theory sends a generator to a product `B X`, where
`B = (1 + q U) (1 + q ^ 3 U) ⋯ (1 + q ^ (2 s - 1) U)`, or to `B⁻¹ X`. When `q ^ 2` is a primitive
`N`-th root of unity, `N` is odd and `q ^ N = 1`, the `N`-th power of `B X` is
`(1 + U ^ N) ^ s X ^ N` and that of `B⁻¹ X` is its analogue with `(1 + U ^ N) ^ (-s)`: the
`N`-th powers transform by the coordinate change at `q = 1`.

The exponent `s` is arbitrary: for a given `n` the power `(B X) ^ n` is the product of the first
`s n` factors `1 + q ^ (2 i + 1) U` times `X ^ n`.

## Main results

* `Skein.QuantumTorus.flipProduct_mul_pow_card`: the power of `B X`.
* `Skein.QuantumTorus.inverse_flipProduct_mul_pow_card`: the power of `B⁻¹ X`.
* `Skein.QuantumTorus.isUnit_one_add_pow_smul`: invertibility of the factors.
-/

open Polynomial

namespace Skein

namespace QuantumTorus

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A]

/-- The value at `U` of a product of linear polynomials is the ordered product of their values. -/
theorem aeval_prod_one_add_C_mul_X (a : ℕ → k) (U : A) (n : ℕ) :
    aeval U (∏ i ∈ Finset.range n, (1 + C (a i) * X : k[X])) =
      ((List.range n).map fun i => 1 + a i • U).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, map_mul, ih, List.range_succ, List.map_append, List.prod_append]
    simp [Algebra.smul_def]

/-- An element moves past an ordered product of linear factors in `U` by rescaling `U`. -/
theorem mul_prod_one_add_smul {U X : A} {c : k} (h : X * U = c • (U * X)) (a : ℕ → k) (n : ℕ) :
    X * ((List.range n).map fun i => 1 + a i • U).prod =
      ((List.range n).map fun i => 1 + (a i * c) • U).prod * X := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.range_succ, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← mul_assoc, ih, mul_assoc, mul_assoc, mul_add, mul_one, mul_smul_comm, h, smul_smul,
      add_mul, one_mul, smul_mul_assoc]

/-- Splitting off the first factors of an ordered product over a range. -/
theorem prod_map_range_add {M : Type*} [Monoid M] (f : ℕ → M) (m n : ℕ) :
    ((List.range (m + n)).map f).prod =
      ((List.range m).map f).prod * ((List.range n).map fun i => f (m + i)).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, List.range_succ, List.map_append, List.prod_append, ih, List.range_succ,
      List.map_append, List.prod_append, mul_assoc]
    simp

variable {q : k}

/-- Moving `X` past the first `n` factors raises their indices by `s`. -/
theorem mul_flipProduct {U X : A} {s : ℕ} (h : X * U = q ^ (2 * s) • (U * X)) (n : ℕ) :
    X * ((List.range n).map fun i => 1 + q ^ (2 * i + 1) • U).prod =
      ((List.range n).map fun i => 1 + q ^ (2 * (s + i) + 1) • U).prod * X := by
  rw [mul_prod_one_add_smul h]
  simp only [← pow_add]
  congr! 6
  ring

/-- The `n`-th power of `B X` is the product of the first `s n` factors times `X ^ n`. -/
theorem flipProduct_mul_pow {U X : A} {s : ℕ} (h : X * U = q ^ (2 * s) • (U * X)) (n : ℕ) :
    (((List.range s).map fun i => 1 + q ^ (2 * i + 1) • U).prod * X) ^ n =
      ((List.range (s * n)).map fun i => 1 + q ^ (2 * i + 1) • U).prod * X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, show s * (n + 1) = s + s * n by ring, prod_map_range_add,
      mul_assoc, ← mul_assoc X, mul_flipProduct h, pow_succ' X n]
    simp only [mul_assoc]

/-- The `n`-th power of `B⁻¹ X`, for a two-sided inverse `P` of `B`, times the product of the
first `s n` factors is `X ^ n`. -/
theorem flipProduct_mul_inverse_mul_pow {U X P : A} {s : ℕ}
    (h : X * U = q ^ (2 * s) • (U * X))
    (hP : ((List.range s).map fun i => 1 + q ^ (2 * i + 1) • U).prod * P = 1) (n : ℕ) :
    ((List.range (s * n)).map fun i => 1 + q ^ (2 * i + 1) • U).prod * (P * X) ^ n = X ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcomm : Commute ((List.range s).map fun i => 1 + q ^ (2 * i + 1) • U).prod
        ((List.range (s * n)).map fun i => 1 + q ^ (2 * (s + i) + 1) • U).prod := by
      rw [← aeval_prod_one_add_C_mul_X, ← aeval_prod_one_add_C_mul_X]
      exact (Commute.all _ _).map (aeval U)
    rw [show s * (n + 1) = s + s * n by ring, prod_map_range_add, hcomm.eq, pow_succ' (P * X) n,
      mul_assoc, ← mul_assoc _ (P * X), ← mul_assoc _ P, hP, one_mul, ← mul_assoc,
      ← mul_flipProduct h, mul_assoc, ih, pow_succ']

section Root

variable [IsDomain k] {N : ℕ}

/-- The product of `1 + c ζ ^ i X` over a period is `1 + c ^ N X ^ N`, for a primitive `N`-th root
of unity `ζ` with `N` odd. -/
theorem prod_one_add_C_root_mul_X {ζ : k} (hζ : IsPrimitiveRoot ζ N) (hN : Odd N) (c : k) :
    ∏ i ∈ Finset.range N, (1 + C (c * ζ ^ i) * X : k[X]) = 1 + C (c ^ N) * X ^ N := by
  have hζ' : IsPrimitiveRoot (C ζ) N := hζ.map_of_injective (C_injective (R := k))
  have hpos : 0 < N := hN.pos
  have : NeZero N := ⟨hpos.ne'⟩
  classical
  have himg : nthRootsFinset N (1 : k[X]) = (Finset.range N).image (fun i => C ζ ^ i) := by
    ext z
    rw [Finset.mem_image, mem_nthRootsFinset hpos]
    constructor
    · intro hz
      obtain ⟨i, hi, rfl⟩ := hζ'.eq_pow_of_pow_eq_one hz
      exact ⟨i, Finset.mem_range.2 hi, rfl⟩
    · rintro ⟨i, _, rfl⟩
      rw [← pow_mul, mul_comm, pow_mul, hζ'.pow_eq_one, one_pow]
  have h := hζ'.pow_add_pow_eq_prod_add_mul (1 : k[X]) (C c * X) hN
  rw [one_pow, mul_pow, ← C_pow, himg, Finset.prod_image] at h
  · rw [h]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [C_mul, C_pow]
    ring
  · exact fun i hi j hj hij => hζ'.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij

variable (hq : IsPrimitiveRoot (q ^ 2) N) (hqN : q ^ N = 1) (hN : Odd N)
include hq hqN hN

/-- A full period of flip factors multiplies to `1 + U ^ N`. -/
theorem flipProduct_card (U : A) :
    ((List.range N).map fun i => 1 + q ^ (2 * i + 1) • U).prod = 1 + U ^ N := by
  rw [← aeval_prod_one_add_C_mul_X (fun i => q ^ (2 * i + 1)) U N]
  have h := prod_one_add_C_root_mul_X hq hN q
  have hrw : ∀ i : ℕ, q ^ (2 * i + 1) = q * (q ^ 2) ^ i := fun i => by ring
  simp only [hrw]
  rw [h, hqN]
  simp

/-- A product over `s` periods of flip factors is `(1 + U ^ N) ^ s`. -/
theorem flipProduct_mul_card (U : A) (s : ℕ) :
    ((List.range (s * N)).map fun i => 1 + q ^ (2 * i + 1) • U).prod = (1 + U ^ N) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hper : ∀ i : ℕ, q ^ (2 * (N + i) + 1) = q ^ (2 * i + 1) := fun i => by
      rw [show 2 * (N + i) + 1 = N * 2 + (2 * i + 1) by ring, pow_add, pow_mul, hqN, one_pow,
        one_mul]
    rw [show (s + 1) * N = N + s * N by ring, prod_map_range_add, flipProduct_card hq hqN hN]
    simp only [hper]
    rw [ih, pow_succ']

/-- The `N`-th power of the image `B X` of a diagonal exchange is `(1 + U ^ N) ^ s X ^ N`. -/
theorem flipProduct_mul_pow_card {U X : A} {s : ℕ} (h : X * U = q ^ (2 * s) • (U * X)) :
    (((List.range s).map fun i => 1 + q ^ (2 * i + 1) • U).prod * X) ^ N =
      (1 + U ^ N) ^ s * X ^ N := by
  rw [flipProduct_mul_pow h, flipProduct_mul_card hq hqN hN]

/-- The `N`-th power of the image `B⁻¹ X` of a diagonal exchange, times `(1 + U ^ N) ^ s`, is
`X ^ N`. -/
theorem inverse_flipProduct_mul_pow_card {U X P : A} {s : ℕ}
    (h : X * U = q ^ (2 * s) • (U * X))
    (hP : ((List.range s).map fun i => 1 + q ^ (2 * i + 1) • U).prod * P = 1) :
    (1 + U ^ N) ^ s * (P * X) ^ N = X ^ N := by
  rw [← flipProduct_mul_card hq hqN hN, flipProduct_mul_inverse_mul_pow h hP]

/-- Every flip factor is invertible when `1 + U ^ N` is. -/
theorem isUnit_one_add_pow_smul {U : A} (hU : IsUnit (1 + U ^ N)) (j : ℕ) :
    IsUnit (1 + q ^ (2 * j + 1) • U) := by
  have hper : q ^ (2 * j + 1) = q ^ (2 * (j % N) + 1) := by
    conv_lhs => rw [← Nat.mod_add_div j N]
    rw [show 2 * (j % N + N * (j / N)) + 1 = N * (2 * (j / N)) + (2 * (j % N) + 1) by ring,
      pow_add, pow_mul, hqN, one_pow, one_mul]
  have hmem : j % N ∈ Finset.range N := Finset.mem_range.2 (Nat.mod_lt _ hN.pos)
  obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem
    (fun i => (1 + C (q ^ (2 * i + 1)) * X : k[X])) hmem
  have hval : aeval U (∏ i ∈ Finset.range N, (1 + C (q ^ (2 * i + 1)) * X : k[X])) =
      1 + U ^ N := by
    rw [aeval_prod_one_add_C_mul_X, flipProduct_card hq hqN hN]
  rw [hR, map_mul] at hval
  have hfac : aeval U (1 + C (q ^ (2 * (j % N) + 1)) * X : k[X]) =
      1 + q ^ (2 * (j % N) + 1) • U := by
    simp [Algebra.smul_def]
  rw [hper, ← hfac]
  rw [← hval] at hU
  exact (((Commute.all _ R).map (aeval U)).isUnit_mul_iff.1 hU).1

/-- Every product of flip factors is invertible when `1 + U ^ N` is. -/
theorem isUnit_flipProduct {U : A} (hU : IsUnit (1 + U ^ N)) (n : ℕ) :
    IsUnit ((List.range n).map fun i => 1 + q ^ (2 * i + 1) • U).prod :=
  List.prod_isUnit fun _ hm => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hm
    exact isUnit_one_add_pow_smul hq hqN hN hU j

end Root

end QuantumTorus

end Skein

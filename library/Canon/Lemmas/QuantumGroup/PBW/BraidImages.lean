/-
The values of Lusztig's braid operator on the generators of a quantized enveloping algebra
satisfy the relations other than the Serre relations.
-/
import Canon.Lemmas.QuantumGroup.PBW.Strings
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.SerreTwisted
import Canon.Lemmas.QuantumGroup.Reducibility.Commutation
import Canon.Lemmas.QuantumGroup.KBinomial
import Canon.Lemmas.RootSystem.ReducedWord
import Mathlib.Algebra.Ring.GeomSum

/-!
# The images of the generators under the braid operator `T_i`

Let `U` be the quantized enveloping algebra of a Cartan datum with torus part indexed by the
root lattice, over a field `k` and at a unit `q`.  For an index `i`, with `q_i = q ^ (d i)`,
this file defines the elements `Uq.braidE k q C i j` and `Uq.braidF k q C i j` of `U` that are
the values on `E_j` and `F_j` of Lusztig's braid operator `T_i`, and proves that together with
the elements `K_(s_i μ)` they satisfy the relations of `U` other than the quantum Serre
relations (`Uq.isPreRep_braid`), when `q` is not a root of unity.

* `Uq.stringE`, `Uq.stringF`: the strings of `E_j` under `E_i` and of `F_j` under `F_i`,
  instances of the generic strings of `Canon.Lemmas.QuantumGroup.PBW.Strings`
  (`Uq.isString_E`, `Uq.isString_F`); they stop after `-a_ij` steps by the quantum Serre
  relations (`Uq.stringE_succ_eq_zero`, `Uq.stringF_succ_eq_zero`).
* `neg_pow_mul_stringA`: the scalar of the commutator of the top elements of the two strings
  is a square of a quantum factorial, up to the sign and the power of `q_i` in `T_i`.
-/

namespace QuantumGroup

section Scalars

open Finset

variable {k : Type*} [Field k]

/-- The diagonal scalars of the string of `E_j` under `E_i`, in closed form. -/
theorem stringA_eq_aux (v : kˣ) (hv : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0) (cj : k) (r : ℕ) :
    ∀ m t : ℕ, m + t = r →
      (-(v : k)) ^ m * stringA (((v ^ (-(r : ℤ)) : kˣ) : k)) (((v ^ (2 : ℤ) : kˣ) : k))
          ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ cj m =
        cj * (((v⁻¹ : kˣ) : k) ^ t) ^ m *
          ∏ u ∈ range m, (qInt v ((u : ℤ) + 1) * qInt v ((r : ℤ) - u)) := by
  set x : k := (v : k) with hx
  set y : k := ((v⁻¹ : kˣ) : k) with hy
  have hxy : x * y = 1 := by rw [hx, hy, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hρ : ((v ^ (-(r : ℤ)) : kˣ) : k) = y ^ r := by
    rw [hy, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
  have hp : ((v ^ (2 : ℤ) : kˣ) : k) = x ^ 2 := by
    rw [hx, ← Units.val_pow_eq_pow_val]; rfl
  have hq : ∀ n : ℕ, (x - y) * qInt v (n : ℤ) = x ^ n - y ^ n := by
    intro n
    have h := sub_inv_mul_qInt v (n : ℤ)
    rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      at h
    exact h
  rw [hρ, hp]
  intro m
  induction m with
  | zero => intro t _; simp [stringA]
  | succ m ih =>
    intro t ht
    have ih' := ih (t + 1) (by omega)
    have hS := geom_sum_mul (x ^ 2) (m + 1)
    have hc : (x - y)⁻¹ * (x - y) = 1 := inv_mul_cancel₀ hv
    have h1 := hq (m + 1)
    have h2 := hq (t + 1)
    have e1 : ((r : ℤ) - (m : ℤ)) = ((t + 1 : ℕ) : ℤ) := by
      rw [← ht]; push_cast; ring
    have e2 : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [prod_range_succ, stringA, e1, e2]
    have hr : r = m + 1 + t := ht.symm
    subst hr
    have hxym : ∀ n : ℕ, x ^ n * y ^ n = 1 := fun n => by rw [← mul_pow, hxy, one_pow]
    have hm1 := hxym (m + 1)
    have hm := hxym m
    have ht1 := hxym (t + 1)
    generalize stringA (y ^ (m + 1 + t)) (x ^ 2) (x - y)⁻¹ cj m = A at ih' ⊢
    generalize ∏ u ∈ range m, qInt v ((u : ℤ) + 1) * qInt v (((m + 1 + t : ℕ) : ℤ) - u) = P
      at ih' ⊢
    generalize ∑ a ∈ range (m + 1), (x ^ 2) ^ a = S at hS ⊢
    generalize qInt v ((m + 1 : ℕ) : ℤ) = Q1 at h1 ⊢
    generalize qInt v ((t + 1 : ℕ) : ℤ) = Q2 at h2 ⊢
    generalize (x - y)⁻¹ = c at hc ih' ⊢
    have ha : x * S = x ^ (m + 1) * Q1 := by
      apply mul_right_cancel₀ hv
      linear_combination hS - S * hxy - x ^ (m + 1) * h1 + hm1
    have hb : 1 - y ^ (m + 1 + t) * (x ^ 2) ^ m * y ^ (m + 1 + t) =
        y ^ (t + 1) * ((x - y) * Q2) := by
      linear_combination (-(y ^ (t + 1))) * h2 - ht1 -
        y ^ (2 * t + 2) * (x ^ m * y ^ m + 1) * hm
    rw [hb]
    linear_combination (x * c * S * y ^ (t + 1) * (x - y) * Q2) * ih' +
      (cj * (y ^ (t + 1)) ^ m * P * c * y ^ (t + 1) * (x - y) * Q2) * ha +
      (cj * (y ^ (t + 1)) ^ (m + 1) * P * Q2 * x ^ (m + 1) * Q1) * hc +
      (cj * (y ^ t) ^ (m + 1) * P * Q1 * Q2) * hm1

/-- The diagonal scalar of the top elements of the strings of `E_j` and `F_j`: with the sign
and the power of `v` of the braid operator it is `cj` times the square of a quantum
factorial. -/
theorem neg_pow_mul_stringA (v : kˣ) (hv : (v : k) - ((v⁻¹ : kˣ) : k) ≠ 0) (cj : k) (r : ℕ) :
    (-(v : k)) ^ r * stringA (((v ^ (-(r : ℤ)) : kˣ) : k)) (((v ^ (2 : ℤ) : kˣ) : k))
        ((v : k) - ((v⁻¹ : kˣ) : k))⁻¹ cj r = cj * qFactorial v r ^ 2 := by
  rw [stringA_eq_aux v hv cj r r 0 (add_zero r), pow_zero, one_pow, mul_one, prod_mul_distrib,
    sq]
  congr 2
  rw [qFactorial, ← prod_range_reflect]
  refine prod_congr rfl fun u hu => ?_
  have hu' : u < r := mem_range.mp hu
  congr 1
  have : ((r - 1 - u : ℕ) : ℤ) = (r : ℤ) - 1 - u := by omega
  rw [this]; ring


end Scalars

namespace Uq

open Finsupp

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The pairing of the root lattice datum with a multiple of a simple root. -/
theorem rootLattice_pairing_single (i j : I) (n : ℤ) :
    (RootDatum.rootLattice C).pairing j (single i n) = n * ((C.d i : ℤ) * C.cartan i j) := by
  simp [RootDatum.rootLattice]

/-- The pairing of the root lattice datum with the `i`-th simple root is `d i` times the pairing
with the `i`-th simple coroot. -/
theorem rootLattice_pairing_eq (i : I) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i μ = (C.d i : ℤ) * C.simpleCoroot i μ := by
  induction μ using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | single l n =>
    rw [rootLattice_pairing_single, C.simpleCoroot_single, C.symm l i]
    ring

/-- The pairings of the root lattice datum are invariant under the simple reflections, in the
form `(α_j | s_i μ) = (α_j | μ) - ⟨μ, α_i^∨⟩ (α_i | α_j)`. -/
theorem rootLattice_pairing_reflection (i j : I) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing j (C.rootLatticeReflection i μ) =
      (RootDatum.rootLattice C).pairing j μ -
        C.simpleCoroot i μ * ((C.d i : ℤ) * C.cartan i j) := by
  rw [C.rootLatticeReflection_apply, map_sub, rootLattice_pairing_single]

/-- `K_i ^ n` commutes with `E_j` up to `q_i ^ (n a_ij)`. -/
theorem K_single_mul_E (i j : I) (n : ℤ) :
    K k q (RootDatum.rootLattice C) (single i n) * E k q (RootDatum.rootLattice C) j =
      (((q ^ C.d i) ^ (n * C.cartan i j) : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) (single i n)) := by
  rw [K_mul_E, rootLattice_pairing_single, ← zpow_natCast, ← zpow_mul]
  congr 3
  ring

/-- `K_i ^ n` commutes with `F_j` up to `q_i ^ (-n a_ij)`. -/
theorem K_single_mul_F (i j : I) (n : ℤ) :
    K k q (RootDatum.rootLattice C) (single i n) * F k q (RootDatum.rootLattice C) j =
      (((q ^ C.d i) ^ (-(n * C.cartan i j)) : kˣ) : k) •
        (F k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) (single i n)) := by
  rw [K_mul_F, rootLattice_pairing_single, ← zpow_natCast, ← zpow_mul]
  congr 3
  ring

/-- The generators `E_i`, `F_i`, `K_i^{±1}` and `E_j`, for `j ≠ i`, are in the setting of the
string lemmas, with `p = q_i ^ 2` and `ρ = q_i ^ (a_ij)`. -/
theorem isString_E {i j : I} (hij : i ≠ j) :
    IsString (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
      ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹)
      (E k q (RootDatum.rootLattice C) i) (F k q (RootDatum.rootLattice C) i)
      (K k q (RootDatum.rootLattice C) (single i 1))
      (K k q (RootDatum.rootLattice C) (single i (-1)))
      (E k q (RootDatum.rootLattice C) j) where
  p_mul := by rw [← Units.val_mul, ← zpow_add]; simp
  ρ_mul := by rw [← Units.val_mul, ← zpow_add]; simp
  K_mul := by rw [K_mul_K, ← single_add]; simp
  K'_mul := by rw [K_mul_K, ← single_add]; simp
  K_x := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) i i 1
    rwa [C.cartan_diag, one_mul] at h
  K'_x := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) i i (-1)
    rwa [C.cartan_diag, show (-1 : ℤ) * 2 = -2 by norm_num] at h
  K_f := by
    have h := K_single_mul_F (k := k) (q := q) (C := C) i i 1
    rwa [C.cartan_diag, one_mul] at h
  K'_f := by
    have h := K_single_mul_F (k := k) (q := q) (C := C) i i (-1)
    rwa [C.cartan_diag, show -((-1 : ℤ) * 2) = 2 by norm_num] at h
  K_z := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) i j 1
    rwa [one_mul] at h
  K'_z := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) i j (-1)
    rwa [neg_one_mul] at h
  x_f := by
    have h := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
    have h1 : (RootDatum.rootLattice C).root i = single i 1 := rfl
    rw [h1, ← single_neg] at h
    rw [← h]
    abel
  z_f := E_mul_F_comm (Ne.symm hij)

/-- The generators `F_i`, `E_i`, `K_i^{∓1}` and `F_j`, for `j ≠ i`, are in the setting of the
string lemmas, with the same scalars as for the `E`s. -/
theorem isString_F {i j : I} (hij : i ≠ j) :
    IsString (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)
      (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k)
      ((((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹)
      (F k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) i)
      (K k q (RootDatum.rootLattice C) (single i (-1)))
      (K k q (RootDatum.rootLattice C) (single i 1))
      (F k q (RootDatum.rootLattice C) j) := by
  refine (isString_E (k := k) (q := q) (C := C) hij).swap ?_ ?_ (E_mul_F_comm hij).symm
  · have h := K_single_mul_F (k := k) (q := q) (C := C) i j 1
    rwa [one_mul] at h
  · have h := K_single_mul_F (k := k) (q := q) (C := C) i j (-1)
    rwa [neg_one_mul, neg_neg] at h

/-- The pairing with `α_i` changes sign under the reflection `s_i`. -/
theorem rootLattice_pairing_reflection_self (i : I) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i (C.rootLatticeReflection i μ) =
      -(RootDatum.rootLattice C).pairing i μ := by
  rw [rootLattice_pairing_reflection, rootLattice_pairing_eq, C.cartan_diag]
  ring

/-- Invariance of the pairing under `s_i`, in the form used for the string elements:
`(α_j + r α_i | s_i μ) = (α_j | μ)` for `r = -a_ij`. -/
theorem rootLattice_pairing_reflection_add {i j : I} (hij : i ≠ j) (μ : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing j (C.rootLatticeReflection i μ) +
      ((-C.cartan i j).toNat : ℤ) *
        (RootDatum.rootLattice C).pairing i (C.rootLatticeReflection i μ) =
      (RootDatum.rootLattice C).pairing j μ := by
  rw [rootLattice_pairing_reflection_self, rootLattice_pairing_reflection,
    rootLattice_pairing_eq i μ, Int.toNat_of_nonneg (neg_nonneg.mpr (C.cartan_nonpos i j hij))]
  ring

variable (k q C) in
/-- The `m`-th element of the string of `E_j` under the twisted adjoint action of `E_i`:
the iterated twisted commutator of `E_i` on `E_j` with twists `q_i^(a_ij + 2s)`, `s < m`. -/
noncomputable def stringE (i j : I) (m : ℕ) : Uq k q (RootDatum.rootLattice C) :=
  qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
    (E k q (RootDatum.rootLattice C) i) (E k q (RootDatum.rootLattice C) j) m

variable (k q C) in
/-- The `m`-th element of the string of `F_j` under the twisted adjoint action of `F_i`, with
the same twists as for the `E`s. -/
noncomputable def stringF (i j : I) (m : ℕ) : Uq k q (RootDatum.rootLattice C) :=
  qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
    (F k q (RootDatum.rootLattice C) i) (F k q (RootDatum.rootLattice C) j) m

/-- The string elements of the `E`s are weight vectors, of weight `α_j + m α_i`. -/
theorem K_mul_stringE (ν : I →₀ ℤ) (i j : I) (m : ℕ) :
    K k q (RootDatum.rootLattice C) ν * stringE k q C i j m =
      ((q ^ ((RootDatum.rootLattice C).pairing j ν +
        (m : ℤ) * (RootDatum.rootLattice C).pairing i ν) : kˣ) : k) •
        (stringE k q C i j m * K k q (RootDatum.rootLattice C) ν) := by
  have h := twAd_semiconj (K_mul_E (k := k) (q := q) (R := RootDatum.rootLattice C) ν i)
    (K_mul_E ν j)
    (serreTwists (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) m)
  rw [length_serreTwists] at h
  rw [stringE, qString, h, zpow_add, Units.val_mul, mul_comm (m : ℤ), zpow_mul, zpow_natCast,
    Units.val_pow_eq_pow_val]

/-- The string elements of the `F`s are weight vectors, of weight `-(α_j + m α_i)`. -/
theorem K_mul_stringF (ν : I →₀ ℤ) (i j : I) (m : ℕ) :
    K k q (RootDatum.rootLattice C) ν * stringF k q C i j m =
      ((q ^ (-((RootDatum.rootLattice C).pairing j ν +
        (m : ℤ) * (RootDatum.rootLattice C).pairing i ν)) : kˣ) : k) •
        (stringF k q C i j m * K k q (RootDatum.rootLattice C) ν) := by
  have h := twAd_semiconj (K_mul_F (k := k) (q := q) (R := RootDatum.rootLattice C) ν i)
    (K_mul_F ν j)
    (serreTwists (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) m)
  rw [length_serreTwists] at h
  rw [stringF, qString, h, neg_add, zpow_add, Units.val_mul, ← mul_neg, mul_comm (m : ℤ),
    zpow_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- The string of `E_j` under `E_i` stops after `-a_ij` steps: this is the quantum Serre
relation. -/
theorem stringE_succ_eq_zero {i j : I} (hij : i ≠ j) :
    stringE k q C i j ((-C.cartan i j).toNat + 1) = 0 := by
  have h := qSerre_E (k := k) (q := q) (R := RootDatum.rootLattice C) hij
  have hn : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    have := C.cartan_nonpos i j hij
    unfold CartanDatum.serreExp
    omega
  have ha : (1 : ℤ) - ((-C.cartan i j).toNat + 1 : ℕ) = C.cartan i j := by
    have := C.cartan_nonpos i j hij
    omega
  rw [qSerre_eq_twAd, hn, ha] at h
  exact h

/-- The string of `F_j` under `F_i` stops after `-a_ij` steps: this is the quantum Serre
relation. -/
theorem stringF_succ_eq_zero {i j : I} (hij : i ≠ j) :
    stringF k q C i j ((-C.cartan i j).toNat + 1) = 0 := by
  have h := qSerre_F (k := k) (q := q) (R := RootDatum.rootLattice C) hij
  have hn : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
    have := C.cartan_nonpos i j hij
    unfold CartanDatum.serreExp
    omega
  have ha : (1 : ℤ) - ((-C.cartan i j).toNat + 1 : ℕ) = C.cartan i j := by
    have := C.cartan_nonpos i j hij
    omega
  rw [qSerre_eq_twAd, hn, ha] at h
  exact h

variable [DecidableEq I]

variable (k q C) in
/-- The value on `E_j` of Lusztig's braid operator `T_i`: `-F_i K_i` for `j = i`, and the top
element of the string of `E_j` under `E_i`, divided by a quantum factorial, for `j ≠ i`. -/
noncomputable def braidE (i j : I) : Uq k q (RootDatum.rootLattice C) :=
  if j = i then
    -(F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single i 1))
  else (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹ •
    stringE k q C i j (-C.cartan i j).toNat

variable (k q C) in
/-- The value on `F_j` of Lusztig's braid operator `T_i`: `-K_i⁻¹ E_i` for `j = i`, and the top
element of the string of `F_j` under `F_i`, times `(-q_i)^(-a_ij)` and divided by a quantum
factorial, for `j ≠ i`. -/
noncomputable def braidF (i j : I) : Uq k q (RootDatum.rootLattice C) :=
  if j = i then
    -(K k q (RootDatum.rootLattice C) (single i (-1)) * E k q (RootDatum.rootLattice C) i)
  else ((-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat *
      (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹) •
    stringF k q C i j (-C.cartan i j).toNat

/-- The commutation of `K_(s_i μ)` with the value of `T_i` on `E_j` is that of `K_μ` with
`E_j`. -/
theorem K_reflection_mul_braidE (i j : I) (μ : I →₀ ℤ) :
    K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) * braidE k q C i j =
      ((q ^ (RootDatum.rootLattice C).pairing j μ : kˣ) : k) •
        (braidE k q C i j * K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) := by
  by_cases hj : j = i
  · subst hj
    rw [braidE, if_pos rfl, mul_neg, neg_mul, ← mul_assoc, K_mul_F, smul_mul_assoc, mul_assoc,
      K_comm, ← mul_assoc, smul_neg, rootLattice_pairing_reflection_self, neg_neg]
  · rw [braidE, if_neg hj, mul_smul_comm, K_mul_stringE, smul_mul_assoc, smul_comm,
      rootLattice_pairing_reflection_add (Ne.symm hj)]

/-- The commutation of `K_(s_i μ)` with the value of `T_i` on `F_j` is that of `K_μ` with
`F_j`. -/
theorem K_reflection_mul_braidF (i j : I) (μ : I →₀ ℤ) :
    K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ) * braidF k q C i j =
      ((q ^ (-(RootDatum.rootLattice C).pairing j μ) : kˣ) : k) •
        (braidF k q C i j * K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) := by
  by_cases hj : j = i
  · subst hj
    rw [braidF, if_pos rfl, mul_neg, neg_mul, ← mul_assoc, K_comm, mul_assoc, K_mul_E,
      mul_smul_comm, ← mul_assoc, smul_neg, rootLattice_pairing_reflection_self]
  · rw [braidF, if_neg hj, mul_smul_comm, K_mul_stringF, smul_mul_assoc, smul_comm,
      rootLattice_pairing_reflection_add (Ne.symm hj)]

omit [DecidableEq I] in
/-- The scalars `q_j ^ (n a_ji)` and `q_i ^ (n a_ij)` agree: the matrix `d_i a_ij` is
symmetric. -/
theorem zpow_d_cartan_comm (i j : I) (n : ℤ) :
    (q ^ C.d j) ^ (n * C.cartan j i) = (q ^ C.d i) ^ (n * C.cartan i j) := by
  rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul]
  congr 1
  linear_combination n * C.symm j i

omit [DecidableEq I] in
/-- A power of `q` that is not a root of unity is not a root of unity. -/
theorem pow_d_ne_one (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    ∀ n : ℕ, n ≠ 0 → (q ^ C.d i) ^ n ≠ 1 := fun n hn h =>
  hq (C.d i * n) (Nat.mul_ne_zero (C.d_pos i).ne' hn) (by rwa [pow_mul])

/-- The commutator of the values of `T_i` on `E_i` and `F_i`. -/
theorem braidE_mul_braidF_self (i : I) :
    braidE k q C i i * braidF k q C i i = braidF k q C i i * braidE k q C i i +
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (K k q (RootDatum.rootLattice C) (single i (-1)) -
          K k q (RootDatum.rootLattice C) (single i 1)) := by
  rw [braidE, braidF, if_pos rfl, if_pos rfl]
  refine neg_mul_mul_neg_mul (p := (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k))
    (p' := (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← Units.val_mul, ← zpow_add]; simp
  · rw [K_mul_K, ← single_add]; simp
  · rw [K_mul_K, ← single_add]; simp
  · have h := K_single_mul_E (k := k) (q := q) (C := C) i i (-1)
    rwa [C.cartan_diag, show (-1 : ℤ) * 2 = -2 by norm_num] at h
  · have h := K_single_mul_F (k := k) (q := q) (C := C) i i (-1)
    rwa [C.cartan_diag, show -((-1 : ℤ) * 2) = 2 by norm_num] at h
  · have h := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
    have h1 : (RootDatum.rootLattice C).root i = single i 1 := rfl
    rw [h1, ← single_neg] at h
    rw [← h]
    abel

/-- The commutator of the values of `T_i` on `E_j` and `F_j`, for `j ≠ i`, where `q_i ≠ q_i⁻¹`
and the quantum factorial in `T_i` does not vanish. -/
theorem braidE_mul_braidF_of_ne {i j : I}
    (hv' : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (hfac : qFactorial (q ^ C.d i) (-C.cartan i j).toNat ≠ 0) (hij : i ≠ j) :
    braidE k q C i j * braidF k q C i j = braidF k q C i j * braidE k q C i j +
      (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ •
        (K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j 1)) -
          K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (-single j 1))) := by
  have hnn := neg_nonneg.mpr (C.cartan_nonpos i j hij)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (-C.cartan i j).toNat = r := ⟨_, rfl⟩
  have har : C.cartan i j = -(r : ℤ) := by
    have := Int.toNat_of_nonneg hnn
    omega
  have hzw : E k q (RootDatum.rootLattice C) j * F k q (RootDatum.rootLattice C) j =
      F k q (RootDatum.rootLattice C) j * E k q (RootDatum.rootLattice C) j +
        (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ •
          (K k q (RootDatum.rootLattice C) (single j 1) -
            K k q (RootDatum.rootLattice C) (single j (-1))) := by
    have h := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) j
    have h1 : (RootDatum.rootLattice C).root j = single j 1 := rfl
    rw [h1, ← single_neg] at h
    rw [← h]
    abel
  have hLf : K k q (RootDatum.rootLattice C) (single j 1) * F k q (RootDatum.rootLattice C) i =
      (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) •
        (F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single j 1)) := by
    have h := K_single_mul_F (k := k) (q := q) (C := C) j i 1
    rwa [← neg_mul, zpow_d_cartan_comm, neg_one_mul] at h
  have hL'f : K k q (RootDatum.rootLattice C) (single j (-1)) *
      F k q (RootDatum.rootLattice C) i = (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) •
        (F k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single j (-1))) := by
    have h := K_single_mul_F (k := k) (q := q) (C := C) j i (-1)
    rwa [← neg_mul, neg_neg, zpow_d_cartan_comm, one_mul] at h
  have hL'x : K k q (RootDatum.rootLattice C) (single j (-1)) *
      E k q (RootDatum.rootLattice C) i = (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) i * K k q (RootDatum.rootLattice C) (single j (-1))) := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) j i (-1)
    rwa [zpow_d_cartan_comm, neg_one_mul] at h
  have hA := (IsString.qString_mul_sub_aux (isString_E (k := k) (q := q) hij) (isString_F hij)
    hzw hLf hL'f hL'x (K_comm _ _) (K_comm _ _) r).2
  have hL : K k q (RootDatum.rootLattice C) (single j 1) *
      K k q (RootDatum.rootLattice C) (single i 1) ^ r =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (single j 1)) := by
    rw [← K_nsmul, K_mul_K, C.rootLatticeReflection_single, har]
    congr 1
    rw [one_mul, single_neg, sub_neg_eq_add, smul_single, nsmul_eq_mul, mul_one]
  have hL' : K k q (RootDatum.rootLattice C) (single j (-1)) *
      K k q (RootDatum.rootLattice C) (single i (-1)) ^ r =
      K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i (-single j 1)) := by
    rw [← K_nsmul, K_mul_K, ← single_neg, C.rootLatticeReflection_single, har]
    congr 1
    rw [smul_single, nsmul_eq_mul, mul_neg, mul_one, neg_mul_neg, one_mul, sub_eq_add_neg,
      single_neg, single_neg]
  rw [hL, hL'] at hA
  rw [hr] at hfac
  have hS := neg_pow_mul_stringA (q ^ C.d i) hv'
    ((((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹) r
  rw [← har] at hS
  rw [braidE, braidF, if_neg (Ne.symm hij), if_neg (Ne.symm hij), hr, smul_mul_smul_comm,
    smul_mul_smul_comm, ← sub_eq_iff_eq_add', mul_comm (_ * _) (qFactorial (q ^ C.d i) r)⁻¹,
    ← smul_sub]
  have hA' : stringE k q C i j r * stringF k q C i j r -
      stringF k q C i j r * stringE k q C i j r = _ := hA
  rw [hA', smul_smul]
  congr 1
  generalize stringA (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
    (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹
    (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ r = A at hS ⊢
  generalize (((q ^ C.d j : kˣ) : k) - ((q ^ C.d j)⁻¹ : kˣ))⁻¹ = cj at hS ⊢
  field_simp
  linear_combination hS

/-- The values of `T_i` on `E_j` and on `F_l` commute for `j ≠ l`. -/
theorem braidE_mul_braidF_comm (i : I) {j l : I} (hjl : j ≠ l) :
    braidE k q C i j * braidF k q C i l = braidF k q C i l * braidE k q C i j := by
  by_cases hj : j = i
  · subst hj
    have hl : j ≠ l := hjl
    rw [braidE, braidF, if_pos rfl, if_neg (Ne.symm hl), neg_mul, mul_neg, mul_smul_comm,
      smul_mul_assoc]
    have h := (isString_F (k := k) (q := q) (C := C) hl).qString_mul_mul_K'
      (stringF_succ_eq_zero hl)
    have h' : stringF k q C j l (-C.cartan j l).toNat *
        (F k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) (single j 1)) =
        F k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) (single j 1) *
          stringF k q C j l (-C.cartan j l).toNat := h
    rw [h']
  · by_cases hl : l = i
    · subst hl
      have hlj : l ≠ j := Ne.symm hj
      rw [braidE, braidF, if_neg hj, if_pos rfl, neg_mul, mul_neg, mul_smul_comm,
        smul_mul_assoc]
      have h := (isString_E (k := k) (q := q) (C := C) hlj).qString_mul_K'_mul
        (stringE_succ_eq_zero hlj)
      have h' : stringE k q C l j (-C.cartan l j).toNat *
          (K k q (RootDatum.rootLattice C) (single l (-1)) * E k q (RootDatum.rootLattice C) l) =
          K k q (RootDatum.rootLattice C) (single l (-1)) * E k q (RootDatum.rootLattice C) l *
            stringE k q C l j (-C.cartan l j).toNat := h
      rw [h']
    · rw [braidE, braidF, if_neg hj, if_neg hl, smul_mul_smul_comm, smul_mul_smul_comm,
        mul_comm (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹]
      congr 1
      exact IsString.qString_mul_comm (isString_E (k := k) (q := q) (C := C) (Ne.symm hj))
        (isString_F (Ne.symm hl)) (E_mul_F_comm hjl) _ _

open Triangular in
/-- **The values of `T_i` satisfy the relations other than the Serre relations.**  The elements
`braidE i j`, `braidF i j` and `K_(s_i μ)` satisfy the relations of `E_j`, `F_j`, `K_μ` in the
quantized enveloping algebra, apart from the quantum Serre relations, when `q_i ≠ q_i⁻¹` and
the quantum factorials in `T_i` do not vanish; the parameter may be a root of unity. -/
theorem isPreRep_braid_of_qFactorial_ne_zero (i : I)
    (hv : ((q ^ C.d i : kˣ) : k) - (((q ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (hfac : ∀ j, j ≠ i → qFactorial (q ^ C.d i) (-C.cartan i j).toNat ≠ 0) :
    IsPreRep (Words.preDatum q (RootDatum.rootLattice C)) (braidE k q C i) (braidF k q C i)
      (fun μ => K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) where
  g_zero := by rw [map_zero, K_zero]
  g_add μ ν := by rw [map_add, K_mul_K]
  g_e μ j := K_reflection_mul_braidE i j μ
  g_f μ j := by
    have h := K_reflection_mul_braidF (k := k) (q := q) (C := C) i j μ
    rw [← map_neg] at h
    exact h
  e_f j := by
    by_cases hj : j = i
    · subst hj
      have h := braidE_mul_braidF_self (k := k) (q := q) (C := C) j
      have h1 : C.rootLatticeReflection j (single j 1) = single j (-1) :=
        C.rootLatticeReflection_single_self j 1
      have h2 : C.rootLatticeReflection j (-single j 1) = single j 1 := by
        rw [map_neg, h1, ← single_neg, neg_neg]
      show _ = _ + _ • (K k q _ (C.rootLatticeReflection j (single j 1)) -
        K k q _ (C.rootLatticeReflection j (-single j 1)))
      rw [h1, h2]
      exact h
    · exact braidE_mul_braidF_of_ne hv (hfac j hj) (Ne.symm hj)
  e_f_ne j l hjl := braidE_mul_braidF_comm i hjl

open Triangular in
/-- The values of `T_i` satisfy the relations other than the Serre relations when `q` is not a
root of unity. -/
theorem isPreRep_braid (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    IsPreRep (Words.preDatum q (RootDatum.rootLattice C)) (braidE k q C i) (braidF k q C i)
      (fun μ => K k q (RootDatum.rootLattice C) (C.rootLatticeReflection i μ)) := by
  refine isPreRep_braid_of_qFactorial_ne_zero i ?_
    fun j _ => KBinomial.qFactorial_ne_zero (pow_d_ne_one hq i) _
  have h := KBinomial.sub_inv_ne_zero (pow_d_ne_one (C := C) hq i)
  rwa [← Units.val_inv_eq_inv_val] at h

end Uq

end QuantumGroup

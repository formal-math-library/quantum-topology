/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.PowerSeries.Basic
import Canon.QuantumGroup.Component

/-!
# The invariant form with prescribed constants on the components

An invariant inner product on the simple roots of a Cartan datum `C`, with values in a
commutative `ℚ`-algebra `k`, is a symmetric matrix `B` with `2 B i j = B i i * a i j` and `B i i` invertible.  On a connected component of the Dynkin diagram
the quotient `B i i / (4 d i)` does not depend on the node `i`, and these constants determine the
form.

## Main definitions

* `QuantumGroup.CartanDatum.formOfScale k C c`: the invariant form
  `B i j = 2 c_κ d_i a_ij`, `κ` the component of `i`, for a family `c` of units of `k` indexed
  by the components.

## Main statements

* `QuantumGroup.CartanDatum.formOfScale_diag_mul`: its constants are the given ones,
  `B i i / (4 d i) = c κ`.
* `QuantumGroup.CartanDatum.formOfScale_const_apply`: for one constant `s` on all the
  components it is `B i j = 2 s d_i a_ij`.
* `QuantumGroup.CartanDatum.exists_isUnit_eq_C_of_form`: the constants of an invariant form
  are units of `k`.
* `QuantumGroup.CartanDatum.exists_family_of_form`, `QuantumGroup.CartanDatum.family_eq_of_form`:
  every invariant form has a family of constants, and only one.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- The invariant inner product on the simple roots with the constant `c κ` on each connected
component `κ` of the Dynkin diagram: `(α_i, α_j) = 2 c_κ d_i a_ij`, with `κ` the component of
the node `i`.  It is symmetric, `2 (α_i, α_j) = (α_i, α_i) a_ij`, and `(α_i, α_i) = 4 c_κ d_i`
is a unit of `k`. -/
noncomputable def formOfScale (c : C.Component → kˣ) :
    {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)} :=
  ⟨fun i j => (c (C.component i) : k) * algebraMap ℚ k (2 * (C.d i : ℚ) * (C.cartan i j : ℚ)),
    fun i j => by
      beta_reduce
      by_cases h : C.cartan i j = 0
      · have h' : C.cartan j i = 0 := by
          have := C.symm i j
          rw [h, mul_zero] at this
          have hd : (C.d j : ℤ) ≠ 0 := by exact_mod_cast (C.d_pos j).ne'
          exact (mul_eq_zero.1 this.symm).resolve_left hd
        rw [h, h', Int.cast_zero, mul_zero, mul_zero, map_zero, mul_zero, mul_zero]
      · have hs : (C.d i : ℚ) * (C.cartan i j : ℚ) = (C.d j : ℚ) * (C.cartan j i : ℚ) := by
          exact_mod_cast C.symm i j
        rw [C.component_eq_of_cartan_ne_zero h, mul_assoc 2, hs, ← mul_assoc 2],
    fun i j => by
      beta_reduce
      have h2 : (2 : k) = algebraMap ℚ k 2 := (map_ofNat _ 2).symm
      have ha : ((C.cartan i j : ℤ) : k) = algebraMap ℚ k (C.cartan i j) :=
        (map_intCast _ _).symm
      rw [C.cartan_diag, h2, ha, mul_left_comm, ← map_mul, mul_assoc (c (C.component i) : k),
        ← map_mul]
      congr 2
      push_cast
      ring,
    fun i => by
      beta_reduce
      rw [C.cartan_diag]
      refine (c (C.component i)).isUnit.mul (IsUnit.map (algebraMap ℚ k) (IsUnit.mk0 _ ?_))
      exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne'))
        (by norm_num)⟩

theorem formOfScale_apply (c : C.Component → kˣ) (i j : I) :
    (formOfScale k C c).1 i j =
      (c (C.component i) : k) * algebraMap ℚ k (2 * (C.d i : ℚ) * (C.cartan i j : ℚ)) :=
  rfl

/-- The constants of the form `formOfScale k C c` are the given ones: `B i i / (4 d i)` is the
member of `c` of the component of `i`. -/
theorem formOfScale_diag_mul (c : C.Component → kˣ) (i : I) :
    (formOfScale k C c).1 i i * algebraMap ℚ k (1 / (4 * C.d i)) = c (C.component i) := by
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [formOfScale_apply, C.cartan_diag, mul_assoc, ← map_mul,
    show 2 * (C.d i : ℚ) * ((2 : ℤ) : ℚ) * (1 / (4 * (C.d i : ℚ))) = 1 by
      push_cast
      field_simp
      ring,
    map_one, mul_one]

/-- The family of the constant power series of `c` is the family of the constants of the form
`formOfScale k C c`. -/
theorem C_eq_C_formOfScale (c : C.Component → kˣ) (i : I) :
    PowerSeries.C (c (C.component i) : k) =
      PowerSeries.C ((formOfScale k C c).1 i i * algebraMap ℚ k (1 / (4 * C.d i))) :=
  congrArg _ (formOfScale_diag_mul k C c i).symm

/-- For one constant `s` on all the components the form is `(α_i, α_j) = 2 s d_i a_ij`: for
`s = 1/2` it is `d_i a_ij`, the inner product of Habiro and Lê. -/
theorem formOfScale_const_apply (s : kˣ) (i j : I) :
    (formOfScale k C fun _ => s).1 i j = 2 * (s : k) * C.d i * C.cartan i j := by
  rw [formOfScale_apply, map_mul, map_mul, map_ofNat, map_natCast, map_intCast]
  ring

/-- The constants of an invariant form are units: a family `t` of power series with
`t κ = B i i / (4 d i)` for the nodes `i` of the component `κ` consists of the constant series
of units of `k`. -/
theorem exists_isUnit_eq_C_of_form (t : C.Component → PowerSeries k)
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)})
    (ht : ∀ i, t (C.component i) = PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))))
    (κ : C.Component) : ∃ c : k, IsUnit c ∧ t κ = PowerSeries.C c := by
  obtain ⟨i, rfl⟩ := C.component_surjective κ
  refine ⟨_, (B.2.2.2 i).mul (IsUnit.map (algebraMap ℚ k) (IsUnit.mk0 _ ?_)), ht i⟩
  have := C.d_pos i
  positivity

/-- On a component of the Dynkin diagram the quotient `B i i / (4 d i)` of an invariant form `B`
does not depend on the node: it takes the same value at two nodes `i`, `j` with `a i j ≠ 0`. -/
theorem diag_mul_eq_of_cartan_ne_zero
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)}) {i j : I} (hij : C.cartan i j ≠ 0) :
    B.1 i i * algebraMap ℚ k (1 / (4 * C.d i)) = B.1 j j * algebraMap ℚ k (1 / (4 * C.d j)) := by
  have hs : (C.d i : ℚ) * (C.cartan i j : ℚ) = (C.d j : ℚ) * (C.cartan j i : ℚ) := by
    exact_mod_cast C.symm i j
  have ha : (C.cartan i j : ℚ) ≠ 0 := Int.cast_ne_zero.2 hij
  have hdi : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hdj : (C.d j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos j).ne'
  have haji : (C.cartan j i : ℚ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact mul_ne_zero hdi ha hs
  have h1 : (1 : ℚ) / (4 * C.d i) = (C.cartan i j : ℚ) * (1 / (4 * (C.d i * C.cartan i j))) := by
    field_simp
  have h2 : (C.cartan j i : ℚ) * (1 / (4 * (C.d i * C.cartan i j))) = 1 / (4 * C.d j) := by
    rw [hs]
    field_simp
  have hB : B.1 i i * algebraMap ℚ k (C.cartan i j) = B.1 j j * algebraMap ℚ k (C.cartan j i) := by
    have h := B.2.1 i j
    rw [map_intCast, map_intCast, ← B.2.2.1 i j, ← B.2.2.1 j i, h]
  rw [h1, map_mul, ← mul_assoc, hB, mul_assoc, ← map_mul, h2]

/-- Every invariant form has its family of constants: there is a family `t` of power series,
indexed by the components, with `t κ` the constant series `B i i / (4 d i)` for every node `i`
of `κ`; on a component the quotient does not depend on the node. -/
theorem exists_family_of_form
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)}) :
    ∃ t : C.Component → PowerSeries k,
      ∀ i, t (C.component i) = PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))) :=
  ⟨Quot.lift (fun i => PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))))
    fun _ _ hij => congrArg PowerSeries.C (diag_mul_eq_of_cartan_ne_zero k C B hij),
    fun _ => rfl⟩

/-- The family of the constants of an invariant form is determined by the form. -/
theorem family_eq_of_form (t t' : C.Component → PowerSeries k)
    (B : {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
      ∀ i, IsUnit (B i i)})
    (ht : ∀ i, t (C.component i) = PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i))))
    (ht' : ∀ i, t' (C.component i) = PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i)))) :
    t = t' :=
  funext fun κ => by
    obtain ⟨i, rfl⟩ := C.component_surjective κ
    rw [ht i, ht' i]

end CartanDatum

end QuantumGroup

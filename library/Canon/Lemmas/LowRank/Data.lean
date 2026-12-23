import Canon.Lemmas.ModularData.ComplexCharacter
import Canon.Lemmas.ModularData.PremodularData
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Modular data with Galois symmetry, and the fusion rules of low rank

The classification of the modular categories of small rank is an argument about numbers: the
fusion rule `N`, the `S`-matrix, the dimensions `d` and the twists `θ` of the classes of simple
objects, together with a square root `D` of the global dimension and a cube root `γ` of the
quotient of the Gauss sum by `D`, for which `s = S / D` and `t = diagonal (θ / γ)` satisfy the
relations `(s t)³ = s²` and `s⁴ = 1` of the modular group.  This file fixes the hypotheses on
these numbers that the argument uses, and the fusion rules that it finds.

* `ModularData.IsCongruenceData`: pre-modular data with an invertible `S`-matrix, twists that
  are roots of unity, a Frobenius–Perron dimension, and the Galois symmetry of Dong, Lin and Ng:
  every field automorphism `σ` of `ℂ` moves the rows of `s` by a signed permutation `π` of the
  labels, and `σ² (t x) = t (π x)`.
* `ModularData.FusionRuleEquiv`: two fusion rules that differ by a bijection of the labels.
* `ModularData.groupRule`, `ModularData.su2Rule`, `ModularData.psu2Rule`,
  `ModularData.psu3FourRule`: the fusion rule of a finite group, of `SU(2)` at level `k`, of its
  integer spins at an odd level, and of the objects of `SU(3)` at level `4` with weights in the
  root lattice.
-/

namespace ModularData

open Finset

/-- Pre-modular data over the complex numbers with an invertible `S`-matrix, with the further
properties of the data of a modular category that the classification in low rank uses.  Here `D`
is a square root of the global dimension and `γ` a cube root of the quotient of the Gauss sum by
`D`; the matrices `S / D` and `diagonal (θ / γ)` then generate a representation of the modular
group. -/
structure IsCongruenceData {I : Type*} [Fintype I] [DecidableEq I] (N : I → I → I → ℕ)
    (dual : I → I) (one : I) (S : Matrix I I ℂ) (d θ : I → ℂ) (D γ : ℂ) : Prop where
  /-- The data are pre-modular data. -/
  pre : IsPremodularData N dual one S d θ
  /-- The `S`-matrix is invertible. -/
  det : IsUnit S.det
  /-- `D` is a square root of the global dimension. -/
  sq : D ^ 2 = ∑ x, d x ^ 2
  /-- `γ` is a cube root of the quotient of the Gauss sum by `D`. -/
  cube : γ ^ 3 * D = ∑ x, d x ^ 2 * θ x
  /-- The twists are roots of unity. -/
  twist : ∀ x, ∃ m : ℕ, 0 < m ∧ θ x ^ m = 1
  /-- There is a Frobenius–Perron dimension: a multiplicative function with real values at
  least one. -/
  fp : ∃ f : I → ℝ, (∀ x, 1 ≤ f x) ∧ ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z
  /-- Galois symmetry: a field automorphism `σ` permutes the rows of `S / D` up to signs, and
  its square permutes the entries of `θ / γ` in the same way. -/
  galois : ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm I) (ε : I → ℂ), (∀ x, ε x = 1 ∨ ε x = -1) ∧
    (∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) ∧ ∀ x, σ (σ (θ x / γ)) = θ (π x) / γ

/-- Two fusion rules are equivalent when a bijection of the labels carries one to the other. -/
def FusionRuleEquiv {I J : Type*} (N : I → I → I → ℕ) (M : J → J → J → ℕ) : Prop :=
  ∃ e : I ≃ J, ∀ x y z, N x y z = M (e x) (e y) (e z)

/-- Equivalence of fusion rules is symmetric. -/
theorem FusionRuleEquiv.symm {I J : Type*} {N : I → I → I → ℕ} {M : J → J → J → ℕ}
    (h : FusionRuleEquiv N M) : FusionRuleEquiv M N := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun x y z => by rw [he, e.apply_symm_apply, e.apply_symm_apply,
    e.apply_symm_apply]⟩

/-- Equivalence of fusion rules is transitive. -/
theorem FusionRuleEquiv.trans {I J K : Type*} {N : I → I → I → ℕ} {M : J → J → J → ℕ}
    {L : K → K → K → ℕ} (h : FusionRuleEquiv N M) (h' : FusionRuleEquiv M L) :
    FusionRuleEquiv N L := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  exact ⟨e.trans e', fun x y z => by rw [he, he']; rfl⟩

/-- The fusion rule of a group, written additively: the product of two labels is their sum. -/
def groupRule (G : Type*) [Add G] [DecidableEq G] (a b c : G) : ℕ :=
  if a + b = c then 1 else 0

/-- The fusion rule of `SU(2)` at level `k`, on the labels `0, …, k` (twice the spin): `c`
occurs in the product of `a` and `b`, once, when `a + b + c` is even, the three labels satisfy
the triangle inequalities and `a + b + c ≤ 2 k`. -/
def su2Rule (k : ℕ) (a b c : Fin (k + 1)) : ℕ :=
  if Even (a.1 + b.1 + c.1) ∧ c.1 ≤ a.1 + b.1 ∧ a.1 ≤ b.1 + c.1 ∧ b.1 ≤ a.1 + c.1 ∧
    a.1 + b.1 + c.1 ≤ 2 * k then 1 else 0

/-- The fusion rule of the integer spins `0, …, m` of `SU(2)` at the odd level `2 m + 1`: `c`
occurs in the product of `a` and `b`, once, when the three spins satisfy the triangle
inequalities and `a + b + c ≤ 2 m + 1`. -/
def psu2Rule (m : ℕ) (a b c : Fin (m + 1)) : ℕ :=
  if c.1 ≤ a.1 + b.1 ∧ a.1 ≤ b.1 + c.1 ∧ b.1 ≤ a.1 + c.1 ∧ a.1 + b.1 + c.1 ≤ 2 * m + 1
    then 1 else 0

/-- The fusion rule of the five simple objects of `SU(3)` at level `4` with weights in the root
lattice.  The labels `0, 1, 2, 3, 4` stand for the weights `(0, 0)`, `(1, 1)`, `(3, 0)`,
`(0, 3)`, `(2, 2)`; with `Y`, `X`, `X'`, `Z` for the last four the products are
`Y Y = 1 + 2 Y + X + X' + Z`, `Y X = Y + X + Z`, `Y X' = Y + X' + Z`, `Y Z = Y + X + X' + Z`,
`X X = X' + Z`, `X X' = 1 + Y`, `X Z = Y + X'`, `X' X' = X + Z`, `X' Z = Y + X` and
`Z Z = 1 + Y + Z`. -/
def psu3FourRule (a b c : Fin 5) : ℕ :=
  (![![![1, 0, 0, 0, 0], ![0, 1, 0, 0, 0], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0],
       ![0, 0, 0, 0, 1]],
     ![![0, 1, 0, 0, 0], ![1, 2, 1, 1, 1], ![0, 1, 1, 0, 1], ![0, 1, 0, 1, 1],
       ![0, 1, 1, 1, 1]],
     ![![0, 0, 1, 0, 0], ![0, 1, 1, 0, 1], ![0, 0, 0, 1, 1], ![1, 1, 0, 0, 0],
       ![0, 1, 0, 1, 0]],
     ![![0, 0, 0, 1, 0], ![0, 1, 0, 1, 1], ![1, 1, 0, 0, 0], ![0, 0, 1, 0, 1],
       ![0, 1, 1, 0, 0]],
     ![![0, 0, 0, 0, 1], ![0, 1, 1, 1, 1], ![0, 1, 0, 1, 0], ![0, 1, 1, 0, 0],
       ![1, 1, 0, 0, 1]]] : Fin 5 → Fin 5 → Fin 5 → ℕ) a b c

end ModularData

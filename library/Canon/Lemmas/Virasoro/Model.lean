import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# A concrete model of the central extensions of the Witt algebra

For complex numbers `a` and `b`, `VirasoroModel a b` is the vector space `(ℤ →₀ ℂ) × ℂ` with the
bracket
`[(x, s), (y, t)] = (∑ x_m y_n (m - n) e_{m + n}, ∑ x_m y_{-m} (a m³ + b m))`.
The Jacobi identity is checked on the basis, so this is a Lie algebra with basis the vectors
`L n = (e_n, 0)` and `C = (0, 1)`, with `C` central and
`[L m, L n] = (m - n) L (m + n) + δ_{m + n, 0} (a m³ + b m) C`.
For `a = 1 / 12`, `b = -1 / 12` this is the Virasoro algebra; the other values serve to compare
presentations by generators and relations with wrong central terms.

The file does not depend on any presentation: it gives the Lie algebra map from the free Lie
algebra on `Option ℤ` (`some n ↦ L n`, `none ↦ C`) and says which relators it kills.
-/

open Finsupp

noncomputable section

namespace VirasoroModel

/-- The bracket of the Witt algebra on the finitely supported functions `ℤ → ℂ`, as a bilinear
map: `(e_m, e_n) ↦ (m - n) e_{m + n}`. -/
def wittBracket : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) :=
  Finsupp.lsum ℂ fun m : ℤ => LinearMap.toSpanSingleton ℂ ((ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ))
    (Finsupp.lsum ℂ fun n : ℤ => ((m - n : ℤ) : ℂ) • Finsupp.lsingle (m + n))

/-- The Witt bracket of `x e_m` and `y e_n` is `x y (m - n) e_{m + n}`. -/
theorem wittBracket_single_single (m n : ℤ) (x y : ℂ) :
    wittBracket (single m x) (single n y) = single (m + n) (x * y * ((m - n : ℤ) : ℂ)) := by
  simp only [wittBracket, lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    lsingle_apply, smul_single, smul_eq_mul]
  congr 1
  ring

/-- The central term with coefficients `a`, `b`, as a bilinear form on the finitely supported
functions `ℤ → ℂ`: `(e_m, e_n) ↦ δ_{m + n, 0} (a m³ + b m)`. -/
def cocycle (a b : ℂ) : (ℤ →₀ ℂ) →ₗ[ℂ] (ℤ →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lsum ℂ fun m : ℤ => LinearMap.toSpanSingleton ℂ ((ℤ →₀ ℂ) →ₗ[ℂ] ℂ)
    ((a * (m : ℂ) ^ 3 + b * (m : ℂ)) • Finsupp.lapply (-m))

/-- The central term `cocycle a b` of `x e_m` and `y e_n` is `x y (a m³ + b m)` if `m + n = 0`, and
zero otherwise. -/
theorem cocycle_single_single (a b : ℂ) (m n : ℤ) (x y : ℂ) :
    cocycle a b (single m x) (single n y) =
      if m + n = 0 then x * y * (a * (m : ℂ) ^ 3 + b * (m : ℂ)) else 0 := by
  have h : (n = -m) ↔ m + n = 0 := by omega
  simp only [cocycle, lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    lapply_apply, single_apply, h, smul_eq_mul]
  split_ifs <;> ring

/-- The Witt bracket is antisymmetric. -/
theorem wittBracket_swap (x y : ℤ →₀ ℂ) : wittBracket x y = -wittBracket y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | single m a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
    | single n b =>
      rw [wittBracket_single_single, wittBracket_single_single, ← single_neg, add_comm n m]
      congr 1
      push_cast
      ring

/-- The central term `cocycle a b` is antisymmetric. -/
theorem cocycle_swap (a b : ℂ) (x y : ℤ →₀ ℂ) : cocycle a b x y = -cocycle a b y x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | single m c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
    | single n d =>
      rw [cocycle_single_single, cocycle_single_single, add_comm n m]
      split_ifs with h
      · have hn : n = -m := by omega
        subst hn
        push_cast
        ring
      · simp

/-- The Witt bracket of a vector with itself is zero. -/
theorem wittBracket_self (x : ℤ →₀ ℂ) : wittBracket x x = 0 :=
  self_eq_neg.mp (wittBracket_swap x x)

/-- The central term `cocycle a b` of a vector with itself is zero. -/
theorem cocycle_self (a b : ℂ) (x : ℤ →₀ ℂ) : cocycle a b x x = 0 :=
  self_eq_neg.mp (cocycle_swap a b x x)

/-- The Jacobi identity of the Witt bracket, as the Leibniz rule for the bracket with `x`. -/
theorem wittBracket_jacobi (x y z : ℤ →₀ ℂ) :
    wittBracket x (wittBracket y z) =
      wittBracket (wittBracket x y) z + wittBracket y (wittBracket x z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | single m a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
    | single n b =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      | single k c =>
        simp only [wittBracket_single_single]
        rw [show n + (m + k) = m + (n + k) by ring, show m + n + k = m + (n + k) by ring,
          ← single_add]
        congr 1
        push_cast
        ring

/-- The cocycle identity of the central term `cocycle a b` with respect to the Witt bracket. -/
theorem cocycle_jacobi (a b : ℂ) (x y z : ℤ →₀ ℂ) :
    cocycle a b x (wittBracket y z) =
      cocycle a b (wittBracket x y) z + cocycle a b y (wittBracket x z) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
  | single m c =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]; abel
    | single n d =>
      induction z using Finsupp.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]; abel
      | single k e =>
        simp only [wittBracket_single_single, cocycle_single_single]
        by_cases h : m + (n + k) = 0
        · have hk : k = -m - n := by omega
          subst hk
          rw [if_pos h, if_pos (by omega), if_pos (by omega)]
          push_cast
          ring
        · rw [if_neg h, if_neg (by omega), if_neg (by omega), add_zero]

end VirasoroModel

/-- The central extension of the Witt algebra with central term `δ_{m + n, 0} (a m³ + b m)`:
the space `(ℤ →₀ ℂ) × ℂ` with the bracket `[(x, s), (y, t)] = (wittBracket x y, cocycle a b x y)`.
For `a = 1 / 12` and `b = -1 / 12` it is the Virasoro algebra. -/
def VirasoroModel (_a _b : ℂ) : Type := (ℤ →₀ ℂ) × ℂ

namespace VirasoroModel

variable {a b : ℂ}

/-- The additive group structure of `VirasoroModel a b`, that of `(ℤ →₀ ℂ) × ℂ`. -/
instance instAddCommGroup : AddCommGroup (VirasoroModel a b) :=
  inferInstanceAs (AddCommGroup ((ℤ →₀ ℂ) × ℂ))

/-- The vector space structure of `VirasoroModel a b`, that of `(ℤ →₀ ℂ) × ℂ`. -/
instance instModule : Module ℂ (VirasoroModel a b) :=
  inferInstanceAs (Module ℂ ((ℤ →₀ ℂ) × ℂ))

/-- The underlying pair of a vector of the model, as a linear equivalence. -/
def toProd : VirasoroModel a b ≃ₗ[ℂ] (ℤ →₀ ℂ) × ℂ := LinearEquiv.refl ℂ _

/-- The Lie ring structure of `VirasoroModel a b`: the bracket of two vectors is the Witt bracket of
their first components together with the central term of these. -/
instance instLieRing : LieRing (VirasoroModel a b) where
  bracket x y := toProd.symm (wittBracket (toProd x).1 (toProd y).1,
    cocycle a b (toProd x).1 (toProd y).1)
  add_lie x y z := by
    apply toProd.injective
    simp
  lie_add x y z := by
    apply toProd.injective
    simp
  lie_self x := by
    apply toProd.injective
    simp [Prod.ext_iff, wittBracket_self, cocycle_self]
  leibniz_lie x y z := by
    apply toProd.injective
    simp only [LinearEquiv.apply_symm_apply, map_add, Prod.ext_iff, Prod.fst_add, Prod.snd_add]
    exact ⟨wittBracket_jacobi _ _ _, cocycle_jacobi a b _ _ _⟩

/-- The bracket of two vectors of the model has the Witt bracket of their first components as first
component, and the central term of these as second component. -/
theorem toProd_lie (x y : VirasoroModel a b) :
    toProd ⁅x, y⁆ = (wittBracket (toProd x).1 (toProd y).1,
      cocycle a b (toProd x).1 (toProd y).1) := rfl

/-- The model `VirasoroModel a b` is a Lie algebra over `ℂ`. -/
instance instLieAlgebra : LieAlgebra ℂ (VirasoroModel a b) where
  lie_smul t x y := by
    apply toProd.injective
    simp [toProd_lie]

variable (a b)

/-- The basis vector `L n = (e_n, 0)` of the model. -/
def L (n : ℤ) : VirasoroModel a b := toProd.symm (single n 1, 0)

/-- The central basis vector `C = (0, 1)` of the model. -/
def C : VirasoroModel a b := toProd.symm (0, 1)

/-- The basis `L n` (`n ∈ ℤ`), `C` of the model, indexed by `ℤ ⊕ Unit`. -/
def basis : Module.Basis (ℤ ⊕ Unit) ℂ (VirasoroModel a b) :=
  ((Finsupp.basisSingleOne (R := ℂ) (ι := ℤ)).prod (Module.Basis.singleton Unit ℂ)).map
    toProd.symm

/-- The basis vector of the model with the index `Sum.inl n` is `L n`. -/
@[simp]
theorem basis_inl (n : ℤ) : basis a b (Sum.inl n) = L a b n := by
  apply toProd.injective
  simp [basis, L]

/-- The basis vector of the model with the index `Sum.inr u` is `C`. -/
@[simp]
theorem basis_inr (u : Unit) : basis a b (Sum.inr u) = C a b := by
  apply toProd.injective
  simp [basis, C]

/-- The bracket of `L m` and `L n` in the model is `(m - n) L (m + n)`, plus `(a m³ + b m) C` when
`m + n = 0`. -/
theorem lie_L_L (m n : ℤ) :
    ⁅L a b m, L a b n⁆ = ((m - n : ℤ) : ℂ) • L a b (m + n) +
      (if m + n = 0 then a * (m : ℂ) ^ 3 + b * (m : ℂ) else 0) • C a b := by
  apply toProd.injective
  rw [toProd_lie]
  simp only [L, C, LinearEquiv.apply_symm_apply, wittBracket_single_single,
    cocycle_single_single, map_add, map_smul, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
    zero_add, mul_zero, smul_single, smul_eq_mul, mul_one, one_mul]

/-- The bracket of `C` with any vector of the model is zero. -/
theorem lie_C (x : VirasoroModel a b) : ⁅C a b, x⁆ = 0 := by
  apply toProd.injective
  rw [toProd_lie]
  simp [C]

/-- The bracket of any vector of the model with `C` is zero. -/
theorem lie_C' (x : VirasoroModel a b) : ⁅x, C a b⁆ = 0 := by
  rw [← lie_skew, lie_C, neg_zero]

/-- The central vector `C` of the model is not zero. -/
theorem C_ne_zero : C a b ≠ 0 := (basis a b).ne_zero (Sum.inr ()) |> (basis_inr a b () ▸ ·)

/-- The vector `L n` of the model is not zero. -/
theorem L_ne_zero (n : ℤ) : L a b n ≠ 0 := (basis a b).ne_zero (Sum.inl n) |> (basis_inl a b n ▸ ·)

/-- The Lie algebra map from the free Lie algebra on the letters `some n`, `none` to the model:
`some n ↦ L n`, `none ↦ C`. -/
def ofFree : FreeLieAlgebra ℂ (Option ℤ) →ₗ⁅ℂ⁆ VirasoroModel a b :=
  FreeLieAlgebra.lift ℂ fun i : Option ℤ => i.elim (C a b) (L a b)

/-- The map `ofFree a b` sends the letter `some n` to `L n`. -/
@[simp]
theorem ofFree_some (n : ℤ) : ofFree a b (FreeLieAlgebra.of ℂ (some n)) = L a b n := by
  simp [ofFree]

/-- The map `ofFree a b` sends the letter `none` to `C`. -/
@[simp]
theorem ofFree_none : ofFree a b (FreeLieAlgebra.of ℂ none) = C a b := by
  simp [ofFree]

/-- The map to the model kills the relator of the letters `some m`, `some n` whose central
coefficient is `γ = δ_{m + n, 0} (a m³ + b m)`. -/
theorem ofFree_relator (m n : ℤ) (γ : ℂ)
    (hγ : γ = if m + n = 0 then a * (m : ℂ) ^ 3 + b * (m : ℂ) else 0) :
    ofFree a b (⁅FreeLieAlgebra.of ℂ (some m), FreeLieAlgebra.of ℂ (some n)⁆ -
      ((m - n : ℤ) : ℂ) • FreeLieAlgebra.of ℂ (some (m + n)) -
      γ • FreeLieAlgebra.of ℂ none) = 0 := by
  subst hγ
  simp only [map_sub, LieHom.map_lie, map_smul, ofFree_some, ofFree_none, lie_L_L]
  abel

/-- The map to the model kills the commutator of the letter `none` with any letter `some n`. -/
theorem ofFree_central (n : ℤ) :
    ofFree a b ⁅FreeLieAlgebra.of ℂ (none : Option ℤ), FreeLieAlgebra.of ℂ (some n)⁆ = 0 := by
  simp only [LieHom.map_lie, ofFree_none, lie_C]

/-- If the map to the model kills a set of elements of the free Lie algebra, it kills the Lie
ideal that they generate. -/
theorem ofFree_eq_zero_of_mem_lieSpan {S : Set (FreeLieAlgebra ℂ (Option ℤ))}
    (hS : ∀ x ∈ S, ofFree a b x = 0) {x : FreeLieAlgebra ℂ (Option ℤ)}
    (hx : x ∈ LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) S) : ofFree a b x = 0 := by
  have h : LieSubmodule.lieSpan ℂ (FreeLieAlgebra ℂ (Option ℤ)) S ≤ (ofFree a b).ker :=
    LieSubmodule.lieSpan_le.mpr fun y hy => (LieHom.mem_ker).mpr (hS y hy)
  exact (LieHom.mem_ker).mp (h hx)

end VirasoroModel

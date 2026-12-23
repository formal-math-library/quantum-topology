/-
Right dual bases of bimodules over a subalgebra and their trace.
-/
import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.Data.DFinsupp.Module
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Right dual bases of bimodules and their trace

An `A`-`Q` bimodule `Y`, seen as a right module over a subalgebra `N ≤ Q`, has a finite right
dual basis when there are elements `y i` and right `N`-linear maps `φ i : Y → N` with
`x = ∑ i, y i (φ i x)`.  For a trace `τ` on `N` the number `∑ i, τ (φ i (y i))` does not depend
on the dual basis: it is the rank of `Y` over `N` with respect to `τ`.

## Main definitions

* `Subfactor.IsRightDualBasis`: finite right dual bases.
* `Subfactor.HasRightRank`: the bimodule has a finite right dual basis of a given trace.
* `Subfactor.leftMatrix`: the matrix `φ i (a x j)` of left multiplication by `a` in a right dual
  basis of an `N`-`N` bimodule.

## Main statements

* `Subfactor.HasRightRank.unique`: the trace of a right dual basis does not depend on it.
* `Subfactor.HasRightRank.congr`, `Subfactor.HasRightRank.dfinsupp`: isomorphic bimodules and
  finite direct sums.
* `Subfactor.exists_simple_decomposition_of_leftMatrix`: minimal orthogonal idempotent matrices
  commuting with the matrices of the left multiplications split the bimodule into simple
  sub-bimodules with scalar endomorphisms, of ranks the traces of the idempotents.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v w

variable {M : Type u} [Ring M] [Algebra ℂ M] {A : Type v} [Ring A] [Algebra ℂ A]
variable (N : Subalgebra ℂ M) {Q : Subalgebra ℂ M} (hNQ : N ≤ Q)

section
variable {Y : Type w} [AddCommGroup Y] [Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) Y]

/-- A finite dual basis of the `A`-`Q` bimodule `Y` as a right module over `N ≤ Q`: elements
`y i` of `Y` and additive maps `φ i : Y → N` with `φ i (x n) = φ i x * n` for `n` in `N` and
`x = ∑ i, y i (φ i x)` for all `x`. Right multiplication by `q` is the action of `1 ⊗ₜ op q`. -/
def IsRightDualBasis {ι : Type*} [Fintype ι] (y : ι → Y) (φ : ι → Y →+ N) : Prop :=
  (∀ (i : ι) (n : N) (x : Y),
      φ i (((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ n) : A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x) = φ i x * n) ∧
    ∀ x : Y, ∑ i, ((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ (φ i x)) : A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • y i = x

/-- The bimodule `Y` has a finite right dual basis over `N` whose trace is `ρ`. -/
def HasRightRank (τ : N →+ ℂ) (Y : Type w) [AddCommGroup Y] [Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) Y]
    (ρ : ℂ) : Prop :=
  ∃ (n : ℕ) (y : Fin n → Y) (φ : Fin n → Y →+ N),
    IsRightDualBasis (A := A) N hNQ y φ ∧ ∑ i, τ (φ i (y i)) = ρ

variable {N hNQ}

/-- A right dual basis indexed by any finite type gives the rank: the sum of the traces of
its diagonal coefficients. -/
theorem IsRightDualBasis.hasRightRank {ι : Type*} [Fintype ι] {y : ι → Y} {φ : ι → Y →+ N}
    (h : IsRightDualBasis (A := A) N hNQ y φ) (τ : N →+ ℂ) :
    HasRightRank (A := A) N hNQ τ Y (∑ i, τ (φ i (y i))) := by
  refine ⟨Fintype.card ι, y ∘ (Fintype.equivFin ι).symm, φ ∘ (Fintype.equivFin ι).symm,
    ⟨fun i n x => h.1 _ n x, fun x => ?_⟩, ?_⟩
  · exact ((Fintype.equivFin ι).symm.sum_comp fun i =>
      ((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ (φ i x)) : A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • y i).trans (h.2 x)
  · exact (Fintype.equivFin ι).symm.sum_comp fun i => τ (φ i (y i))

/-- The trace of a right dual basis does not depend on the basis. -/
theorem HasRightRank.unique {τ : N →+ ℂ} (hτ : ∀ a b : N, τ (a * b) = τ (b * a)) {ρ ρ' : ℂ}
    (h : HasRightRank (A := A) N hNQ τ Y ρ) (h' : HasRightRank (A := A) N hNQ τ Y ρ') :
    ρ = ρ' := by
  obtain ⟨n, y, φ, hb, rfl⟩ := h
  obtain ⟨n', y', φ', hb', rfl⟩ := h'
  have key : ∀ {m m' : ℕ} {z : Fin m → Y} {ψ : Fin m → Y →+ N} {z' : Fin m' → Y}
      {ψ' : Fin m' → Y →+ N}, IsRightDualBasis (A := A) N hNQ z ψ →
      IsRightDualBasis (A := A) N hNQ z' ψ' →
      ∑ i, τ (ψ i (z i)) = ∑ i, ∑ j, τ (ψ i (z' j) * ψ' j (z i)) := by
    intro m m' z ψ z' ψ' hz hz'
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← hz'.2 (z i)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hz.1]
  rw [key hb hb', key hb' hb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => hτ _ _

/-- Isomorphic bimodules have the same rank. -/
theorem HasRightRank.congr {τ : N →+ ℂ} {Y' : Type*} [AddCommGroup Y']
    [Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) Y'] (e : Y ≃ₗ[A ⊗[ℂ] (↥Q)ᵐᵒᵖ] Y') {ρ : ℂ}
    (h : HasRightRank (A := A) N hNQ τ Y ρ) : HasRightRank (A := A) N hNQ τ Y' ρ := by
  obtain ⟨n, y, φ, hb, rfl⟩ := h
  refine ⟨n, fun i => e (y i), fun i => (φ i).comp e.symm.toLinearMap.toAddMonoidHom,
    ⟨fun i a x => ?_, fun x => ?_⟩, ?_⟩
  · show φ i (e.symm _) = φ i (e.symm x) * a
    rw [map_smul, hb.1]
  · show ∑ i, ((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ (φ i (e.symm x))) :
      A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • e (y i) = x
    simp_rw [← map_smul]
    rw [← map_sum, hb.2, LinearEquiv.apply_symm_apply]
  · refine Finset.sum_congr rfl fun i _ => ?_
    show τ (φ i (e.symm (e (y i)))) = τ (φ i (y i))
    rw [LinearEquiv.symm_apply_apply]

/-- The rank of a finite direct sum is the sum of the ranks. -/
theorem HasRightRank.dfinsupp {τ : N →+ ℂ} {m : ℕ} {Z : Fin m → Type*}
    [∀ s, AddCommGroup (Z s)] [∀ s, Module (A ⊗[ℂ] (↥Q)ᵐᵒᵖ) (Z s)] (ρ : Fin m → ℂ)
    (h : ∀ s, HasRightRank (A := A) N hNQ τ (Z s) (ρ s)) :
    HasRightRank (A := A) N hNQ τ (Π₀ s, Z s) (∑ s, ρ s) := by
  choose n y φ hb hρ using h
  have hB : IsRightDualBasis (A := A) N hNQ
      (fun q : Σ s, Fin (n s) => DFinsupp.single q.1 (y q.1 q.2))
      (fun q : Σ s, Fin (n s) => (φ q.1 q.2).comp (DFinsupp.evalAddMonoidHom q.1)) := by
    refine ⟨fun q a x => ?_, fun x => ?_⟩
    · show φ q.1 q.2 ((((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ a) :
        A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • x) q.1) = φ q.1 q.2 (x q.1) * a
      rw [DFinsupp.smul_apply, (hb q.1).1]
    · rw [Fintype.sum_sigma]
      ext t
      rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single t]
      · rw [DFinsupp.finsetSum_apply]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((hb t).2 (x t))
        show (((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ (φ t i (x t))) :
          A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • DFinsupp.single t (y t i)) t = _
        rw [DFinsupp.smul_apply, DFinsupp.single_eq_same]
      · intro s _ hs
        rw [DFinsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        show (((1 : A) ⊗ₜ[ℂ] op (Subalgebra.inclusion hNQ (φ s i (x s))) :
          A ⊗[ℂ] (↥Q)ᵐᵒᵖ) • DFinsupp.single s (y s i)) t = 0
        rw [DFinsupp.smul_apply, DFinsupp.single_eq_of_ne hs.symm, smul_zero]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
  have hR := hB.hasRightRank τ
  have e : ∑ q : Σ s, Fin (n s), τ (((φ q.1 q.2).comp (DFinsupp.evalAddMonoidHom q.1))
      (DFinsupp.single q.1 (y q.1 q.2))) = ∑ s, ρ s := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hρ s]
    refine Finset.sum_congr rfl fun i _ => ?_
    show τ (φ s i ((DFinsupp.single s (y s i)) s)) = τ (φ s i (y s i))
    rw [DFinsupp.single_eq_same]
  rwa [e] at hR

end

section Decomposition

variable {X : Type w} [AddCommGroup X] [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X]
variable {ι : Type*} [Fintype ι]

/-- The matrix of left multiplication by `a` in a right dual basis `x`, `φ` of an `N`-`N`
bimodule: its entries are `φ i (a x j)`. -/
def leftMatrix (x : ι → X) (φ : ι → X →+ ↥N) (a : ↥N) : Matrix ι ι ↥N :=
  Matrix.of fun i j => φ i ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x j)

/-- The endomorphism `y ↦ ∑ i, x i * (q *ᵥ φ y) i` of an `N`-`N` bimodule with a right dual
basis `x`, `φ`, attached to a matrix `q` over `N`. -/
def matrixEnd (x : ι → X) (φ : ι → X →+ ↥N) (q : Matrix ι ι ↥N) : X →+ X :=
  AddMonoidHom.mk'
    (fun y => ∑ i, ((1 : ↥N) ⊗ₜ[ℂ] op (∑ j, q i j * φ j y) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x i)
    (fun y y' => by
      simp only [map_add, mul_add, Finset.sum_add_distrib, op_add, TensorProduct.tmul_add,
        add_smul])

variable {N}

omit [Fintype ι] in
/-- Left and right multiplications on a bimodule commute. -/
theorem tmul_one_smul_comm (a n : ↥N) (y : X) :
    (a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • ((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y =
      ((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • (a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y := by
  rw [smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, op_one, one_mul, mul_one]

variable {x : ι → X} {φ : ι → X →+ ↥N}

namespace IsRightDualBasis

variable (hb : IsRightDualBasis (A := ↥N) N le_rfl x φ)
include hb

/-- The coordinates are right linear. -/
theorem apply_smul (i : ι) (n : ↥N) (y : X) :
    φ i (((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) = φ i y * n :=
  hb.1 i n y

/-- A coordinate of a right combination: `φ i (∑ k, z k * u k) = ∑ k, φ i (z k) * u k`. -/
theorem apply_sum_smul (i : ι) {κ : Type*} (s : Finset κ) (z : κ → X) (u : κ → ↥N) :
    φ i (∑ k ∈ s, ((1 : ↥N) ⊗ₜ[ℂ] op (u k) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • z k) =
      ∑ k ∈ s, φ i (z k) * u k := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => hb.apply_smul i (u k) (z k)

/-- The expansion of an element in a right dual basis. -/
theorem sum_smul_eq (y : X) :
    ∑ i, ((1 : ↥N) ⊗ₜ[ℂ] op (φ i y) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x i = y :=
  hb.2 y

/-- An element with zero coordinates is zero. -/
theorem eq_of_apply_eq {y y' : X} (h : ∀ i, φ i y = φ i y') : y = y' := by
  rw [← hb.sum_smul_eq y, ← hb.sum_smul_eq y']
  exact Finset.sum_congr rfl fun i _ => by rw [h i]

/-- The coordinates of a left multiple: `φ i (a y) = ∑ j, φ i (a x j) * φ j y`. -/
theorem apply_tmul_one_smul (a : ↥N) (y : X) (i : ι) :
    φ i ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
      ∑ j, leftMatrix N x φ a i j * φ j y := by
  conv_lhs => rw [← hb.sum_smul_eq y, Finset.smul_sum]
  rw [Finset.sum_congr rfl fun j _ => tmul_one_smul_comm a (φ j y) (x j),
    hb.apply_sum_smul i]
  rfl

/-- The coordinates of the image under the endomorphism attached to a matrix. -/
theorem apply_matrixEnd (q : Matrix ι ι ↥N) (y : X) (k : ι) :
    φ k (matrixEnd N x φ q y) = ∑ i, φ k (x i) * ∑ j, q i j * φ j y :=
  hb.apply_sum_smul k _ _ _

/-- Right multiplication by a scalar multiple of one is scalar multiplication. -/
theorem apply_complex_smul [Module ℂ X] [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] (i : ι) (c : ℂ)
    (y : X) : φ i (c • y) = c • φ i y := by
  have h : c • y = ((1 : ↥N) ⊗ₜ[ℂ] op (c • (1 : ↥N)) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y := by
    rw [op_smul, op_one, TensorProduct.tmul_smul, ← Algebra.TensorProduct.one_def,
      smul_one_smul]
  rw [h, hb.apply_smul, mul_smul_comm, mul_one]

end IsRightDualBasis

omit [Fintype ι] in
/-- An additive map between bimodules that commutes with the left and the right multiplications
is linear over the enveloping algebra. -/
theorem map_smul_of_tmul {X' : Type*} [AddCommGroup X'] [Module (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X']
    (f : X →+ X')
    (hl : ∀ (a : ↥N) (y : X), f ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
      (a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • f y)
    (hr : ∀ (n : ↥N) (y : X), f (((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
      ((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • f y)
    (r : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (y : X) : f (r • y) = r • f y := by
  induction r using TensorProduct.induction_on with
  | zero =>
    rw [zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) y, zero_smul (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (f y), map_zero]
  | tmul a c =>
    have e : (a ⊗ₜ[ℂ] c : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) =
        (a ⊗ₜ[ℂ] op (1 : ↥N)) * ((1 : ↥N) ⊗ₜ[ℂ] op (unop c)) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, op_one, one_mul, op_unop]
    rw [e, mul_smul, hl, hr, mul_smul]
  | add c d hc hd => rw [add_smul, add_smul, map_add, hc, hd]

/-- The product of two matrices applied to a column, entry by entry. -/
theorem sum_mul_sum_mul (A B : Matrix ι ι ↥N) (u : ι → ↥N) (k : ι) :
    ∑ j, A k j * ∑ l, B j l * u l = ∑ l, (A * B) k l * u l :=
  congrFun (Matrix.mulVec_mulVec u A B) k

/-- **Decomposition along minimal idempotent matrices.** Let `X` be an `N`-`N` bimodule with a
finite right dual basis `x`, `φ`, and let `p s` be finitely many matrices over `N` that commute
with the matrices of the left multiplications, are orthogonal idempotents with sum the matrix of
the identity, and are minimal and generating in the sense of the last two hypotheses. Then `X`
is the internal direct sum of sub-bimodules `P s` that are simple, whose endomorphisms are the
scalars, and that have the right dual basis `(p s) x i`, `φ i`, with trace `∑ i, τ (p s i i)`. -/
theorem exists_simple_decomposition_of_leftMatrix [DecidableEq ι] [Module ℂ X]
    [IsScalarTower ℂ (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X] (hb : IsRightDualBasis (A := ↥N) N le_rfl x φ)
    {m : ℕ} (p : Fin m → Matrix ι ι ↥N)
    (hcomm : ∀ s a, p s * leftMatrix N x φ a = leftMatrix N x φ a * p s)
    (hidem : ∀ s, p s * p s = p s) (horth : ∀ s t, s ≠ t → p s * p t = 0)
    (hsum : ∑ s, p s = leftMatrix N x φ 1) (hne : ∀ s, p s ≠ 0)
    (hmin : ∀ s (c : Matrix ι ι ↥N),
      (∀ a, c * leftMatrix N x φ a = leftMatrix N x φ a * c) → ∃ z : ℂ, p s * c * p s = z • p s)
    (hgen : ∀ s (z : Matrix ι ι ↥N), p s * z = z → z ≠ 0 →
      ∃ (l : ℕ) (a : Fin l → ↥N) (w : Fin l → Matrix ι ι ↥N),
        ∑ k, leftMatrix N x φ (a k) * z * w k = p s)
    (τ : ↥N →+ ℂ) :
    ∃ P : Fin m → Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X, iSupIndep P ∧ ⨆ s, P s = ⊤ ∧
      ∀ s, IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) (P s) ∧
        (∀ f : P s →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] P s, ∃ c : ℂ, f = c • LinearMap.id) ∧
        HasRightRank (A := ↥N) N le_rfl τ (P s) (∑ i, τ (p s i i)) := by
  classical
  have hone : ∀ y : X, ((1 : ↥N) ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y = y := fun y => by
    rw [op_one, ← Algebra.TensorProduct.one_def, one_smul]
  have hQx : ∀ k i, leftMatrix N x φ 1 k i = φ k (x i) := fun k i => by
    show φ k (_ • x i) = _
    rw [hone]
  have hQ : ∀ y k, ∑ j, leftMatrix N x φ 1 k j * φ j y = φ k y := fun y k => by
    rw [← hb.apply_tmul_one_smul 1 y k, hone]
  have hQp : ∀ s, leftMatrix N x φ 1 * p s = p s := fun s => by
    rw [← hsum, Finset.sum_mul, Finset.sum_eq_single s (fun t _ hts => horth t s hts)
      (fun h => absurd (Finset.mem_univ s) h), hidem]
  have hpQ : ∀ s, p s * leftMatrix N x φ 1 = p s := fun s => by
    rw [← hsum, Finset.mul_sum, Finset.sum_eq_single s (fun t _ hts => horth s t (Ne.symm hts))
      (fun h => absurd (Finset.mem_univ s) h), hidem]
  have hcoord : ∀ s y k, φ k (matrixEnd N x φ (p s) y) = ∑ j, p s k j * φ j y := fun s y k => by
    rw [hb.apply_matrixEnd]
    simp only [← hQx]
    rw [sum_mul_sum_mul, hQp]
  have hr : ∀ s (n : ↥N) (y : X),
      matrixEnd N x φ (p s) (((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
        ((1 : ↥N) ⊗ₜ[ℂ] op n : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • matrixEnd N x φ (p s) y := fun s n y => by
    refine hb.eq_of_apply_eq fun k => ?_
    rw [hcoord, hb.apply_smul, hcoord, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hb.apply_smul, mul_assoc]
  have hl : ∀ s (a : ↥N) (y : X),
      matrixEnd N x φ (p s) ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
        (a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • matrixEnd N x φ (p s) y := fun s a y => by
    refine hb.eq_of_apply_eq fun k => ?_
    rw [hcoord, hb.apply_tmul_one_smul]
    simp only [hb.apply_tmul_one_smul, hcoord]
    rw [sum_mul_sum_mul, sum_mul_sum_mul, hcomm]
  let π : Fin m → X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X := fun s =>
    { toFun := matrixEnd N x φ (p s)
      map_add' := map_add _
      map_smul' := fun r y => map_smul_of_tmul _ (hl s) (hr s) r y }
  have hπ : ∀ s y k, φ k (π s y) = ∑ j, p s k j * φ j y := hcoord
  have hππ : ∀ s t y, π s (π t y) = if s = t then π s y else 0 := fun s t y => by
    refine hb.eq_of_apply_eq fun k => ?_
    rw [hπ]
    simp only [hπ]
    rw [sum_mul_sum_mul]
    split_ifs with h
    · subst h
      rw [hidem, hπ]
    · rw [horth s t h, map_zero]
      exact Finset.sum_eq_zero fun l _ => zero_mul _
  have hπsum : ∀ y, ∑ s, π s y = y := fun y => by
    refine hb.eq_of_apply_eq fun k => ?_
    rw [map_sum]
    simp only [hπ]
    rw [Finset.sum_comm, ← hQ y k, ← hsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_apply, Finset.sum_mul]
  let P : Fin m → Submodule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) X := fun s => LinearMap.range (π s)
  have hmem : ∀ s y, y ∈ P s ↔ π s y = y := fun s y => by
    constructor
    · rintro ⟨y', rfl⟩
      rw [hππ, if_pos rfl]
    · intro h
      exact ⟨y, h⟩
  have hzero : ∀ s t, s ≠ t → ∀ y ∈ P t, π s y = 0 := fun s t hst y hy => by
    rw [← (hmem t y).1 hy, hππ, if_neg hst]
  have hind : iSupIndep P := by
    rw [iSupIndep_def]
    intro s
    rw [Submodule.disjoint_def]
    intro y hy hy'
    have hker : (⨆ (t : Fin m) (_ : t ≠ s), P t) ≤ LinearMap.ker (π s) :=
      iSup₂_le fun t hts y hy => LinearMap.mem_ker.2 (hzero s t (Ne.symm hts) y hy)
    rw [← (hmem s y).1 hy]
    exact LinearMap.mem_ker.1 (hker hy')
  have htop : iSup P = ⊤ := by
    rw [eq_top_iff]
    intro y _
    rw [← hπsum y]
    exact Submodule.sum_mem _ fun s _ => Submodule.mem_iSup_of_mem s ⟨y, rfl⟩
  refine ⟨P, hind, htop, fun s => ⟨?_, fun f => ?_, ?_⟩⟩
  · rw [isSimpleModule_iff_toSpanSingleton_surjective]
    constructor
    · obtain ⟨i, j, hij⟩ : ∃ i j, p s i j ≠ 0 := by
        by_contra h
        exact hne s (Matrix.ext fun i j => by_contra fun hij => h ⟨i, j, hij⟩)
      refine ⟨⟨⟨π s (x j), x j, rfl⟩, 0, fun h => hij ?_⟩⟩
      have h1 : π s (x j) = 0 := congrArg Subtype.val h
      have h2 : φ i (π s (x j)) = 0 := by
        rw [h1]
        exact map_zero _
      rw [hπ] at h2
      simp only [← hQx] at h2
      rw [← Matrix.mul_apply, hpQ] at h2
      exact h2
    · rintro ⟨y, hy⟩ hy0 ⟨x', hx'⟩
      have hy1 : π s y = y := (hmem s y).1 hy
      have hx1 : π s x' = x' := (hmem s x').1 hx'
      obtain ⟨i₀, hi₀⟩ : ∃ i₀, φ i₀ y ≠ 0 := by
        by_contra h
        refine hy0 (Subtype.ext (hb.eq_of_apply_eq fun i => ?_))
        rw [by_contra fun hi => h ⟨i, hi⟩]
        exact (map_zero _).symm
      let z : Matrix ι ι ↥N := Matrix.of fun i l => if l = i₀ then φ i y else 0
      have hz1 : p s * z = z := by
        refine Matrix.ext fun i l => ?_
        rw [Matrix.mul_apply]
        show ∑ k, p s i k * (if l = i₀ then φ k y else 0) = if l = i₀ then φ i y else 0
        split_ifs with h
        · rw [← hπ, hy1]
        · exact Finset.sum_eq_zero fun k _ => mul_zero _
      have hz0 : z ≠ 0 := fun h => hi₀ (by
        have := congrFun (congrFun h i₀) i₀
        simpa [z] using this)
      obtain ⟨l, a, w, haw⟩ := hgen s z hz1 hz0
      have hentry : ∀ k i j, (leftMatrix N x φ (a k) * z * w k) i j =
          φ i ((a k ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) * w k i₀ j := by
        intro k i j
        rw [Matrix.mul_apply, Finset.sum_eq_single i₀]
        · rw [Matrix.mul_apply, hb.apply_tmul_one_smul]
          refine congrArg (fun t => t * w k i₀ j) (Finset.sum_congr rfl fun i' _ => ?_)
          show _ * (if i₀ = i₀ then φ i' y else 0) = _
          rw [if_pos rfl]
        · intro j' _ hj'
          rw [Matrix.mul_apply, Finset.sum_eq_zero, zero_mul]
          intro i' _
          show _ * (if j' = i₀ then φ i' y else 0) = 0
          rw [if_neg hj', mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i₀) h
      refine ⟨∑ k, a k ⊗ₜ[ℂ] op (∑ j, w k i₀ j * φ j x'), Subtype.ext ?_⟩
      show (∑ k, a k ⊗ₜ[ℂ] op (∑ j, w k i₀ j * φ j x') : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y = x'
      refine hb.eq_of_apply_eq fun i => ?_
      rw [Finset.sum_smul, map_sum]
      have h3 : ∀ k, φ i ((a k ⊗ₜ[ℂ] op (∑ j, w k i₀ j * φ j x') : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • y) =
          ∑ j, (leftMatrix N x φ (a k) * z * w k) i j * φ j x' := by
        intro k
        have e : (a k ⊗ₜ[ℂ] op (∑ j, w k i₀ j * φ j x') : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) =
            ((1 : ↥N) ⊗ₜ[ℂ] op (∑ j, w k i₀ j * φ j x')) * (a k ⊗ₜ[ℂ] op (1 : ↥N)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, op_one, mul_one]
        rw [e, mul_smul, hb.apply_smul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hentry, mul_assoc]
      rw [Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_comm, ← hx1, hπ, ← haw]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.sum_apply, Finset.sum_mul, hx1]
  · let F : X →ₗ[↥N ⊗[ℂ] (↥N)ᵐᵒᵖ] X := (P s).subtype ∘ₗ f ∘ₗ (π s).rangeRestrict
    have hF : ∀ (y : X) (hy : y ∈ P s), F y = f ⟨y, hy⟩ := fun y hy => by
      have e : (π s).rangeRestrict y = (⟨y, hy⟩ : P s) := Subtype.ext ((hmem s y).1 hy)
      show ((f ((π s).rangeRestrict y) : P s) : X) = _
      rw [e]
    let c : Matrix ι ι ↥N := Matrix.of fun i j => φ i (F (x j))
    have hc : ∀ (y : X) (i : ι), φ i (F y) = ∑ j, c i j * φ j y := fun y i => by
      conv_lhs => rw [← hb.sum_smul_eq y, map_sum]
      simp only [map_smul]
      exact hb.apply_sum_smul i _ _ _
    have hcc : ∀ a, c * leftMatrix N x φ a = leftMatrix N x φ a * c := fun a => by
      refine Matrix.ext fun i l => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      show ∑ j, c i j * φ j ((a ⊗ₜ[ℂ] op (1 : ↥N) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • x l) =
        ∑ j, leftMatrix N x φ a i j * φ j (F (x l))
      rw [← hc, map_smul, hb.apply_tmul_one_smul]
    obtain ⟨z, hz⟩ := hmin s c hcc
    refine ⟨z, LinearMap.ext fun ⟨y, hy⟩ => Subtype.ext (hb.eq_of_apply_eq fun i => ?_)⟩
    have hy1 : π s y = y := (hmem s y).1 hy
    have hfy : π s (f ⟨y, hy⟩ : X) = (f ⟨y, hy⟩ : X) := (hmem s _).1 (f ⟨y, hy⟩).2
    have key : ∀ l, φ l y = ∑ l', p s l l' * φ l' y := fun l => by rw [← hπ, hy1]
    show φ i (f ⟨y, hy⟩ : X) = φ i (z • y)
    rw [hb.apply_complex_smul]
    calc φ i (f ⟨y, hy⟩ : X) = ∑ j, p s i j * φ j (F y) := by rw [← hπ, hF y hy, hfy]
      _ = ∑ j, p s i j * ∑ l, c j l * ∑ l', p s l l' * φ l' y := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hc]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [← key l])
      _ = ∑ l', (p s * c * p s) i l' * φ l' y := by
        simp only [sum_mul_sum_mul]
        rw [Matrix.mul_assoc]
      _ = z • φ i y := by
        rw [hz, key i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l' _ => ?_
        rw [Matrix.smul_apply, smul_mul_assoc]
  · have hB : IsRightDualBasis (A := ↥N) N le_rfl (fun i => (⟨π s (x i), x i, rfl⟩ : P s))
        (fun i => (φ i).comp (P s).subtype.toAddMonoidHom) := by
      refine ⟨fun i n y => hb.1 i n (y : X), fun y => Subtype.ext ?_⟩
      have hy1 : π s (y : X) = y := (hmem s _).1 y.2
      rw [Submodule.coe_sum]
      show ∑ i, ((1 : ↥N) ⊗ₜ[ℂ] op (φ i (y : X)) : ↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) • π s (x i) = (y : X)
      simp only [← map_smul]
      rw [← map_sum, hb.sum_smul_eq, hy1]
    have hR := hB.hasRightRank τ
    have e : ∑ i, τ (((φ i).comp (P s).subtype.toAddMonoidHom) (⟨π s (x i), x i, rfl⟩ : P s)) =
        ∑ i, τ (p s i i) := by
      refine Finset.sum_congr rfl fun i _ => congrArg τ ?_
      show φ i (π s (x i)) = p s i i
      rw [hπ]
      simp only [← hQx]
      rw [← Matrix.mul_apply, hpQ]
    rwa [e] at hR

end Decomposition

end Subfactor

/-
Lattices in coordinate spaces, their tensor products, and the matrices that preserve them.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Ring.Subring.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Lattices in coordinate spaces and the matrices preserving them

Let `A` be a commutative ring and `K` a field that is an `A`-algebra.  A *lattice* here is just an
`A`-submodule `M` of a coordinate space `ι → K`.  This file sets up the vocabulary used in the
proof of the integrality of quantum link invariants:

* `QuantumInvariant.Preserves M T`: the matrix `T` maps `M` into itself;
* `QuantumInvariant.stabilizer M`: the matrices preserving `M`, as a subring;
* `QuantumInvariant.tmul M N`: the tensor product of two lattices, inside the functions on pairs;
* `QuantumInvariant.tpow M n`: the `n`-fold tensor power of a lattice, inside the functions on
  `Fin n → ι`;

and proves that `Preserves M` is stable under the ring operations and multiplication by scalars
coming from `A`.
-/

namespace QuantumInvariant

variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
variable {ι κ : Type*}

/-- The matrix `T` maps the `A`-submodule `M` of the coordinate space `ι → K` into itself. -/
def Preserves [Fintype ι] (M : Submodule A (ι → K)) (T : Matrix ι ι K) : Prop :=
  ∀ x ∈ M, T.mulVec x ∈ M

/-- The tensor product of two `A`-submodules of coordinate spaces, inside the space of functions
on pairs: the `A`-span of the functions `(a, b) ↦ x a * y b` with `x` in the first and `y` in the
second. -/
def tmul (M : Submodule A (ι → K)) (N : Submodule A (κ → K)) : Submodule A (ι × κ → K) :=
  Submodule.span A {z | ∃ x ∈ M, ∃ y ∈ N, z = fun p : ι × κ => x p.1 * y p.2}

/-- The `n`-fold tensor power of an `A`-submodule of a coordinate space, inside the space of
functions on `Fin n → ι`: the `A`-span of the functions `f ↦ ∏ j, x j (f j)` for families `x` of
`n` elements of the submodule. -/
def tpow [Fintype ι] (M : Submodule A (ι → K)) (n : ℕ) : Submodule A ((Fin n → ι) → K) :=
  Submodule.span A {z | ∃ x : Fin n → ι → K, (∀ j, x j ∈ M) ∧ z = fun f => ∏ j, x j (f j)}

section Preserves

variable [Fintype ι] {M : Submodule A (ι → K)}

/-- The identity matrix preserves every lattice. -/
theorem preserves_one [DecidableEq ι] : Preserves M (1 : Matrix ι ι K) := fun x hx => by
  rwa [Matrix.one_mulVec]

/-- The zero matrix preserves every lattice. -/
theorem preserves_zero : Preserves M (0 : Matrix ι ι K) := fun x _ => by
  rw [Matrix.zero_mulVec]
  exact M.zero_mem

/-- A product of matrices preserving a lattice preserves it. -/
theorem Preserves.mul {S T : Matrix ι ι K} (hS : Preserves M S) (hT : Preserves M T) :
    Preserves M (S * T) := fun x hx => by
  rw [← Matrix.mulVec_mulVec]
  exact hS _ (hT x hx)

/-- A sum of matrices preserving a lattice preserves it. -/
theorem Preserves.add {S T : Matrix ι ι K} (hS : Preserves M S) (hT : Preserves M T) :
    Preserves M (S + T) := fun x hx => by
  rw [Matrix.add_mulVec]
  exact M.add_mem (hS x hx) (hT x hx)

/-- The negative of a matrix preserving a lattice preserves it. -/
theorem Preserves.neg {S : Matrix ι ι K} (hS : Preserves M S) : Preserves M (-S) := fun x hx => by
  rw [Matrix.neg_mulVec]
  exact M.neg_mem (hS x hx)

/-- A difference of matrices preserving a lattice preserves it. -/
theorem Preserves.sub {S T : Matrix ι ι K} (hS : Preserves M S) (hT : Preserves M T) :
    Preserves M (S - T) := by
  rw [sub_eq_add_neg]
  exact hS.add hT.neg

/-- A multiple of a matrix preserving a lattice by a scalar coming from `A` preserves it. -/
theorem Preserves.smul {S : Matrix ι ι K} (hS : Preserves M S) (a : A) :
    Preserves M (algebraMap A K a • S) := fun x hx => by
  rw [Matrix.smul_mulVec, algebraMap_smul]
  exact M.smul_mem a (hS x hx)

/-- A multiple of a matrix preserving a lattice by a scalar in the image of `A` preserves it. -/
theorem Preserves.smul_of_mem {S : Matrix ι ι K} (hS : Preserves M S) {c : K}
    (hc : c ∈ (algebraMap A K).range) : Preserves M (c • S) := by
  obtain ⟨a, rfl⟩ := hc
  exact hS.smul a

/-- A power of a matrix preserving a lattice preserves it. -/
theorem Preserves.pow [DecidableEq ι] {S : Matrix ι ι K} (hS : Preserves M S) (m : ℕ) :
    Preserves M (S ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact preserves_one
  | succ m ih => rw [pow_succ]; exact ih.mul hS

/-- The matrices preserving a lattice form a subring of the ring of matrices. -/
def stabilizer [DecidableEq ι] (M : Submodule A (ι → K)) : Subring (Matrix ι ι K) where
  carrier := {T | Preserves M T}
  mul_mem' := fun hS hT => hS.mul hT
  one_mem' := preserves_one
  add_mem' := fun hS hT => hS.add hT
  zero_mem' := preserves_zero
  neg_mem' := fun hS => hS.neg

/-- A matrix lies in the stabilizer of a lattice exactly when it preserves the lattice. -/
theorem mem_stabilizer [DecidableEq ι] {M : Submodule A (ι → K)} {T : Matrix ι ι K} :
    T ∈ stabilizer M ↔ Preserves M T :=
  Iff.rfl

end Preserves

end QuantumInvariant

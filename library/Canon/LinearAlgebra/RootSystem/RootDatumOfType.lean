import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# Root data of the type of a Cartan matrix

A Cartan matrix `C = (aᵢⱼ)` prescribes the integers `⟨αᵢ^∨, αⱼ⟩` for the simple roots and the
simple coroots of a Kac-Moody algebra.  A root datum of type `C` realises these integers in a
pair of lattices in duality: a weight lattice `X` containing the simple roots and a coweight
lattice `Y` containing the simple coroots.

## Main definitions

* `Matrix.RootDatumOfType C X Y`: the root data of type `C` on the lattices `X` and `Y`.
-/

namespace Matrix

variable {I : Type*}

/-- A root datum of type `C` on finitely generated free abelian groups `X` and `Y`, for a Cartan
matrix `C = (aᵢⱼ)` indexed by `I`: a perfect pairing `⟨-, -⟩ : Y × X → ℤ` with two injective
maps `i ↦ αᵢ` from `I` to `X` and `i ↦ αᵢ^∨` from `I` to `Y` such that `⟨αᵢ^∨, αⱼ⟩ = aᵢⱼ` for
all `i` and `j`.

The pairing is bilinear over `ℤ`, and perfect means that it identifies each of `X` and `Y` with
the `ℤ`-dual of the other.

See more: rouquier-2-kac-moody p.33
Convention: the definition is made for every matrix of integers `C`; the source takes `C` to be a Cartan matrix, a condition on `C` alone that the definition does not use. -/
structure RootDatumOfType (C : Matrix I I ℤ) (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] where
  /-- The pairing `⟨-, -⟩ : Y × X → ℤ`. -/
  pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ
  /-- The pairing is perfect. -/
  isPerfPair : pairing.IsPerfPair
  /-- The simple root `αᵢ`. -/
  root : I → X
  /-- The simple coroot `αᵢ^∨`. -/
  coroot : I → Y
  /-- Distinct indices have distinct simple roots. -/
  injective_root : Function.Injective root
  /-- Distinct indices have distinct simple coroots. -/
  injective_coroot : Function.Injective coroot
  /-- The pairing of a simple coroot with a simple root is the entry of `C`. -/
  pairing_coroot_root : ∀ i j, pairing (coroot i) (root j) = C i j

end Matrix

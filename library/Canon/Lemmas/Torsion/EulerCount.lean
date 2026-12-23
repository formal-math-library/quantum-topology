/-
The alternating sum of the dimensions of an acyclic complex of vector spaces.
-/
import Canon.Lemmas.Torsion.Multiplicative
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Euler characteristic of an acyclic complex

In an acyclic chain complex of vector spaces the boundaries are the cycles, so the rank of each
differential is determined by the dimensions of the chain spaces, and the alternating sum of
these dimensions vanishes.

## Main results

* `Torsion.range_d_zero_of_acyclic`, `Torsion.range_d_succ_of_acyclic`: exactness of an acyclic
  complex in terms of the ranges and kernels of its differentials.
* `Torsion.sum_neg_one_pow_finrank_of_acyclic`: the alternating sum of the dimensions of the
  chain spaces of a bounded acyclic complex of finite-dimensional vector spaces is `0`.
-/

open CategoryTheory

namespace Torsion

universe u v

variable {F : Type u} [Field F] {C : ChainComplex (ModuleCat.{v} F) ℕ}

/-- In an acyclic complex every chain of degree `0` is a boundary. -/
theorem range_d_zero_of_acyclic (hC : C.Acyclic) : LinearMap.range (C.d 1 0).hom = ⊤ := by
  rw [eq_top_iff, ← range_iCycles_zero C]
  exact range_iCycles_le_of_acyclic hC 0

/-- In an acyclic complex the boundaries of degree `i + 1` are the chains killed by the
differential. -/
theorem range_d_succ_of_acyclic (hC : C.Acyclic) (i : ℕ) :
    LinearMap.range (C.d (i + 2) (i + 1)).hom = LinearMap.ker (C.d (i + 1) i).hom := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    have h := C.d_comp_d (i + 2) (i + 1) i
    exact congrArg (fun f => f.hom x) h
  · rw [← range_iCycles_succ C i]
    exact range_iCycles_le_of_acyclic hC (i + 1)

/-- **The Euler characteristic of an acyclic complex vanishes.** If the chain spaces of an
acyclic complex of vector spaces are finite-dimensional and vanish above the degree `m`, the
alternating sum of their dimensions is `0`. -/
theorem sum_neg_one_pow_finrank_of_acyclic (hC : C.Acyclic)
    (hfin : ∀ i, Module.Finite F (C.X i)) (m : ℕ) (hm : ∀ i, m < i → Subsingleton (C.X i)) :
    ∑ i ∈ Finset.range (m + 1), (-1 : ℤ) ^ i * (Module.finrank F (C.X i) : ℤ) = 0 := by
  have key : ∀ j, ∑ i ∈ Finset.range (j + 1), (-1 : ℤ) ^ i * (Module.finrank F (C.X i) : ℤ) =
      (-1 : ℤ) ^ j * (Module.finrank F (LinearMap.range (C.d (j + 1) j).hom) : ℤ) := by
    intro j
    induction j with
    | zero => rw [Finset.sum_range_one, range_d_zero_of_acyclic hC, finrank_top]
    | succ j ih =>
      have h1 := (C.d (j + 1) j).hom.finrank_range_add_finrank_ker
      rw [← range_d_succ_of_acyclic hC j] at h1
      rw [Finset.sum_range_succ, ih, ← h1]
      push_cast
      ring
  have hsub := hm (m + 1) (Nat.lt_succ_self m)
  have hbot : LinearMap.range (C.d (m + 1) m).hom = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext x
    rw [Subsingleton.elim x 0, map_zero]
    rfl
  rw [key m, hbot, finrank_bot, Nat.cast_zero, mul_zero]

end Torsion

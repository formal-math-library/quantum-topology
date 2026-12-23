/-
The generators `E_i` of a quantum group of finite type are not zero, and differ from elements
of negative degree.
-/
import Canon.Lemmas.QuantumGroup.GradedDegree
import Canon.Lemmas.QuantumGroup.RMatrix.LongestBraid

/-!
# Separating the generators of `U_q(𝔤)` by their degrees

For a Cartan datum of finite type and a parameter `q` that is not a root of unity, the
generators `E_i` of the quantum group with torus part indexed by the root lattice are not zero.
As `E_i` has degree `α_i` and `F_j K_μ` has degree `-α_j`, this separates `E_i` from the
elements `F_j` and `-F_j K_μ`.

* `Uq.E_ne_zero_of_isFiniteType`: `E_i ≠ 0`.
* `Uq.E_ne_F_of_isFiniteType`: `E_i ≠ F_j`.
* `Uq.E_ne_neg_F_mul_K_of_isFiniteType`: `E_i ≠ -F_j K_μ`.
-/

namespace QuantumGroup

namespace Uq

open Finsupp

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ}

/-- For a Cartan datum of finite type and `q` not a root of unity, the generator `E_i` of the
quantum group on the root lattice is not zero. -/
theorem E_ne_zero_of_isFiniteType (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) : E k q (RootDatum.rootLattice C) i ≠ 0 :=
  (braidWord_take_E_mem_posPart hC hq (C.isReducedWord_singleton i) ⟨0, Nat.succ_pos _⟩).2

omit [Fintype I] in
/-- The simple root `α_i` is not the negative of a simple root. -/
theorem single_one_ne_neg_single_one (i j : I) :
    (single i 1 : I →₀ ℤ) ≠ -single j 1 := by
  intro h
  have h1 := DFunLike.congr_fun h i
  rw [single_eq_same, Finsupp.neg_apply, single_apply] at h1
  split_ifs at h1
  omega

/-- For a Cartan datum of finite type and `q` not a root of unity, `E_i ≠ -F_j K_μ`: the first
is a nonzero element of degree `α_i`, the second has degree `-α_j`. -/
theorem E_ne_neg_F_mul_K_of_isFiniteType (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i j : I) (μ : I →₀ ℤ) :
    E k q (RootDatum.rootLattice C) i ≠
      -(F k q (RootDatum.rootLattice C) j * K k q (RootDatum.rootLattice C) μ) := by
  have hFK := neg_mem (SetLike.mul_mem_graded (F_mem_gradedPart k q (RootDatum.rootLattice C) j)
    (K_mem_gradedPart k q (RootDatum.rootLattice C) μ))
  rw [add_zero] at hFK
  exact ne_of_mem_gradedPart (single_one_ne_neg_single_one i j)
    (E_ne_zero_of_isFiniteType hC hq i) (E_mem_gradedPart k q (RootDatum.rootLattice C) i) hFK

/-- For a Cartan datum of finite type and `q` not a root of unity, `E_i ≠ F_j`: the first is a
nonzero element of degree `α_i`, the second has degree `-α_j`. -/
theorem E_ne_F_of_isFiniteType (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i j : I) : E k q (RootDatum.rootLattice C) i ≠ F k q (RootDatum.rootLattice C) j :=
  ne_of_mem_gradedPart (single_one_ne_neg_single_one i j) (E_ne_zero_of_isFiniteType hC hq i)
    (E_mem_gradedPart k q (RootDatum.rootLattice C) i)
    (F_mem_gradedPart k q (RootDatum.rootLattice C) j)

end Uq

end QuantumGroup

import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.NhdsWithin

/-!
# Integral solutions of homogeneous systems with integral coefficients

A nonnegative real solution of finitely many homogeneous linear equations with integral
coefficients can be replaced by a solution in natural numbers with the same support. This turns a
real matching of pants into one that glues finitely many copies.

## Main results

* `SurfaceSubgroups.Matching.exists_nat_solution`: the natural solution with the same support.
-/

open Finset

namespace SurfaceSubgroups.Matching

/-- A nonnegative solution of a rational system with the same support as a given real one. -/
theorem exists_rat_solution {ι κ : Type*} [Fintype ι] (A : κ → ι → ℤ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hA : ∀ k, ∑ i, (A k i : ℝ) * x i = 0) :
    ∃ y : ι → ℚ, (∀ i, 0 ≤ y i) ∧ (∀ i, y i = 0 ↔ x i = 0) ∧
      ∀ k, ∑ i, (A k i : ℚ) * y i = 0 := by
  classical
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range x)
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range x)
  let b := Module.finBasis ℚ V
  let v : ι → V := fun i => ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩
  let q : ι → Fin (Module.finrank ℚ V) → ℚ := fun i j => b.repr (v i) j
  have hrow : ∀ i, ∑ j, (q i j : ℝ) * (b j : ℝ) = x i := fun i => by
    have h := congrArg V.subtype (b.sum_repr (v i))
    rw [map_sum] at h
    simpa only [map_smul, Submodule.subtype_apply, Rat.smul_def] using h
  have hker : ∀ k, ∀ j, ∑ i, (A k i : ℚ) * q i j = 0 := fun k j => by
    have h : ∑ i, (A k i : ℚ) • v i = (0 : V) := Subtype.ext (by
      simpa [v, Rat.smul_def] using hA k)
    simpa [q, map_sum, Finsupp.finsetSum_apply] using congrArg (fun w => b.repr w j) h
  let U : Set (Fin (Module.finrank ℚ V) → ℝ) :=
    ⋂ i ∈ ({i | x i ≠ 0} : Finset ι), {r | 0 < ∑ j, (q i j : ℝ) * r j}
  have hU : IsOpen U := isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (by fun_prop)
  have hbU : (fun j => (b j : ℝ)) ∈ U := by
    simp only [U, Set.mem_iInter, mem_filter, mem_univ, true_and]
    intro i hi
    show 0 < ∑ j, (q i j : ℝ) * (b j : ℝ)
    rw [hrow]
    exact lt_of_le_of_ne (hx i) (Ne.symm hi)
  obtain ⟨r, hr⟩ := (DenseRange.piMap fun _ : Fin (Module.finrank ℚ V) =>
    (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))).exists_mem_open hU ⟨_, hbU⟩
  have hpos : ∀ i, x i ≠ 0 → (0 : ℚ) < ∑ j, q i j * r j := fun i hi => by
    simp only [U, Set.mem_iInter, mem_filter, mem_univ, true_and] at hr
    have h : 0 < ∑ j, (q i j : ℝ) * (r j : ℝ) := hr i hi
    exact_mod_cast h
  have hzero : ∀ i, x i = 0 → ∑ j, q i j * r j = 0 := fun i hi => by
    have : v i = 0 := Subtype.ext hi
    simp [q, this]
  refine ⟨fun i => ∑ j, q i j * r j, fun i => ?_, fun i => ⟨fun h => ?_, hzero i⟩, fun k => ?_⟩
  · rcases eq_or_ne (x i) 0 with hi | hi
    · exact (hzero i hi).ge
    · exact (hpos i hi).le
  · by_contra hi
    exact (hpos i hi).ne' h
  · simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp [← sum_mul, hker k]

/-- A nonnegative real solution of a homogeneous system with integral coefficients gives a
natural solution with the same support. -/
theorem exists_nat_solution {ι κ : Type*} [Fintype ι] (A : κ → ι → ℤ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hA : ∀ k, ∑ i, (A k i : ℝ) * x i = 0) :
    ∃ N : ι → ℕ, (∀ i, N i = 0 ↔ x i = 0) ∧ ∀ k, ∑ i, A k i * (N i : ℤ) = 0 := by
  classical
  obtain ⟨y, hy, hy0, hyA⟩ := exists_rat_solution A x hx hA
  let D : ℕ := ∏ i, (y i).den
  have hD : D ≠ 0 := prod_ne_zero_iff.2 fun i _ => (y i).den_nz
  let N : ι → ℕ := fun i => (y i).num.natAbs * ∏ j ∈ univ.erase i, (y j).den
  have hN : ∀ i, (N i : ℚ) = D * y i := fun i => by
    have hnum : (((y i).num.natAbs : ℤ) : ℚ) = y i * (y i).den := by
      rw [Int.natAbs_of_nonneg (Rat.num_nonneg.2 (hy i)), Rat.mul_den_eq_num]
    simp only [N, D, ← mul_prod_erase univ _ (mem_univ i), Nat.cast_mul]
    rw [← Int.cast_natCast (y i).num.natAbs, hnum]
    ring
  refine ⟨N, fun i => ?_, fun k => ?_⟩
  · rw [← hy0 i, ← Nat.cast_eq_zero (R := ℚ), hN i]
    simp [hD]
  · have : ((∑ i, A k i * (N i : ℤ) : ℤ) : ℚ) = 0 := by
      push_cast
      simp only [hN, mul_left_comm _ (D : ℚ), ← mul_sum, hyA k, mul_zero]
    exact_mod_cast this

end SurfaceSubgroups.Matching

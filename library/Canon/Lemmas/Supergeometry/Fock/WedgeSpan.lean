import Canon.Lemmas.Supergeometry.Fock.Wedge
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Products of pieces span the exterior algebra

## Main results

* `Fock.span_wedge`: products of pieces from one set with pieces from another one.
* `Fock.linearIndependent_of`: different pieces are linearly independent.
-/

open Module

noncomputable section

namespace Fock

variable {X ι : Type*} [InvolutiveNeg X]

theorem ι_mul_wedge (v : Chain X) (x : ι → X) (L : List ι) : ExteriorAlgebra.ι ℝ v * wedge x L =
    (-1 : ℝ) ^ L.length • (wedge x L * ExteriorAlgebra.ι ℝ v) := by
  induction L with
  | nil => simp [wedge]
  | cons i L ih =>
    have e := eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) v (.of (x i)))
    rw [wedge_cons, ← mul_assoc, e, neg_mul, mul_assoc, ih, mul_smul_comm, List.length_cons,
      pow_succ, mul_neg_one, neg_smul, mul_assoc]

theorem wedge_append_singleton (x : ι → X) (L : List ι) (i : ι) :
    wedge x (L ++ [i]) = (-1 : ℝ) ^ L.length • wedge x (i :: L) := by
  rw [wedge_cons, ι_mul_wedge, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul,
    wedge_append]
  exact congrArg _ (mul_one _)

/-- If two sets contain all pieces up to sign, then the products of pieces from the first one with
pieces from the second one span the exterior algebra. -/
theorem span_wedge {x : ι → X} {I J : Set ι}
    (h : ∀ ξ, ∃ i, (i ∈ I ∨ i ∈ J) ∧ (x i = ξ ∨ x i = -ξ)) : Submodule.span ℝ
      {z | ∃ L M, (∀ i ∈ L, i ∈ I) ∧ (∀ i ∈ M, i ∈ J) ∧ wedge x (L ++ M) = z} = ⊤ := by
  set N := Submodule.span ℝ {z | ∃ L M, (∀ i ∈ L, i ∈ I) ∧ (∀ i ∈ M, i ∈ J) ∧
    wedge x (L ++ M) = z}
  have key {i} (hi : i ∈ I ∨ i ∈ J) :
      N ≤ N.comap (LinearMap.mulLeft ℝ (ExteriorAlgebra.ι ℝ (.of (x i)))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, M, hL, hM, rfl⟩
    rcases hi with hi | hi
    · exact Submodule.subset_span ⟨i :: L, M, List.forall_mem_cons.2 ⟨hi, hL⟩, hM, wedge_cons _ _ _⟩
    · refine (congrArg (· ∈ N) ?_).mpr (Submodule.smul_mem N ((-1 : ℝ) ^ L.length)
        (Submodule.subset_span ⟨L, i :: M, hL, List.forall_mem_cons.2 ⟨hi, hM⟩, rfl⟩))
      rw [LinearMap.mulLeft_apply, wedge_append, wedge_append, wedge_cons, ← mul_assoc, ι_mul_wedge,
        smul_mul_assoc, mul_assoc]
  refine Submodule.eq_top_iff'.2 fun z => ?_
  induction z using induction with
  | one => exact Submodule.subset_span ⟨[], [], by simp, by simp, rfl⟩
  | smul r x hx => exact N.smul_mem r hx
  | add x y hx hy => exact N.add_mem hx hy
  | ι_mul v z hz =>
    refine Chain.apply_mem ((LinearMap.mulRight ℝ z).comp (ExteriorAlgebra.ι ℝ)) (fun ξ => ?_) v
    obtain ⟨i, hi, rfl | e⟩ := h ξ
    · exact key hi hz
    · rw [← neg_neg ξ, ← e, Chain.of_neg, map_neg]
      exact neg_mem (key hi hz)

/-- Different pieces are linearly independent. -/
theorem linearIndependent_of {L : List ι} {x : ι → X}
    (h : L.Pairwise fun i j => x i ≠ x j ∧ x i ≠ -x j) (h' : ∀ i ∈ L, x i ≠ -x i) :
    LinearIndependent ℝ fun i => Chain.of (x (L.get i)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have key := congrArg (Chain.coeff (x (L.get i))) hg
  rw [map_sum, Fintype.sum_eq_single i fun j hj => ?_, map_smul, map_zero,
    Chain.coeff_of_self (h' _ (L.get_mem i)), smul_eq_mul, mul_one] at key
  · exact key
  · rw [List.pairwise_iff_get] at h
    rw [map_smul, smul_eq_mul, mul_eq_zero]
    right
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [Chain.coeff_comm]
      exact Chain.coeff_of_ne (h _ _ hj).1 (h _ _ hj).2
    · exact Chain.coeff_of_ne (h _ _ hj).1 (h _ _ hj).2

/-- Pieces whose product does not vanish are linearly independent. -/
theorem linearIndependent_of_wedge_ne_zero {L : List ι} {x : ι → X} (h : wedge x L ≠ 0) :
    LinearIndependent ℝ fun i => Chain.of (x (L.get i)) := by
  by_contra hn
  have e := congrArg (List.map fun i => ExteriorAlgebra.ι ℝ (Chain.of (x i))) (List.ofFn_get L)
  rw [List.map_ofFn] at e
  refine h ((congrArg List.prod e.symm).trans ((ExteriorAlgebra.ιMulti_apply _).symm.trans ?_))
  exact (ExteriorAlgebra.ιMulti ℝ L.length).map_linearDependent _ hn

/-- A finite-dimensional space has a basis of vectors from any set that spans it. -/
theorem exists_basis_mem {V : Type} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] {s : Set V}
    (h : Submodule.span ℝ s = ⊤) : ∃ (ι : Type) (_ : Fintype ι) (b : Basis ι ℝ V), ∀ i, b i ∈ s :=
  have := Module.Finite.finite_basis (Basis.ofSpan h.ge)
  ⟨_, Fintype.ofFinite _, Basis.ofSpan h.ge, fun i => Basis.ofSpan_subset h.ge ⟨i, rfl⟩⟩

end Fock

end

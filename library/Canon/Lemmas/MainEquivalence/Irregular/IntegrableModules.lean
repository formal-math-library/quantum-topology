/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MainEquivalence.Irregular.ActionFields
import Canon.Lemmas.MainEquivalence.Irregular.LongProducts

/-!
# Weights and nilpotent vectors from functions on the group

Functions on a group are sums of weight vectors for a torus, and long products of simple root
vectors kill them.  So the same holds for an element of a module over the differential operators of
a space with an action if it is killed by all polynomials in the fields that kill finitely many
functions.

## Main results

* `HopfAlgebra.TriangularFrame.exists_weightValue_eq`: polynomials that select a character.
* `HopfAlgebra.TriangularFrame.mem_closure_of_forall_finset`: integral weights.
* `HopfAlgebra.TriangularFrame.exists_forall_prod_smul_eq_zero`: long products kill.
-/

noncomputable section

open DerivedGeometry RootPairing
open HopfAlgebra.PointDerivation (leftInvariant)

universe u

/-- The value of a product of variables. -/
theorem FreeAlgebra.lift_prod_map_ι {k A α : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
    (f : α → A) (w : List α) :
    FreeAlgebra.lift k f (w.map (FreeAlgebra.ι k)).prod = (w.map f).prod := by
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun i _ ↦ FreeAlgebra.lift_ι_apply f i)

namespace HopfAlgebra.TriangularFrame

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X ι Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : RootDatum ι X Y}
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {b : D.Base} (F : TriangularFrame φ b)

variable (k) in
/-- The value of a noncommutative polynomial in additive maps at a character. -/
def weightValue (χ : X) : FreeAlgebra k (X →+ k) →ₐ[k] k :=
  FreeAlgebra.lift k fun l ↦ l χ

/-- Polynomials in the torus act on functions of one weight by their values. -/
theorem lift_torusLie_apply {χ : X} {a : H} (ha : a ∈ functionWeight φ χ)
    (p : FreeAlgebra k (X →+ k)) :
    FreeAlgebra.lift k (fun l ↦ (leftInvariant (torusLie φ l) : H →ₗ[k] H)) p a =
      weightValue k χ p • a := by
  induction p using FreeAlgebra.induction with
  | grade0 r => simp [weightValue]
  | grade1 l =>
    rw [FreeAlgebra.lift_ι_apply, weightValue, FreeAlgebra.lift_ι_apply]
    exact mem_functionWeight.1 ha l
  | mul p q hp hq =>
    rw [map_mul, map_mul, Module.End.mul_apply, hq, map_smul, hp, smul_smul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, LinearMap.add_apply, hp, hq, add_smul]

/-- Polynomials that vanish at finitely many characters kill finitely many functions. -/
theorem exists_finset_forall_lift_torusLie_eq_zero (s : Finset H) : ∃ W : Finset X,
    ∀ p : FreeAlgebra k (X →+ k), (∀ χ ∈ W, weightValue k χ p = 0) → ∀ a ∈ s,
      FreeAlgebra.lift k (fun l ↦ (leftInvariant (torusLie φ l) : H →ₗ[k] H)) p a = 0 := by
  classical
  have key (a : H) : ∃ W : Finset X, ∀ p : FreeAlgebra k (X →+ k),
      (∀ χ ∈ W, weightValue k χ p = 0) →
        FreeAlgebra.lift k (fun l ↦ (leftInvariant (torusLie φ l) : H →ₗ[k] H)) p a = 0 := by
    have ha : a ∈ ⨆ χ, functionWeight φ χ := iSup_functionWeight (φ := φ) ▸ Submodule.mem_top
    induction ha using Submodule.iSup_induction' with
    | mem χ a ha =>
      exact ⟨{χ}, fun p hp ↦ by
        rw [lift_torusLie_apply ha, hp χ (Finset.mem_singleton_self χ), zero_smul]⟩
    | zero => exact ⟨∅, fun p _ ↦ map_zero _⟩
    | add a c _ _ ha hc =>
      obtain ⟨W, hW⟩ := ha
      obtain ⟨W', hW'⟩ := hc
      exact ⟨W ∪ W', fun p hp ↦ by
        rw [map_add, hW p fun χ h ↦ hp χ (Finset.mem_union_left _ h),
          hW' p fun χ h ↦ hp χ (Finset.mem_union_right _ h), add_zero]⟩
  choose W hW using key
  exact ⟨s.biUnion W, fun p hp a ha ↦ hW a p fun χ h ↦ hp χ (Finset.mem_biUnion.2 ⟨a, ha, h⟩)⟩

/-- A polynomial with value one at one character and zero at finitely many others. -/
theorem exists_weightValue_eq [CharZero k] [Module.Free ℤ X] (χ : X) (W : Finset X) :
    ∃ p : FreeAlgebra k (X →+ k),
      weightValue k χ p = 1 ∧ ∀ ψ ∈ W, ψ ≠ χ → weightValue k ψ p = 0 := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨1, map_one _, fun ψ h ↦ (Finset.notMem_empty ψ h).elim⟩
  | insert ψ W _ ih =>
    obtain ⟨p, hp, hp'⟩ := ih
    by_cases h : ψ = χ
    · refine ⟨p, hp, fun ψ' h' hne ↦ hp' ψ' (Finset.mem_of_mem_insert_of_ne h' ?_) hne⟩
      rintro rfl
      exact hne h
    · obtain ⟨l, hl⟩ := FDComod.exists_apply_ne (k := k) h
      refine ⟨p * ((l χ - l ψ)⁻¹ • (FreeAlgebra.ι k l - algebraMap k _ (l ψ))), ?_,
        fun ψ' h' hne ↦ ?_⟩
      · rw [map_mul, hp, one_mul, map_smul, map_sub, AlgHom.commutes, weightValue,
          FreeAlgebra.lift_ι_apply]
        exact inv_mul_cancel₀ (sub_ne_zero.2 (Ne.symm hl))
      · obtain rfl | h' := Finset.mem_insert.1 h'
        · rw [map_mul, map_smul, map_sub, AlgHom.commutes, weightValue, FreeAlgebra.lift_ι_apply]
          simp
        · rw [map_mul, hp' ψ' h' hne, zero_mul]

variable [CharZero k] [Module.Free ℤ X] {R : Type u} [CommRing R] [Algebra k R]
  {P : RightComodule k H R} (hP : P.IsAlgebraCoaction)

section Modules

variable {L : Type*} [AddCommGroup L] [Module (differentialOperators k R) L]

/-- **Integral weights from functions on the group.**  If an element is killed by the operators of
the torus that kill finitely many functions on the group, it is a sum of vectors with integral
weights. -/
theorem mem_closure_of_forall_finset {x : L} {s : Finset H}
    (hs : ∀ p : FreeAlgebra k (X →+ k), (∀ a ∈ s, FreeAlgebra.lift k
      (fun l ↦ (leftInvariant (torusLie φ l) : H →ₗ[k] H)) p a = 0) →
        FreeAlgebra.lift k (fun l ↦ (hP.field (torusLie φ l)).toOperator) p • x = 0) :
    x ∈ AddSubgroup.closure {x : L | ∃ χ : X, ∀ l : X →+ k,
      (hP.field (torusLie φ l)).toOperator • x =
        algebraMap k (differentialOperators k R) (l χ) • x} := by
  classical
  obtain ⟨W, hW⟩ := exists_finset_forall_lift_torusLie_eq_zero (φ := φ) s
  choose p hp hp' using fun χ ↦ exists_weightValue_eq (k := k) χ W
  let T := FreeAlgebra.lift k fun l ↦ (hP.field (torusLie φ l)).toOperator
  have hx : x = ∑ χ ∈ W, T (p χ) • x := by
    have h := hs (1 - ∑ χ ∈ W, p χ) (hW _ fun ψ hψ ↦ ?_)
    · rw [map_sub, map_one, sub_smul, one_smul, sub_eq_zero, map_sum, Finset.sum_smul] at h
      exact h
    · rw [map_sub, map_one, map_sum, Finset.sum_eq_single ψ (fun χ _ h ↦ hp' χ ψ hψ h.symm)
        fun h ↦ (h hψ).elim, hp, sub_self]
  rw [hx]
  refine sum_mem fun χ _ ↦ AddSubgroup.subset_closure ⟨χ, fun l ↦ ?_⟩
  have h := hs ((FreeAlgebra.ι k l - algebraMap k _ (l χ)) * p χ) (hW _ fun ψ hψ ↦ ?_)
  · rw [map_mul, map_sub, FreeAlgebra.lift_ι_apply, AlgHom.commutes, mul_smul, sub_smul,
      sub_eq_zero] at h
    exact h
  · rw [map_mul]
    by_cases hχ : ψ = χ
    · rw [map_sub, AlgHom.commutes, weightValue, FreeAlgebra.lift_ι_apply, hχ]
      simp
    · rw [hp' χ ψ hψ hχ, mul_zero]

/-- **Nilpotent root vectors from functions on the group.**  If an element is killed by the
operators of the simple root vectors that kill finitely many functions on the group, then long
products of these vectors kill it. -/
theorem exists_forall_prod_smul_eq_zero {x : L} {s : Finset H}
    (hs : ∀ p : FreeAlgebra k b.support, (∀ a ∈ s, FreeAlgebra.lift k F.functionRep.e p a = 0) →
      FreeAlgebra.lift k (fun i ↦ (hP.field (F.e i)).toOperator) p • x = 0) :
    ∃ N : ℕ, ∀ w : List b.support, N ≤ w.length →
      (w.map fun i ↦ (hP.field (F.e i)).toOperator).prod • x = 0 := by
  choose N hN using F.exists_forall_prod_e_eq_zero
  refine ⟨s.sup N, fun w hw ↦ ?_⟩
  have h := hs (w.map (FreeAlgebra.ι k)).prod fun a ha ↦ ?_
  · rwa [FreeAlgebra.lift_prod_map_ι] at h
  · rw [FreeAlgebra.lift_prod_map_ι]
    exact hN a w ((Finset.le_sup ha).trans hw)

end Modules

end HopfAlgebra.TriangularFrame

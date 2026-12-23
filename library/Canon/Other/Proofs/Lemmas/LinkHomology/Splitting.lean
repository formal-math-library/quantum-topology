import Canon.Other.Proofs.LinkHomology.Subcomplex
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Splittings of complexes with acyclic summands

If a complex is the direct sum of subcomplexes all but one of which are acyclic, then every cycle
is homologous to one in the remaining summand, and a cycle of that summand which bounds does so
inside it.
-/

namespace Canon.LinkHomology

open LinearMap

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {d : M →ₗ[R] M}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {X : κ → Submodule R M}

/-- The components of an element in an internal direct sum of finitely many submodules. -/
theorem exists_sum_eq_of_isInternal (h : DirectSum.IsInternal X) (x : M) :
    ∃ e : ∀ k, X k, ∑ k, (e k).1 = x := by
  classical
  obtain ⟨v, rfl⟩ := h.surjective x
  refine ⟨fun k => v k, ?_⟩
  rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DFinsupp.sum_eq_sum_fintype _ (fun _ => rfl)]
  rfl

theorem eq_of_sum_eq_of_isInternal (h : DirectSum.IsInternal X) {e e' : ∀ k, X k}
    (he : ∑ k, (e k).1 = ∑ k, (e' k).1) (k : κ) : e k = e' k := by
  classical
  have key : DFinsupp.equivFunOnFintype.symm e = DFinsupp.equivFunOnFintype.symm e' := by
    refine h.injective ?_
    rw [DirectSum.coeAddMonoidHom_eq_dfinsuppSum, DirectSum.coeAddMonoidHom_eq_dfinsuppSum,
      DFinsupp.sum_eq_sum_fintype _ (fun _ => rfl), DFinsupp.sum_eq_sum_fintype _ (fun _ => rfl)]
    exact he
  exact congrFun (DFinsupp.equivFunOnFintype.symm.injective key) k

/-- If all summands but `k₀` are acyclic, every cycle differs from a cycle in the summand `k₀` by
a boundary. -/
theorem exists_cycle_add_boundary (h : DirectSum.IsInternal X) (hd : ∀ k, (X k).map d ≤ X k)
    (k₀ : κ) (hac : ∀ k, k ≠ k₀ → IsAcyclicSubcomplex d (X k)) {x : M} (hx : d x = 0) :
    ∃ z ∈ X k₀, d z = 0 ∧ ∃ y, x = z + d y := by
  obtain ⟨e, rfl⟩ := exists_sum_eq_of_isInternal h x
  have hcyc : ∀ k, d (e k).1 = 0 := fun k => by
    have := eq_of_sum_eq_of_isInternal h
      (e := fun k => ⟨d (e k).1, hd k (Submodule.mem_map_of_mem (e k).2)⟩) (e' := 0)
      (by simpa [map_sum] using hx) k
    exact congrArg Subtype.val this
  have hb : ∀ k, ∃ y, (e k).1 = (if k = k₀ then (e k).1 else 0) + d y := by
    intro k
    by_cases hk : k = k₀
    · exact ⟨0, by simp [hk]⟩
    · obtain ⟨y, -, hy⟩ := (hac k hk).le ⟨(e k).2, mem_ker.2 (hcyc k)⟩
      exact ⟨y, by simp [hk, hy]⟩
  choose y hy using hb
  refine ⟨(e k₀).1, (e k₀).2, hcyc k₀, ∑ k, y k, ?_⟩
  calc ∑ k, (e k).1 = ∑ k, ((if k = k₀ then (e k).1 else 0) + d (y k)) :=
        Finset.sum_congr rfl fun k _ => hy k
    _ = _ := by simp [Finset.sum_add_distrib, map_sum]

/-- A boundary in one summand is the differential of an element of that summand. -/
theorem exists_mem_of_eq_boundary (h : DirectSum.IsInternal X) (hd : ∀ k, (X k).map d ≤ X k)
    (k₀ : κ) {z : M} (hz : z ∈ X k₀) {y : M} (hy : d y = z) : ∃ y' ∈ X k₀, d y' = z := by
  obtain ⟨e, rfl⟩ := exists_sum_eq_of_isInternal h y
  refine ⟨(e k₀).1, (e k₀).2, ?_⟩
  have := eq_of_sum_eq_of_isInternal h
    (e := fun k => ⟨d (e k).1, hd k (Submodule.mem_map_of_mem (e k).2)⟩)
    (e' := Pi.single k₀ ⟨z, hz⟩) ?_ k₀
  · rw [Pi.single_eq_same] at this
    exact congrArg Subtype.val this
  · rw [Fintype.sum_eq_single (f := fun k => ((Pi.single k₀ ⟨z, hz⟩ : ∀ k, X k) k).1) k₀
      (fun k hk => by simp [Pi.single_eq_of_ne hk]), Pi.single_eq_same]
    rw [map_sum] at hy
    exact hy

end Canon.LinkHomology

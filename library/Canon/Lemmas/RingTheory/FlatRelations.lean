import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Membership in extended ideals over a flat algebra

Two consequences of the equational criterion for flatness.

## Main results

* `Module.Flat.exists_eq_sum_of_mul_mem_map`: in a flat `R`-algebra, if `r * z` lies in the
  extension of an ideal `I` then `z` is a combination of elements `a` of `R` with `r * a ∈ I`.
* `Module.Flat.mem_smul_ker`: the kernel of a map onto a flat module is pure.
-/

namespace Module.Flat

section Algebra

variable {R V : Type*} [CommRing R] [CommRing V] [Algebra R V]

/-- In a flat algebra, an element with a multiple in an extended ideal is a combination of elements
with this property. -/
theorem exists_eq_sum_of_mul_mem_map [Module.Flat R V] {I : Ideal R} {r : R} {z : V}
    (h : algebraMap R V r * z ∈ I.map (algebraMap R V)) :
    ∃ (n : ℕ) (a : Fin n → R) (y : Fin n → V),
      z = ∑ j, a j • y j ∧ ∀ j, r * a j ∈ I := by
  have h' : r • z ∈ I • Submodule.span R (Set.range (id : V → V)) := by
    rw [Set.range_id, Submodule.span_univ, Ideal.smul_top_eq_map]
    rwa [Algebra.smul_def]
  rw [Submodule.mem_ideal_smul_span_iff_exists_sum] at h'
  obtain ⟨a, ha, h'⟩ := h'
  have h' : ∑ v : a.support, a v • (v : V) = r • z := by
    rw [← h', Finsupp.sum]
    exact Finset.sum_coe_sort a.support fun v => a v • v
  have key : ∑ i : Option a.support,
      (i.elim r fun v => -a v : R) • (i.elim z fun v => v : V) = 0 := by
    rw [Fintype.sum_option]
    simp only [Option.elim, neg_smul, Finset.sum_neg_distrib, h', add_neg_cancel]
  obtain ⟨n, b, y, hx, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun i : Option a.support => (i.elim r fun v => -a v : R))
    (x := fun i => (i.elim z fun v => v : V)) key
  refine ⟨n, b none, y, hx none, fun j => ?_⟩
  have := hb j
  rw [Fintype.sum_option] at this
  simp only [Option.elim] at this
  rw [eq_neg_of_add_eq_zero_left this]
  exact neg_mem (sum_mem fun v _ => I.mul_mem_right _ (neg_mem (ha v)))

end Algebra

/-- A kernel of a map onto a flat module is pure. -/
theorem mem_smul_ker {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] [Module.Flat R N] {π : M →ₗ[R] N} (hπ : Function.Surjective π) {I : Ideal R}
    {z : M} (hz : π z = 0) (h : z ∈ I • (⊤ : Submodule R M)) : z ∈ I • LinearMap.ker π := by
  rw [← Submodule.span_univ, ← Set.range_id, Submodule.mem_ideal_smul_span_iff_exists_sum] at h
  obtain ⟨a, ha, h⟩ := h
  have h : ∑ i : a.support, a i • (i : M) = z := by
    rw [← h, Finsupp.sum]
    exact Finset.sum_coe_sort a.support fun v => a v • v
  have key : ∑ i : a.support, a i • π i = 0 := by
    rw [← hz, ← h, map_sum]
    simp only [map_smul]
  obtain ⟨n, b, y, hx, hb⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero key
  choose y' hy' using fun j => hπ (y j)
  have : z = ∑ i : a.support, a i • ((i : M) - ∑ j, b i j • y' j) := by
    simp only [smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, hb, zero_smul, Finset.sum_const_zero, sub_zero]
    exact h.symm
  rw [this]
  refine sum_mem fun i _ => Submodule.smul_mem_smul (ha i) ?_
  simp [LinearMap.mem_ker, hx i, hy']

end Module.Flat

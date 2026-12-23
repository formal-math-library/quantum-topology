import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-!
# Integrally closed domains with algebraically closed field of fractions

Monic polynomials over an integrally closed domain with algebraically closed field of fractions
split, and they have no further roots in larger domains.
-/

universe u v w

open Polynomial

namespace StatementNotions

/-- A monic polynomial over an integrally closed domain with algebraically closed field of fractions
splits. -/
theorem IsIntegrallyClosed.splits_of_isAlgClosed (V : Type u) (K : Type v) [CommRing V] [IsDomain V]
    [Field K] [Algebra V K] [IsFractionRing V K] [IsIntegrallyClosed V] [IsAlgClosed K] {f : V[X]}
    (hf : f.Monic) : f.Splits := by
  refine Splits.of_splits_map_of_injective (IsFractionRing.injective V K) (IsAlgClosed.splits _)
    fun a ha => ?_
  exact IsIntegrallyClosed.algebraMap_eq_of_integral ⟨f, hf, by
    rw [← eval_map]
    exact isRoot_of_mem_roots ha⟩

/-- Roots of monic polynomials over an integrally closed domain `V` with algebraically closed field
of fractions in domains over `V` come from roots in `V`. -/
theorem IsIntegrallyClosed.exists_isRoot_algebraMap_eq (V : Type u) (K : Type v) [CommRing V]
    [IsDomain V] [Field K] [Algebra V K] [IsFractionRing V K] [IsIntegrallyClosed V]
    [IsAlgClosed K] {D : Type w} [CommRing D] [IsDomain D] [Algebra V D] {f : V[X]} (hf : f.Monic)
    {x : D} (hx : aeval x f = 0) : ∃ a, f.IsRoot a ∧ algebraMap V D a = x := by
  rw [(splits_of_isAlgClosed V K hf).eq_prod_roots_of_monic hf, map_multiset_prod,
    Multiset.map_map] at hx
  obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 hx)
  exact ⟨a, isRoot_of_mem_roots ha, (sub_eq_zero.1 (by simpa using h)).symm⟩

end StatementNotions

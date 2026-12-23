import Canon.Lemmas.MainEquivalence.HighestParts.LeviArcs
import Canon.Lemmas.MainEquivalence.ParabolicComodules.CellForms
import Canon.Lemmas.Unicity.Density

/-!
# General translates of vectors over a semilocal ring

Let `V` be an irreducible representation of a connected algebraic group over an algebraically closed
field and `ξ` a nonzero form on it.  A vector of `V` over a semilocal ring that vanishes at none of
its closed points has a translate, by a point over the field, on which `ξ` is invertible.

## Main results

* `MainEquivalence.exists_isUnit_sum_pointHom_coeffMap`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra PositiveGradedBialgebra
open FDComod (coeffMap)

namespace MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [IsDomain H] {V : FDComod k H} [Simple V] {ξ : V →ₗ[k] k}

/-- **General translates of a vector without zeros** have an invertible coordinate. -/
theorem exists_isUnit_sum_pointHom_coeffMap {v : V} (hξ : ξ v ≠ 0) {S : Type*} [CommRing S]
    [Algebra k S] [Finite (MaximalSpectrum S)] {w : Fin (Module.finrank k V) → S}
    (hw : Ideal.span (Set.range w) = ⊤) : ∃ g : Points k H k,
      IsUnit (∑ i, pointHom g (coeffMap V ξ (Module.finBasis k V i)) • w i) := by
  have := Fintype.ofFinite (MaximalSpectrum S)
  have hex (m : MaximalSpectrum S) : ∃ f : S →ₗ[k] k, (∀ s ∈ m.1, f s = 0) ∧ ∃ i, f (w i) ≠ 0 := by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.not_subset.1 fun h => m.2.ne_top
      (top_le_iff.1 (hw.ge.trans (Ideal.span_le.2 h)))
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (x := Ideal.Quotient.mk m.1 (w i))
      (mt Ideal.Quotient.eq_zero_iff_mem.1 hi)
    refine ⟨f ∘ₗ (Ideal.Quotient.mkₐ k m.1).toLinearMap, fun s hs => ?_, i, ?_⟩
    · exact (congrArg f (Ideal.Quotient.eq_zero_iff_mem.2 hs)).trans (map_zero f)
    · exact hf.trans_ne one_ne_zero
  choose f hfm i hi using hex
  have h0 (m) : coeffMap V ξ (∑ i, f m (w i) • Module.finBasis k V i) ≠ 0 := fun h => by
    have h1 := injective_coeffMap (V := V) (ξ := ξ) (v := v) (fun h => hξ (by
      rw [← FDComod.counit_coeffMap, h, map_zero])) (h.trans (map_zero _).symm)
    exact hi m (Fintype.linearIndependent_iff.1 (Module.finBasis k V).linearIndependent _ h1 (i m))
  obtain ⟨g, hg⟩ := Unicity.exists_algHom_apply_ne_zero (k := k)
    (Finset.prod_ne_zero_iff.2 fun m (_ : m ∈ Finset.univ) => h0 m)
  refine ⟨Points.ofAlgHom k H g, by_contra fun hu => ?_⟩
  obtain ⟨m, hm, hmem⟩ := exists_max_ideal_of_mem_nonunits hu
  rw [map_prod, Finset.prod_ne_zero_iff] at hg
  refine hg ⟨m, hm⟩ (Finset.mem_univ _) ?_
  have h := hfm ⟨m, hm⟩ _ hmem
  rw [map_sum] at h ⊢
  rw [map_sum, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

end MainEquivalence

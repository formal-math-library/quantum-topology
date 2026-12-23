import Canon.Lemmas.SatakeTheory.HiggsCovectors.ConstantTangents

/-!
# Tangent vectors of subgroups

Tangent vectors of an algebraic group over a field, with values in an algebra, are combinations of
constant ones.  So an additive map vanishes on the tangent vectors of a subgroup if it vanishes on
the multiples of the constant ones.

## Main results

* `HopfAlgebra.span_tangentBaseChange`
* `SatakeTheory.MainEquivalence.eq_zero_of_forall_smul_constTangent`
-/

noncomputable section

universe u

open HopfAlgebra

/-- **Tangent vectors of an algebraic group** with values in an algebra are combinations of those
over the field. -/
theorem HopfAlgebra.span_tangentBaseChange {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.FiniteType k H] (R : Type*) [CommRing R] [Algebra k R] :
    Submodule.span R (Set.range fun v : tangentSpace k H k ↦
      tangentBaseChange (Algebra.ofId k R) v) = ⊤ := by
  classical
  refine eq_top_iff.2 fun v _ ↦ ?_
  let B := Module.Basis.ofVectorSpace k R
  obtain ⟨s, hs⟩ := ‹Algebra.FiniteType k H›.out
  let part (j) : tangentSpace k H k := ⟨B.coord j ∘ₗ v.1, fun a b ↦ by
    simp only [LinearMap.comp_apply, v.2 a b, ← Algebra.smul_def, mul_comm (v.1 a), map_add,
      map_smul, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring⟩
  let J := s.biUnion fun a ↦ (B.repr (v.1 a)).support
  have hJ (a : H) : (B.repr (v.1 a)).support ⊆ J := by
    have ha : a ∈ Algebra.adjoin k (s : Set H) := hs ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Finset.subset_biUnion_of_mem (fun a ↦ (B.repr (v.1 a)).support) hx
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, tangentSpace_apply_one, smul_zero, map_zero]
      exact Finset.empty_subset _
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      exact Finsupp.support_add.trans (Finset.union_subset hx hy)
    | mul x y _ _ hx hy =>
      rw [v.2, mul_comm (v.1 x), ← Algebra.smul_def, ← Algebra.smul_def, map_add, map_smul,
        map_smul]
      exact Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_smul.trans hy)
        (Finsupp.support_smul.trans hx))
  have h : v = ∑ j ∈ J, B j • tangentBaseChange (Algebra.ofId k R) (part j) := by
    refine Subtype.ext (LinearMap.ext fun a ↦ ?_)
    rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    conv_lhs => rw [← B.linearCombination_repr (v.1 a), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (hJ a) _ (by simp)]
    exact Finset.sum_congr rfl fun j _ ↦ (Algebra.smul_def _ _).trans (mul_comm _ _)
  rw [h]
  exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

namespace SatakeTheory.MainEquivalence

variable {k H H' R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [Algebra.FiniteType k H'] [CommRing R] [Algebra k R] {M : Type*}
  [AddCommGroup M] (θ : tangentSpace k H R →+ M)

/-- An additive map vanishes on the tangent vectors of a subgroup if it vanishes on the multiples of
the constant ones. -/
theorem eq_zero_of_forall_smul_constTangent (π : H →ₐc[k] H')
    (h : ∀ (r : R) (ξ : PointDerivation k H),
      (∀ a, π a = 0 → PointDerivation.toForm k H ξ a = 0) → θ (r • constTangent R ξ) = 0)
    {v : tangentSpace k H R} {v' : tangentSpace k H' R} (hv : ∀ a, v.1 a = v'.1 (π a)) :
    θ v = 0 := by
  have hπ (a : H) : Coalgebra.counit (R := k) (π a) = Coalgebra.counit (R := k) a :=
    CoalgHomClass.counit_comp_apply π a
  let c (S : Type u) [CommRing S] [Algebra k S] (w : tangentSpace k H' S) : tangentSpace k H S :=
    ⟨w.1 ∘ₗ (π : H →ₐ[k] H').toLinearMap, fun a b ↦ by
      have h := w.2 (π a) (π b)
      rw [hπ, hπ, ← map_mul] at h
      exact h⟩
  suffices key : ∀ r : R, θ (r • c R v') = 0 by
    convert key 1
    exact (one_smul R (c R v')).symm ▸ Subtype.ext (LinearMap.ext hv)
  have hv' : v' ∈ Submodule.span R (Set.range fun v : tangentSpace k H' k ↦
      tangentBaseChange (Algebra.ofId k R) v) := (span_tangentBaseChange R).ge Submodule.mem_top
  clear hv
  induction hv' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, rfl⟩ := hx
    exact fun r ↦ h r ((pointTangent k H).symm (c k w)) fun a ha ↦
      (congrArg w.1 ha).trans (map_zero w.1)
  | zero => exact fun r ↦ (congrArg θ (smul_zero r)).trans (map_zero θ)
  | add x y _ _ hx hy =>
    exact fun r ↦ (congrArg θ (smul_add r (c R x) (c R y))).trans
      ((map_add θ _ _).trans (by rw [hx, hy, add_zero]))
  | smul s x _ hx => exact fun r ↦ (congrArg θ (smul_smul r s (c R x))).trans (hx _)

end SatakeTheory.MainEquivalence

end

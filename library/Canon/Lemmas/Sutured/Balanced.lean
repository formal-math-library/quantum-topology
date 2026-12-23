/-
The boundary of a balanced sutured manifold.
-/
import Canon.Sutured.Basic

/-!
# The boundary of a balanced sutured manifold

## Main results

* `Sutured.SuturedManifold.IsBalanced.tori_eq_empty`: there are no tori
* `Sutured.SuturedManifold.IsBalanced.exists_mem_connectedComponent`: every component reaches both
  sides of the sutures
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.SuturedManifold

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A balanced sutured manifold has no tori. -/
theorem IsBalanced.tori_eq_empty (hγ : γ.IsBalanced) : γ.tori = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have hxb : x ∈ (𝓡∂ 3).boundary M := γ.boundary_eq.superset (Or.inl (Or.inr hx))
  obtain ⟨y, hy, hyA⟩ := hγ.2.2 x hxb
  have hA : IsClosed γ.annuli := isClosed_iUnion_of_finite fun i =>
    ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_Icc.preimage continuous_snd) fun p hp => ⟨mem_univ _, hp⟩).image
      (γ.collar i).contMDiff.continuous |>.isClosed
  have hdisj : ∀ z ∈ γ.tori, z ∉ γ.rPlus ∪ γ.rMinus ∪ γ.annuli := fun z hz h => by
    rcases h with h | h
    · exact disjoint_left.1 γ.disjoint_tori hz h
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (γ.disjoint_tori_collar i) hz (mem_range_self p)
  have hcover : (𝓡∂ 3).boundary M ⊆ γ.tori ∪ (γ.rPlus ∪ γ.rMinus ∪ γ.annuli) := fun z hz => by
    rw [γ.boundary_eq] at hz
    rcases hz with ((h | h) | h) | h
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inl h
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, rfl⟩))
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
    γ.tori _ γ.isClosed_tori ((γ.isClosed_rPlus.union γ.isClosed_rMinus).union hA)
    ((connectedComponentIn_subset _ x).trans hcover) ⟨x, mem_connectedComponentIn hxb, hx⟩
    ⟨y, hy, Or.inr hyA⟩
  exact hdisj z hz hz'

/-- In a balanced sutured manifold every component reaches both sides. -/
theorem IsBalanced.exists_mem_connectedComponent (hγ : γ.IsBalanced) (z : M) :
    (∃ b ∈ connectedComponent z, b ∈ γ.rMinus) ∧ ∃ b ∈ connectedComponent z, b ∈ γ.rPlus := by
  obtain ⟨x, hxz, hx⟩ := hγ.1 z
  obtain ⟨y, hy, hyA⟩ := hγ.2.2 x hx
  obtain ⟨i, ⟨s, t⟩, -, rfl⟩ := mem_iUnion.1 hyA
  have hyz : γ.collar i (s, t) ∈ connectedComponent z :=
    connectedComponent_eq hxz ▸
      isPreconnected_connectedComponentIn.subset_connectedComponent
        (mem_connectedComponentIn hx) hy
  have hline : ∀ r, γ.collar i (s, r) ∈ connectedComponent z := fun r =>
    connectedComponent_eq hyz ▸
      (isPreconnected_range ((γ.collar i).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id))).subset_connectedComponent
          (mem_range_self t) (mem_range_self r)
  exact ⟨⟨_, hline (-1), (γ.mem_rMinus_iff i (s, -1)).2 le_rfl⟩,
    _, hline 1, (γ.mem_rPlus_iff i (s, 1)).2 le_rfl⟩

end Sutured.SuturedManifold

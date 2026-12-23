/-
Cochains of an end and the boundary of a fundamental chain on them.
-/
import Canon.Lemmas.Duality.Oriented.EndLagrangian.Basic
import Canon.Lemmas.AlgebraicTopology.ChainPush

/-!
# Cochains on an end, and Stokes' formula there

A cochain of the manifold `M` at infinity spreads over the band of the end.  The boundary of a
fundamental chain of the complement of the band is small for a cover of the band by two open sets
when the chain is; on such a chain a cochain which is a cocycle on each of the two sets takes the
value zero exactly if its restriction takes the value zero on a small fundamental chain of `M`,
for a connected `M`.

## Main definitions

* `TopologicalFour.SolvableAlgebraic.endSpread`: a cochain spread over the band.

## Main results

* `TopologicalFour.SolvableAlgebraic.linearCombination_boundary_eq_zero_iff`.
-/

open Set AlgebraicTopology Topology CategoryTheory Simplicial Opposite

noncomputable section

namespace TopologicalFour.SolvableAlgebraic

variable {M X : Type} [TopologicalSpace M] [TopologicalSpace X] {β : C(ℝ × M, X)} {q : ℕ}

/-- A cochain of `M` spread over the band of the end, by zero on the simplices outside. -/
def endSpread (β : C(ℝ × M, X)) (η : singularCochain M ℚ q) : singularCochain X ℚ q :=
  Function.extend (singularSimplexMap q (End.negIncl β))
    (singularCochainMap ℚ ℚ q End.negProj η) 0

section Spread

variable (hβ : IsOpenEmbedding β)

include hβ

/-- On the negative half a spread cochain is the pull-back along the projection. -/
theorem singularCochainMap_endSpread (η : singularCochain M ℚ q) :
    singularCochainMap ℚ ℚ q (End.negIncl β) (endSpread β η) =
      singularCochainMap ℚ ℚ q End.negProj η :=
  funext fun τ => (singularSimplexMap_injective q (f := End.negIncl β)
    (hβ.isEmbedding.comp IsEmbedding.subtypeVal).injective).extend_apply _ 0 τ

/-- A simplex in the band comes from the negative half. -/
theorem exists_singularSimplexMap_negIncl_eq {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌}
    (hσ : ∀ t, SingularSimplex.toMap σ t ∈ End.band β) :
    ∃ τ, singularSimplexMap q (End.negIncl β) τ = σ := by
  have hemb : IsEmbedding (End.negIncl β) := hβ.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : ∀ t, SingularSimplex.toMap σ t ∈ range (End.negIncl β) := fun t => by
    obtain ⟨p, hp, hpt⟩ := hσ t
    exact ⟨⟨p, hp⟩, hpt⟩
  refine ⟨SingularSimplex.ofMap
    ⟨fun t => hemb.toHomeomorph.symm ⟨SingularSimplex.toMap σ t, hr t⟩, by fun_prop⟩,
    SingularSimplex.ext_toMap fun t => ?_⟩
  rw [toMap_singularSimplexMap, ContinuousMap.comp_apply, SingularSimplex.toMap_ofMap]
  exact congrArg Subtype.val
    (hemb.toHomeomorph.apply_symm_apply ⟨SingularSimplex.toMap σ t, hr t⟩)

/-- A cochain which pulls back to zero on the negative half vanishes on the band. -/
theorem isVanishingOn_band {ψ : singularCochain X ℚ q}
    (h : singularCochainMap ℚ ℚ q (End.negIncl β) ψ = 0) : IsVanishingOn ψ (End.band β) :=
  fun σ hσ => by
    obtain ⟨τ, rfl⟩ := exists_singularSimplexMap_negIncl_eq hβ hσ
    exact congrFun h τ

/-- On the band the coboundary commutes with spreading. -/
theorem isVanishingOn_singularCoboundary_endSpread (η : singularCochain M ℚ q) :
    IsVanishingOn (singularCoboundary ℚ X ℚ q (endSpread β η) -
      endSpread β (singularCoboundary ℚ M ℚ q η)) (End.band β) := by
  refine isVanishingOn_band hβ ?_
  rw [map_sub, singularCochainMap_singularCoboundary, singularCochainMap_endSpread hβ,
    singularCochainMap_endSpread hβ, singularCochainMap_singularCoboundary, sub_self]

/-- A spread cochain vanishes off the part of the band over a set off which the cochain
vanishes. -/
theorem isVanishingOn_endSpread {η : singularCochain M ℚ q} {S : Set M}
    (hη : IsVanishingOn η Sᶜ) :
    IsVanishingOn (endSpread β η) (β '' (Iio 0 ×ˢ S))ᶜ := fun σ hσ => by
  by_cases h : ∃ τ, singularSimplexMap q (End.negIncl β) τ = σ
  · obtain ⟨τ, rfl⟩ := h
    rw [endSpread, (singularSimplexMap_injective q (f := End.negIncl β)
      (hβ.isEmbedding.comp IsEmbedding.subtypeVal).injective).extend_apply]
    refine hη _ fun t ht => ?_
    rw [toMap_singularSimplexMap] at ht
    refine hσ t ?_
    rw [toMap_singularSimplexMap]
    exact ⟨(SingularSimplex.toMap τ t).1, ⟨(SingularSimplex.toMap τ t).2.1, ht⟩, rfl⟩
  · exact Function.extend_apply' _ _ σ h

end Spread

/-- The part of the end over a closed set, up to a height, is closed. -/
theorem isClosed_end_prod (hβ : IsOpenEmbedding β)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (a : ℝ) {S : Set M} (hS : IsClosed S) :
    IsClosed (β '' (Iic a ×ˢ S)) := by
  have h : β '' (Iic a ×ˢ S) = β '' (Iic a ×ˢ univ) \ β '' (univ ×ˢ Sᶜ) := by
    rw [← image_sdiff hβ.injective]
    congr 1
    ext p
    simp
  rw [h]
  exact (hclosed a).sdiff (hβ.isOpenMap _ (isOpen_univ.prod hS.isOpen_compl))

/-- A compact set misses a far part of the end. -/
theorem exists_disjoint_far (hβ : IsOpenEmbedding β)
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) {C : Set X} (hC : IsCompact C) :
    ∃ T ≤ 0, Disjoint (β '' (Iio T ×ˢ univ)) C := by
  obtain ⟨T, hT⟩ := ((hβ.isInducing.isCompact_preimage' (hC.inter_right (hclosed 0))
    (inter_subset_right.trans (image_subset_range _ _))).image continuous_fst).bddBelow
  refine ⟨min T 0, min_le_right _ _, disjoint_left.2 ?_⟩
  rintro _ ⟨p, ⟨hp, -⟩, rfl⟩ hpC
  have hp' : p.1 < min T 0 := hp
  have := hT ⟨p, ⟨hpC, ⟨p, ⟨(hp'.le.trans (min_le_right _ _) : p.1 ≤ 0), mem_univ _⟩, rfl⟩⟩, rfl⟩
  linarith [min_le_left T 0]

variable [T2Space M] [CompactSpace M] [PreconnectedSpace M] [T2Space X] {n : ℕ}
  {O : singularChain M n → M → Prop} {O' : singularChain X (n + 1) → X → Prop}

/-- **Stokes' formula on the end.**  For open sets `A`, `B` covering the band, a cochain which is
a cocycle on each of them in the band, and a fundamental chain of the complement of the band
whose boundary is small: the value on this boundary is zero exactly if the value on a small
fundamental chain of the connected manifold `M` is zero. -/
theorem linearCombination_boundary_eq_zero_iff (hO : IsOrientation O) (hO' : IsOrientation O')
    (hn : n ≠ 0) (hβ : IsOpenEmbedding β) (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (End.band β)ᶜ) {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : End.band β ⊆ A ∪ B) {Θ : singularCochain X ℚ n}
    (hΘA : IsVanishingOn (singularCoboundary ℚ X ℚ n Θ) (End.band β ∩ A))
    (hΘB : IsVanishingOn (singularCoboundary ℚ X ℚ n Θ) (End.band β ∩ B))
    {z : singularChain X (n + 1)} (hz : IsOrientedFundamentalChain O' (End.band β)ᶜ z)
    {x y : singularChain X n} (hx : x ∈ singularChainsIn X A n) (hy : y ∈ singularChainsIn X B n)
    (hxy : singularChainBoundary X (n + 1) z = x + y) {z₁ z₂ : singularChain M n}
    (hz₁ : z₁ ∈ singularChainsIn M (End.slice β (-1) ⁻¹' A) n)
    (hz₂ : z₂ ∈ singularChainsIn M (End.slice β (-1) ⁻¹' B) n)
    (hM : IsOrientedFundamentalChain O univ (z₁ + z₂)) :
    Finsupp.linearCombination ℤ Θ (singularChainBoundary X (n + 1) z) = 0 ↔
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ n (End.slice β (-1)) Θ) (z₁ + z₂) =
        0 := by
  have hband : IsOpen (End.band β) := hβ.isOpenMap _ (isOpen_Iio.prod isOpen_univ)
  -- a cocycle on the band with the same values on small simplices
  obtain ⟨Θ', hd, hA', hB'⟩ := exists_isVanishingOn_coboundary_union (R := ℚ)
    (hband.inter hA) (hband.inter hB) Θ hΘA hΘB
  rw [← inter_union_distrib_left, inter_eq_left.2 hAB] at hd
  have hzband : singularChainBoundary X (n + 1) z ∈ singularChainsIn X (End.band β) n := by
    have h := hz.1
    rwa [compl_compl] at h
  have hsmall : Finsupp.linearCombination ℤ Θ (singularChainBoundary X (n + 1) z) =
      Finsupp.linearCombination ℤ Θ' (singularChainBoundary X (n + 1) z) := by
    rw [eq_comm, ← sub_eq_zero, ← linearCombination_sub_cochain]
    obtain ⟨u, hu, v, hv, huv⟩ :=
      Submodule.mem_sup.1 (mem_sup_inter_of_eq_add hzband hx hy hxy)
    rw [← huv, map_add, hA'.linearCombination_eq_zero hu, hB'.linearCombination_eq_zero hv,
      add_zero]
  have hslice : ∀ v, End.slice β (-1) v ∈ End.band β := fun v =>
    ⟨(-1, v), ⟨by simp, mem_univ _⟩, rfl⟩
  set i := End.slice β (-1)
  have hω : singularCochainMap ℚ ℚ n i Θ' ∈ singularCocyclesB ℚ M ℚ n := by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary]
    funext σ
    exact hd _ fun t => by
      rw [toMap_singularSimplexMap]
      exact hslice _
  have hM' : Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ n i Θ) (z₁ + z₂) =
      Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ n i Θ') (z₁ + z₂) := by
    rw [eq_comm, ← sub_eq_zero, ← linearCombination_sub_cochain, ← map_sub, map_add,
      ((hA'.singularCochainMap ℚ i).mono fun v hv => ⟨hslice v, hv⟩).linearCombination_eq_zero hz₁,
      ((hB'.singularCochainMap ℚ i).mono fun v hv => ⟨hslice v, hv⟩).linearCombination_eq_zero hz₂,
      add_zero]
  -- move to the slice and apply the factor
  obtain ⟨c, hc, hcz⟩ := End.exists_cycle hβ hz
  obtain ⟨μ, hμ, hμ0, hkey⟩ := End.exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  have hval : Finsupp.linearCombination ℤ Θ' (singularChainBoundary X (n + 1) z) =
      Finsupp.linearCombination ℤ (scaleCochain μ (singularCochainMap ℚ ℚ n i Θ'))
        (z₁ + z₂) := by
    rw [← hkey _ hω _ hM, linearCombination_singularCochainMap_eq, ← singularChainPush_comp, ← hcz]
    exact (End.linearCombination_push_negIncl hd hc).symm
  obtain ⟨m, hm, hμm⟩ : ∃ m : ℚ, m ≠ 0 ∧ ∀ v, μ v = m := by
    cases isEmpty_or_nonempty M with
    | inl h => exact ⟨1, one_ne_zero, isEmptyElim⟩
    | inr h =>
      obtain ⟨v⟩ := h
      exact ⟨μ v, hμ0 v, fun w => hμ.apply_eq_of_preconnectedSpace w v⟩
  have hscale : scaleCochain μ (singularCochainMap ℚ ℚ n i Θ') =
      m • singularCochainMap ℚ ℚ n i Θ' := funext fun σ => by
    rw [scaleCochain, hμm]
    rfl
  rw [hsmall, hM', hval, hscale, linearCombination_smul_cochain, smul_eq_mul, mul_eq_zero,
    or_iff_right hm]

end TopologicalFour.SolvableAlgebraic

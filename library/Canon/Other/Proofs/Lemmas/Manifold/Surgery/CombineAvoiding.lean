import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgeryCombine
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPreimage
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ThinGluing

/-!
# A further component pulled back off the link

If surgery on a component in a surgered manifold follows surgery on a link, and the component
misses the new cores and the image of a point, then squeezed tubes of both give one surgery on
the link with one more component, whose tubes avoid that point.

## Main results

* `Canon.IsFramedSurgeryGluing.exists_combine_avoiding`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N P : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [T2Space N] [LocallyCompactSpace N]
  [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P] [ChartedSpace E3 P]
  [IsManifold (𝓡 3) ∞ P] {o : ManifoldOrientation (𝓡 3) M} {o₁ : ManifoldOrientation (𝓡 3) N}
  {o₂ : ManifoldOrientation (𝓡 3) P}

/-- Surgery on a link and then on a component that misses the new cores and the image of a point
is surgery on a link with one more component and with tubes that avoid the point. -/
theorem IsFramedSurgeryGluing.exists_combine_avoiding {κ ι : Type*} (e : κ ⊕ Unit ≃ ι)
    {τ : κ → Circle × ℂ → M} {σ : κ → Circle × ℂ → N} {ψ : M → N}
    (h₁ : IsFramedSurgeryGluing o o₁ τ σ ψ) {T : Unit → Circle × ℂ → N}
    {σ₂ : Unit → Circle × ℂ → P} {φ : N → P} (h₂ : IsFramedSurgeryGluing o₁ o₂ T σ₂ φ) {p : M}
    (hp : ∀ k q, τ k q ≠ p)
    (hT : coreCircle (T ()) ⊆ ((⋃ k, coreCircle (σ k)) ∪ {ψ p})ᶜ) :
    ∃ (T' : ι → Circle × ℂ → M) (σ' : ι → Circle × ℂ → P),
      IsFramedSurgeryGluing o o₂ T' σ' (φ ∘ ψ) ∧ (∀ i q, T' i q ≠ p) ∧
      (∀ k z, σ' (e (.inl k)) (z, 0) = φ (σ k (z, 0))) ∧
      ∀ z, σ' (e (.inr ())) (z, 0) = σ₂ () (z, 0) := by
  have := h₁.link.finite
  -- a compact neighbourhood of the component off the new cores and the point
  have hcl : IsClosed ((⋃ k, coreCircle (σ k)) ∪ {ψ p}) :=
    ((isCompact_iUnion fun k => isCompact_range ((h₁.newTube_isOpenEmbedding k).continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed).union isClosed_singleton
  obtain ⟨Q, hQ, hTQ, hQsub⟩ := exists_compact_between
    (isCompact_range ((h₂.link.tube ()).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))) hcl.isOpen_compl hT
  obtain ⟨ε, hε, hlS, hεW, -⟩ := h₂.link.exists_squeeze (W := fun _ => interior Q)
    (fun _ => isOpen_interior) fun _ => hTQ
  have h₂' := h₂.comp_squeeze hε hlS
  obtain ⟨T₀, hT₀, hT₀U, hψT₀⟩ := h₁.exists_preimageTube (h₂'.link.tube ())
    ((hεW ()).trans ((interior_subset.trans hQsub).trans
      (compl_subset_compl.2 subset_union_left)))
  -- the tubes of the link are squeezed off what lies over the neighbourhood
  set U : Set M := (⋃ k, coreCircle (τ k))ᶜ
  have hQV : Q ⊆ ψ '' U := fun y hy => h₁.image_compl.ge fun h => hQsub hy (.inl h)
  have hemb : IsOpenEmbedding (U.domRestrict ψ) := by
    have hl : IsLocalHomeomorph (U.domRestrict ψ) :=
      (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ).2
        ((IsLocalDiffeomorphOn.isLocalHomeomorphOn (s := U)
          fun x => h₁.isLocalDiffeomorphAt x.2).comp
          (h₁.isOpen_compl_core.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn)
          fun x _ => x.2)
    exact hl.isOpenEmbedding_of_injective fun a b e => Subtype.ext (h₁.injOn a.2 b.2 e)
  set R : Set M := Subtype.val '' ((U.domRestrict ψ) ⁻¹' Q)
  have hR : IsClosed R := ((hemb.isInducing.isCompact_preimage' hQ fun y hy => by
    obtain ⟨x, hx, rfl⟩ := hQV hy
    exact ⟨⟨x, hx⟩, rfl⟩).image continuous_subtype_val).isClosed
  obtain ⟨δ, hδ, hlT, hδW, hδc⟩ := h₁.link.exists_squeeze (W := fun _ => Rᶜ)
    (fun _ => hR.isOpen_compl) fun k x hx hxR => by
      obtain ⟨q, -, rfl⟩ := hxR
      exact q.2 (mem_iUnion.2 ⟨k, hx⟩)
  set τ' : κ → Circle × ℂ → M := fun k =>
    τ k ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze (δ k) q.2)
  have h₁' := h₁.comp_squeeze hδ hlT
  have hT₀R : range T₀ ⊆ R := by
    rintro _ ⟨q, rfl⟩
    refine ⟨⟨T₀ q, hT₀U (mem_range_self q)⟩, ?_, rfl⟩
    show (ψ ∘ T₀) q ∈ Q
    rw [hψT₀]
    exact interior_subset (hεW () (mem_range_self q))
  have hlink : IsFramedLinkTubes o (Sum.elim τ' fun _ : Unit => T₀) := by
    refine
      { tube := ?_
        disjoint := ?_
        finite := inferInstance }
    · rintro (k | k)
      · exact hlT.tube k
      · exact hT₀
    · rintro (k | k) (l | l) hne
      · exact hlT.disjoint fun h => hne (congrArg _ h)
      · exact disjoint_left.2 fun x hx hx' => hδW k hx (hT₀R hx')
      · exact disjoint_left.2 fun x hx hx' => hδW l hx' (hT₀R hx)
      · exact absurd rfl hne
  have hall := (h₁'.combine hlink (τ' := fun _ : Unit => T₀) (by
    rw [show (fun _ : Unit => ψ ∘ T₀) =
      fun b => T b ∘ fun q : Circle × ℂ => (q.1, BorromeanTubes.squeeze (ε b) q.2) from
        funext fun _ => hψT₀]
    exact h₂')).reindex e.symm
  refine ⟨_, _, hall, fun i q => ?_, fun k z => ?_, fun z => ?_⟩
  · rw [comp_apply]
    rcases e.symm i with k | k
    · exact hp k _
    · intro hq
      have hQm : ψ (T₀ q) ∈ Q := by
        rw [← comp_apply (f := ψ), hψT₀]
        exact interior_subset (hεW () (mem_range_self q))
      exact hQsub hQm (.inr (congrArg ψ hq))
  · simp [BorromeanTubes.squeeze_zero]
  · simp [BorromeanTubes.squeeze_zero]

end Canon

end

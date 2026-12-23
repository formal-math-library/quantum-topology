import Canon.Lemmas.Links3.Proofs.Manifold.TransverseSurfaces
import Canon.Lemmas.Links3.Proofs.Manifold3.MovedSets
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Least
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Moved
import Canon.Published3.Manifold.MinimalPosition

/-!
# Positions with the fewest circles

The uniqueness of torus decompositions is proved with a moved copy of a union of tori that meets
another union of tori in the fewest circles.  Such copies are those in minimal position in the
official sense: the circles are the components of the intersection.

## Main results

* `Published3.Links.LeastPosition.card_connectedComponents`: the circles are the components.
* `Published3.Links.LeastPosition.isLeastPosition_iff`
-/

open Function Manifold Set NormalSurfaces.TorusUniqueness
open scoped Manifold ContDiff Topology

namespace Published3.Links.LeastPosition

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- A movement can be undone. -/
theorem isMovedTo_symm [T2Space M] {A B : Set M} (h : IsMovedTo univ A B) :
    IsMovedTo univ B A := by
  obtain ⟨K, ψ, hK, hU, hI, hfix, hs, h0, rfl⟩ := h
  have hfix' : ∀ t, ∀ x ∉ K, (ψ t).symm x = x := fun t x hx =>
    (ψ t).injective (((ψ t).apply_symm_apply x).trans (hfix t hx).symm)
  refine ⟨K, fun t => (ψ t).symm, hK, hU, hI, hfix', fun p => ?_, ?_, ?_⟩
  · by_cases hp : p.2 ∈ K
    · refine contMDiffAt_symm_family hs (hI ?_)
      by_contra hn
      have h1 : ψ p.1 ((ψ p.1).symm p.2) = (ψ p.1).symm p.2 := hfix p.1 hn
      rw [(ψ p.1).apply_symm_apply] at h1
      exact hn (h1 ▸ hp)
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hK.isClosed.isOpen_compl.mem_nhds hp)] with q hq
      exact hfix' q.1 q.2 hq
  · show (ψ 0).symm = _
    rw [h0]
    rfl
  · exact (ψ 1).toEquiv.symm_image_image A

/-- A diffeomorphism carries a two-sided surface to a two-sided surface if the image lies in the
interior. -/
theorem isSmoothTwoSidedSurface_image {S : Set M} (hS : Canon.IsSmoothTwoSidedSurface S)
    (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (hi : φ '' S ⊆ (𝓡∂ 3).interior M) :
    Canon.IsSmoothTwoSidedSurface (φ '' S) := by
  obtain ⟨hcl, U, f, hU, hf, hSU, hreg⟩ := hS
  have himg : ∀ A : Set M, φ '' A = φ.symm ⁻¹' A := fun A => φ.toEquiv.image_eq_preimage_symm A
  refine ⟨?_, φ.symm ⁻¹' U, f ∘ φ.symm, hU.preimage φ.symm.continuous,
    hf.comp φ.symm.contMDiff.contMDiffOn subset_rfl, ?_, ?_⟩
  · rw [himg]
    exact hcl.preimage φ.symm.continuous
  · rw [himg, hSU]
    rfl
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, -, hv⟩ := hreg x hx
    refine ⟨mfderiv (𝓡∂ 3) (𝓡∂ 3) φ x v, fun hb => absurd hb
      (((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hi ⟨x, hx, rfl⟩)), fun h => hv ?_⟩
    have hxU : φ.symm (φ x) ∈ U := by
      rw [φ.symm_apply_apply]
      exact (hSU.subset hx).1
    have hls := (hf.comp φ.symm.contMDiff.contMDiffOn subset_rfl).contMDiffAt
      ((hU.preimage φ.symm.continuous).mem_nhds hxU)
    have hd := (hls.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((φ.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show (f ∘ φ.symm) ∘ φ = f from funext fun z => congrArg f (φ.symm_apply_apply z)] at hd
    rw [hd.mfderiv]
    exact h

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]

/-- The circles in which transverse surfaces meet are the components of the intersection. -/
theorem card_connectedComponents {S B : Set M} (h : IsTransverse S B) :
    ENat.card (ConnectedComponents ↥(S ∩ B)) = (Canon.circlesIn (S ∩ B)).ncard := by
  obtain ⟨⟨X⟩, hcirc⟩ := h.exists_crossing
  have hcap : S ∩ B ∩ Canon.manifoldInterior 3 M = S ∩ B :=
    inter_eq_left.2 fun x hx => mem_manifoldInterior (h.subset_left hx.1)
  have key (c : Set M) (hc : c ∈ Canon.circlesIn (S ∩ B)) (p : ↥(S ∩ B)) (hp : p.1 ∈ c) :
      Subtype.val '' connectedComponent p = c := by
    have hsub : c ⊆ S ∩ B := let ⟨_, _, _, h⟩ := hc; h
    have hclopen : IsClopen (Subtype.val ⁻¹' c : Set ↥(S ∩ B)) := by
      have h1 := X.isClopen_of_mem_circlesIn h.hasPlaneCharts (hcap.symm ▸ hc)
      exact h1.preimage (f := fun q : ↥(S ∩ B) => ⟨q.1, hcap.ge q.2⟩)
        (continuous_subtype_val.subtype_mk _)
    have hpre : IsPreconnected (Subtype.val ⁻¹' c : Set ↥(S ∩ B)) :=
      Topology.IsInducing.subtypeVal.isPreconnected_image.1 <| by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 hsub]
        exact Canon.isPreconnected_of_mem_circlesIn hc
    rw [(hclopen.connectedComponent_subset hp).antisymm (hpre.subset_connectedComponent hp),
      Subtype.image_preimage_coe, inter_eq_right.2 hsub]
  let F : ConnectedComponents ↥(S ∩ B) → Set M := fun c =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
  have hF (p : ↥(S ∩ B)) : F p = Subtype.val '' connectedComponent p :=
    congrArg (Subtype.val '' ·) connectedComponents_preimage_singleton
  have hinj : Injective F := fun c d hcd => singleton_injective
    (ConnectedComponents.surjective_coe.preimage_injective
      (Subtype.val_injective.image_injective hcd))
  have hrange : range F = Canon.circlesIn (S ∩ B) := by
    ext c
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨γ, hγ, hp, hsub⟩ := hcirc p p.2
      have hc : range γ ∈ Canon.circlesIn (S ∩ B) := ⟨γ, hγ, rfl, hsub⟩
      rwa [hF, key _ hc p hp]
    · intro hc
      obtain ⟨x, hx⟩ := Canon.nonempty_of_mem_circlesIn hc
      have hsub : c ⊆ S ∩ B := let ⟨_, _, _, h⟩ := hc; h
      exact ⟨((⟨x, hsub hx⟩ : ↥(S ∩ B)) : ConnectedComponents ↥(S ∩ B)),
        (hF _).trans (key c hc _ hx)⟩
  rw [h.finite_circlesIn.cast_ncard_eq, ← hrange, ← image_univ, hinj.encard_image, encard_univ]

/-- **Positions with the fewest circles.**  A set is a moved copy of `B₀` that is transverse to `S`
and meets it in the fewest circles exactly when it is a moved copy in minimal position with `S`, and
both are two-sided. -/
theorem isLeastPosition_iff {S B₀ B : Set M} : IsLeastPosition S B₀ B ↔
    IsMovedTo univ B₀ B ∧ AreInMinimalPosition (𝓡∂ 3) S B ∧
      Canon.IsSmoothTwoSidedSurface S ∧ Canon.IsSmoothTwoSidedSurface B := by
  have hoff (h : M → M) : Export.IsIsotopicToIdOff (𝓡∂ 3) (univ ∩ (𝓡∂ 3).interior M)ᶜ h ↔
      Export.IsIsotopicToIdOff (𝓡∂ 3) ((𝓡∂ 3).boundary M) h := by
    rw [univ_inter, ModelWithCorners.compl_interior]
  constructor
  · rintro ⟨hmov, ht, hmin⟩
    obtain ⟨ht', hS, hB⟩ := TransverseSurfaces.isTransverse_iff.1 ht
    refine ⟨hmov, ⟨ht', fun h hh hth => ?_⟩, hS, hB⟩
    have hmov' : IsMovedTo univ B (h '' B) :=
      isMovedTo_iff_exists_isIsotopicToIdOff.2 ⟨h, (hoff h).2 hh, rfl⟩
    obtain ⟨φ, hφ⟩ := hmov'.exists_diffeomorph
    have hB' : Canon.IsSmoothTwoSidedSurface (h '' B) := hφ ▸ isSmoothTwoSidedSurface_image hB φ
      (hφ.subset.trans hth.subset_interior)
    have ht'' := TransverseSurfaces.isTransverse_iff.2 ⟨hth, hS, hB'⟩
    rw [card_connectedComponents ht, card_connectedComponents ht'']
    exact Nat.cast_le.2 (hmin _ (hmov.trans hmov') ht'')
  · rintro ⟨hmov, ⟨ht, hmin⟩, hS, hB⟩
    have ht' := TransverseSurfaces.isTransverse_iff.2 ⟨ht, hS, hB⟩
    refine ⟨hmov, ht', fun B' hB' hth => ?_⟩
    obtain ⟨h, hh, rfl⟩ :=
      isMovedTo_iff_exists_isIsotopicToIdOff.1 ((isMovedTo_symm hmov).trans hB')
    have := hmin h ((hoff h).1 hh) (TransverseSurfaces.isTransverse_iff.1 hth).1
    rw [card_connectedComponents ht', card_connectedComponents hth] at this
    exact Nat.cast_le.1 this

end Published3.Links.LeastPosition

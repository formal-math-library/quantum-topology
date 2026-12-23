import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Manifold3.TorusDecomposition.Proofs.Crossing
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Reduced
import Canon.Manifold3.TorusDecomposition.Proofs.Matching
import Canon.Manifold3.TorusDecomposition.Proofs.SlideParallel

/-!
# Minimal decompositions are carried onto each other

The second family is moved to meet the first in essential annuli.  Then it misses the first, and
the tori are slid onto those of the first one at a time.

## Main results

* `NormalSurfaces.TorusUniqueness.carried_of_minimal`.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [ConnectedSpace M]

/-- Two minimal decompositions whose tori not in common miss each other are carried
onto each other. -/
theorem carried_of_disjoint (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hleast' : ∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hd : Disjoint (⋃₀ (𝒯 \ 𝒯')) (⋃₀ 𝒯')) :
    ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
      range g = ⋃₀ 𝒯' := by
  by_cases hne : 𝒯 = 𝒯'
  · exact ⟨Subtype.val, .refl _, hne ▸ Subtype.range_coe⟩
  obtain ⟨T, hT, T', hT', W, hW, hint, hdisj⟩ :=
    exists_matching_step hM hirr h h' hleast hleast' hne hd
  have hfin : ((𝒯 ∪ 𝒯') \ {T, T'}).Finite :=
    ((TorusFamily.finite h).union (TorusFamily.finite h')).sdiff
  have hopen : IsOpen (⋃₀ ((𝒯 ∪ 𝒯') \ {T, T'}))ᶜ := (hfin.isCompact_sUnion fun S hS =>
    hS.1.elim (fun hS => TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hS))
      fun hS => TorusFamily.isCompact
        (TorusFamily.isIncompressibleTorus_of_mem h' hS)).isClosed.isOpen_compl
  obtain ⟨K, ψ, -, hKU, -, hfix, hψ, h0, h1⟩ := exists_isMovedTo_of_parallel
    (TorusFamily.isIncompressibleTorus_of_mem h' hT'.1)
    (TorusFamily.isIncompressibleTorus_of_mem h hT.1) hW hint hopen
    (subset_compl_iff_disjoint_right.2 hdisj)
  have hkeep : ∀ R ∈ 𝒯', R ≠ T' → ψ 1 '' R = R := fun R hR hne' => by
    have hR' : R ∈ (𝒯 ∪ 𝒯') \ {T, T'} := ⟨.inr hR, fun e => e.elim
      (fun e => hT.2 (e ▸ hR)) fun e => hne' e⟩
    have : EqOn (ψ 1) id R := (hfix 1).mono fun x hx hxK => hKU hxK ⟨R, hR', hx⟩
    rw [this.image_eq, image_id]
  have hnew : image (ψ 1) '' 𝒯' = insert T (𝒯' \ {T'}) := by
    ext R
    constructor
    · rintro ⟨P, hP, rfl⟩
      by_cases e : P = T'
      · exact .inl (e ▸ h1)
      · exact .inr (by rw [hkeep P hP e]; exact ⟨hP, e⟩)
    · rintro (rfl | ⟨hR, hne'⟩)
      · exact ⟨T', hT'.1, h1⟩
      · exact ⟨R, hR, hkeep R hR hne'⟩
  obtain ⟨h'', hleast''⟩ := TorusFamily.minimal_image (ψ 1) h' hleast'
  have hd'' : Disjoint (⋃₀ (𝒯 \ image (ψ 1) '' 𝒯')) (⋃₀ (image (ψ 1) '' 𝒯')) := by
    rw [hnew, disjoint_sUnion_left]
    intro R hR
    rw [disjoint_sUnion_right]
    rintro P (rfl | ⟨hP, -⟩)
    · exact TorusFamily.pairwiseDisjoint h hR.1 hT.1 fun e => hR.2 (.inl e)
    · have hR' : R ∈ 𝒯 \ 𝒯' := ⟨hR.1, fun hR' => hR.2
        (.inr ⟨hR', fun e => hT'.2 (e ▸ hR.1)⟩)⟩
      exact hd.mono (subset_sUnion_of_mem hR') (subset_sUnion_of_mem hP)
  exact TorusFamily.carried_trans
    (carried_of_disjoint hM hirr h h'' hleast hleast'' hd'')
    (TorusFamily.carried_symm (TorusFamily.carried_of_family ψ hψ h0
      (image_sUnion (f := ψ 1) (s := 𝒯'))))
termination_by 𝒯.ncard - (𝒯 ∩ 𝒯').ncard
decreasing_by
  have hlt : (𝒯 ∩ 𝒯').ncard < (𝒯 ∩ image (ψ 1) '' 𝒯').ncard := by
    rw [hnew]
    refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2
      ⟨T, ⟨hT.1, .inl rfl⟩, fun hm => hT.2 hm.2⟩) ((TorusFamily.finite h).inter_of_left _)
    exact fun R hR => ⟨hR.1, .inr ⟨hR.2, fun e => hT'.2 (e ▸ hR.1)⟩⟩
  have hle : (𝒯 ∩ image (ψ 1) '' 𝒯').ncard ≤ 𝒯.ncard :=
    ncard_inter_le_ncard_left _ _ (TorusFamily.finite h)
  omega

/-- Two minimal decompositions are carried onto each other. -/
theorem carried_of_minimal (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : Manifold3.IsIrreducible M)
    {𝒯 𝒯' : Set (Set M)} (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hleast' : ∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) :
    ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
      range g = ⋃₀ 𝒯' := by
  obtain ⟨B, ⟨K, ψ, -, -, -, -, hψ, h0, hB⟩, c, hc, hc0, hint, hv, hred⟩ :=
    exists_isMovedTo_isReduced hM hirr h h' hleast
  obtain ⟨h'', hleast''⟩ := TorusFamily.minimal_image (ψ 1) h' hleast'
  have hU : ψ 1 '' ⋃₀ 𝒯' = ⋃₀ (image (ψ 1) '' 𝒯') := image_sUnion (f := ψ 1) (s := 𝒯')
  have hBU : B = ⋃₀ (image (ψ 1) '' 𝒯') := hB.symm.trans hU
  subst hBU
  have hdis := disjoint_of_isReduced hM hirr h hleast h'' hc hc0 hint hv hred
  refine TorusFamily.carried_trans (carried_of_disjoint hM hirr h h'' hleast hleast'' ?_)
    (TorusFamily.carried_symm (TorusFamily.carried_of_family ψ hψ h0 hU))
  exact hdis.mono_left (sUnion_subset_sUnion sdiff_subset)

end NormalSurfaces.TorusUniqueness

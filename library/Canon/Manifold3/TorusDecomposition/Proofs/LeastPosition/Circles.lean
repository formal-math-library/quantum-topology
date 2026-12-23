import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.DiscFilling
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Least
import Canon.Manifold3.TorusDecomposition.Proofs.LeastPosition.Preimage
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.CircleInjective

/-!
# The circles of a position with the fewest circles

A circle that bounds a singular disc in the first family of tori would give a filled pinch.

* `NormalSurfaces.TorusUniqueness.IsLeastPosition.isPi1Injective_inter`: the common part is
  injective on fundamental groups.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff
open Manifold3 (IsTorusDecomposition)

namespace NormalSurfaces.TorusUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  {N : Type} [TopologicalSpace N] [T2Space N] [ConnectedSpace N] [ChartedSpace E3 N]
  [IsManifold (𝓡 3) ∞ N] {ι : N → M} {𝒯 𝒮 : Set (Set M)}

/-- **The common part is injective on fundamental groups** in a position with the fewest
circles. -/
theorem IsLeastPosition.isPi1Injective_inter (hι : IsOpenEmbedding ι)
    (hr : range ι = Canon.manifoldInterior 3 M) (o : Canon.ManifoldOrientation (𝓡 3) N)
    (hb : Canon.Chartwise.SpheresBoundBalls (univ : Set N))
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (h𝒮 : IsTorusDecomposition (𝓡∂ 3) 𝒮) {B₀ : Set M}
    (hl : IsLeastPosition (⋃₀ 𝒯) B₀ (⋃₀ 𝒮)) :
    Canon.IsPi1Injective (⋃₀ 𝒯 ∩ ⋃₀ 𝒮) := by
  obtain ⟨⟨C⟩, hcirc⟩ := hl.2.1.exists_crossing
  have hcap : ⋃₀ 𝒯 ∩ ⋃₀ 𝒮 ∩ Canon.manifoldInterior 3 M = ⋃₀ 𝒯 ∩ ⋃₀ 𝒮 :=
    inter_eq_left.2 fun x hx => mem_manifoldInterior (hl.2.1.subset_left hx.1)
  refine (isPi1Injective_sUnion_tori h).of_circles_of_no_disc (isMulTorsionFree_sUnion_tori h)
    inter_subset_left (fun x hx => ?_) ?_
  · obtain ⟨γ, hγ, hxγ, hsub⟩ := hcirc x hx
    refine ⟨γ, hγ, hxγ, hsub, ?_⟩
    convert (C.isClopen_of_mem_circlesIn hl.2.1.hasPlaneCharts
      (c := range γ) ⟨γ, hγ, rfl, hsub.trans hcap.ge⟩).preimage
      (Homeomorph.setCongr hcap.symm).continuous using 1
    rfl
  rintro ⟨F, hF, hFY, hFi, hFA⟩
  -- the disc in the interior
  let k := hι.toOpenPartialHomeomorph ι
  have hk : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → F z ∈ k.target := fun hz => by
    rw [hι.toOpenPartialHomeomorph_target]
    exact sUnion_tori_subset_range hr h (hFY hz)
  have hkF : ∀ {z}, z ∈ closedBall (0 : ℂ) 1 → ι (k.symm (F z)) = F z := fun hz =>
    k.right_inv (hk hz)
  obtain ⟨C₀⟩ := nonempty_crossing_preimage hι hr C
  have hcirc₀ : ∀ p ∈ ι ⁻¹' ⋃₀ 𝒯 ∩ ι ⁻¹' ⋃₀ 𝒮 ∩ univ, ∃ γ : C(Circle, N), Injective γ ∧
      p ∈ range γ ∧ range γ ⊆ ι ⁻¹' ⋃₀ 𝒯 ∩ ι ⁻¹' ⋃₀ 𝒮 ∩ univ := fun p hp => by
    obtain ⟨γ, hγ, ⟨z, hz⟩, hsub⟩ := hcirc (ι p) hp.1
    have hmem : ∀ w, γ w ∈ k.target := fun w => by
      rw [hι.toOpenPartialHomeomorph_target]
      exact sUnion_tori_subset_range hr h (hsub ⟨w, rfl⟩).1
    let γ' : C(Circle, N) := ⟨fun w => k.symm (γ w),
      k.continuousOn_symm.comp_continuous γ.continuous hmem⟩
    have hγ' : ∀ w, ι (γ' w) = γ w := fun w => k.right_inv (hmem w)
    refine ⟨γ', fun a b e => hγ ?_, ⟨z, hι.injective ((hγ' z).trans hz)⟩, ?_⟩
    · rw [← hγ' a, ← hγ' b, e]
    · rintro _ ⟨w, rfl⟩
      refine ⟨⟨?_, ?_⟩, trivial⟩ <;> rw [mem_preimage, hγ']
      exacts [(hsub ⟨w, rfl⟩).1, (hsub ⟨w, rfl⟩).2]
  obtain ⟨C₁, P, f, hf, hrim, hconn, hmeet⟩ := exists_filling_of_disc o hb C₀
    (hasPlaneCharts_preimage_tori hι hr h) (hasPlaneCharts_preimage_tori hι hr h𝒮)
    (isPi1Injective_preimage hι.isEmbedding (sUnion_tori_subset_range hr h𝒮)
      (isPi1Injective_sUnion_tori h𝒮))
    (fun x hx hK => by
      obtain ⟨e⟩ := nonempty_homeomorph_pathComponentIn_tori hι hr h𝒮 x hx
      refine not_isSimplyConnected_torus e.symm ?_
      convert hK using 1
      exact Subset.antisymm ((isPathConnected_pathComponentIn hx).isConnected.isPreconnected
        |>.subset_connectedComponentIn (mem_pathComponentIn_self hx) pathComponentIn_subset)
        (hK.isPathConnected.subset_pathComponentIn (mem_connectedComponentIn hx)
          (connectedComponentIn_subset _ _)))
    hcirc₀ (F := k.symm ∘ F) (k.continuousOn_symm.comp hF fun z hz => hk hz)
    (fun z hz => by
      show ι (k.symm (F z)) ∈ ⋃₀ 𝒯
      rw [hkF hz]
      exact hFY hz)
    (fun a ha b hb' e => hFi ha hb' (by
      rw [← hkF (sphere_subset_closedBall ha), ← hkF (sphere_subset_closedBall hb')]
      exact congrArg ι e))
    (by
      rintro _ ⟨z, hz, rfl⟩
      show ι (k.symm (F z)) ∈ ⋃₀ 𝒮
      rw [hkF (sphere_subset_closedBall hz)]
      exact (hFA ⟨z, hz, rfl⟩).2)
  obtain ⟨C', Q, g, hg, himg, -, hpair⟩ := exists_filling_image hι hr hf
  obtain ⟨p, hp, hpW⟩ := exists_mem_inter_image_region hf hrim
  refine hl.false_of_filling_of_mem h𝒮 hg (hpair ▸ hconn.image ι hι.continuous.continuousOn) ?_
    (p := ι p) hp (himg.ge (mem_image_of_mem ι hpW))
  rintro _ ⟨hW, hxB⟩
  obtain ⟨y, hy, rfl⟩ := himg.le hW
  exact hpair.ge (mem_image_of_mem ι (hmeet ⟨hy, hxB⟩))

end NormalSurfaces.TorusUniqueness

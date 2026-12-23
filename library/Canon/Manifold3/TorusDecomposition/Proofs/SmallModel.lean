import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Lemmas.NormalSurfaces.TorusFamily.Basic
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible

/-!
# Uniqueness of torus decompositions from manifolds in the lowest universe

A compact manifold is diffeomorphic to one in the lowest universe, and all that the uniqueness of
minimal decompositions speaks of is carried along by a diffeomorphism.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_carried_of_smallModel`: it suffices to prove the
  uniqueness for manifolds in `Type`.
-/

open Set Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

universe u

/-- Uniqueness of the minimal decompositions in the manifolds in `Type` gives it for
all manifolds. -/
theorem exists_carried_of_smallModel
    (key : ∀ (M₀ : Type) [TopologicalSpace M₀] [T2Space M₀] [SecondCountableTopology M₀]
      [ChartedSpace (EuclideanHalfSpace 3) M₀] [IsManifold (𝓡∂ 3) ∞ M₀] [CompactSpace M₀]
      [ConnectedSpace M₀], Manifold.IsOrientableB (𝓡∂ 3) M₀ → Manifold3.IsIrreducible M₀ →
      ∀ 𝒯 𝒯' : Set (Set M₀), IsTorusDecomposition (𝓡∂ 3) 𝒯 → IsTorusDecomposition (𝓡∂ 3) 𝒯' →
      (∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) →
      (∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) →
      ∃ g : ↥(⋃₀ 𝒯) → M₀, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
        range g = ⋃₀ 𝒯')
    (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M) (hirr : Manifold3.IsIrreducible M)
    (𝒯 𝒯' : Set (Set M)) (h : IsTorusDecomposition (𝓡∂ 3) 𝒯)
    (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hleast : ∀ 𝒮 ⊂ 𝒯, ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮)
    (hleast' : ∀ 𝒮 ⊂ 𝒯', ¬ IsTorusDecomposition (𝓡∂ 3) 𝒮) :
    ∃ g : ↥(⋃₀ 𝒯) → M, Knot.SmoothAmbientIsotopic (𝓡∂ 3) Subtype.val g ∧
      range g = ⋃₀ 𝒯' := by
  have : Small.{0} M := Manifold.small_of_compactSpace_chartedSpace (EuclideanHalfSpace 3) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanHalfSpace 3) (Shrink.{0} M) := e.chartedSpacePullback
  have : IsManifold (𝓡∂ 3) ∞ (Shrink.{0} M) := e.isManifold_pullback (𝓡∂ 3) ∞
  have : IsManifold (𝓡∂ 3) 1 (Shrink.{0} M) := .of_le (n := ∞) (by simp)
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  let d : Shrink.{0} M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M := e.diffeomorphPullback (𝓡∂ 3) ∞
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : SecondCountableTopology (Shrink.{0} M) := e.secondCountableTopology
  have : ConnectedSpace (Shrink.{0} M) := e.symm.surjective.connectedSpace e.symm.continuous
  have hirr₀ : Manifold3.IsIrreducible (Shrink.{0} M) := fun c hc => by
    obtain ⟨f, hf, ho, hs⟩ := hirr (e ∘ c) (e.isOpenEmbedding.comp hc)
    refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_, ?_⟩
    · rw [image_comp]
      exact e.symm.isOpenMap _ ho
    · rw [image_comp, hs, ← range_comp]
      exact congrArg range (funext fun x => e.symm_apply_apply _)
  obtain ⟨hd₀, hm₀⟩ := TorusFamily.minimal_image d.symm h hleast
  obtain ⟨hd₀', hm₀'⟩ := TorusFamily.minimal_image d.symm h' hleast'
  obtain ⟨g, hg, hr⟩ := key (Shrink.{0} M)
    (hM.of_diffeomorph (n := ∞) (by simp) d.symm) hirr₀ _ _ hd₀ hd₀' hm₀ hm₀'
  obtain ⟨ψ, hψ, h0, h1⟩ := hg.exists_family
  refine ⟨_, Knot.SmoothAmbientIsotopic.of_family
    (fun t => (d.symm.trans (ψ t)).trans d) ?_ ?_ rfl, ?_⟩
  · exact d.contMDiff.comp (hψ.comp
      (contMDiff_fst.prodMk (d.symm.contMDiff.comp contMDiff_snd)))
  · ext x
    simp [h0]
  · rw [range_comp, Subtype.range_coe]
    have hun : ∀ 𝒮 : Set (Set M), ⋃₀ (image d.symm '' 𝒮) = d.symm '' ⋃₀ 𝒮 := fun 𝒮 =>
      (image_sUnion (f := d.symm) (s := 𝒮)).symm
    have h2 : ψ 1 '' ⋃₀ (image d.symm '' 𝒯) = ⋃₀ (image d.symm '' 𝒯') := by
      rw [← hr, ← h1, range_comp, Subtype.range_coe]
    rw [hun, hun] at h2
    show (fun x => d (ψ 1 (d.symm x))) '' ⋃₀ 𝒯 = ⋃₀ 𝒯'
    rw [← image_image (fun x => d (ψ 1 x)) d.symm, ← image_image d (ψ 1), h2, image_image]
    simp

end NormalSurfaces.TorusUniqueness

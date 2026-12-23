/-
Extension by the identity on homology in the stable range.
-/
import Canon.Lemmas.StableMappingClass.Holed.Proofs.InteriorEmbedding

/-!
# Embeddings of bordered surfaces on homology

An orientation-preserving closed embedding of a bordered surface of genus `h` into another
induces a bijection on integral homology of mapping class groups in degrees `i` with
`3 i + 3 ≤ h`.  Nothing is asked of the complement.

Route: a subsurface of genus `h` with one circle in the interior is one of both surfaces.

## Main results

* `StableMappingClass.bijective_trivialMap_of_apply_mk`: for a homomorphism that is extension by
  the identity on representatives that are the identity near the boundary.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open CategoryTheory GroupStability

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S}
  {S' : Type} [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S']
  [IsManifold (𝓡∂ 2) ∞ S'] {o' : Manifold.Orientation (𝓡∂ 2) S'} {h h' r r' : ℕ}

/-- **Embeddings of bordered surfaces carry the homology in the stable range.** -/
theorem bijective_trivialMap_of_apply_mk (hS : Surface.IsOfType S h r 0) (hr : 1 ≤ r)
    (hS' : Surface.IsOfType S' h' r' 0) (hr' : 1 ≤ r') {e : S → S'} (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ e) (heo : o.Preserves o' e) [T2Space S'] [CompactSpace S]
    {φ : Surface.Mod o (∅ : Set S) →* Surface.Mod o' (∅ : Set S')}
    (hφ : ∀ k : nearFixing o, φ (QuotientGroup.mk ⟨k, nearFixing_le k.2⟩) =
      QuotientGroup.mk (extendHom hes hcl.injective (bijective_mfderiv_of_preserves heo) heo k))
    {i : ℕ} (hi : 3 * i + 3 ≤ h) :
    Bijective (trivialMap φ i) := by
  obtain ⟨p, rfl⟩ : ∃ p, r = p + 1 := ⟨r - 1, by omega⟩
  obtain ⟨p', rfl⟩ : ∃ p', r' = p' + 1 := ⟨r' - 1, by omega⟩
  have := hS.t2Space
  have := hS'.compactSpace
  obtain ⟨S₀, iT, iC, iM, o₀, A, hS₀, hAcl, hAs, hAo, hAd⟩ := exists_interior_subsurface p o hS
  have := hS₀.compactSpace
  have := hS₀.t2Space
  have := hS₀.pathConnectedSpace
  have : Nonempty S₀ := PathConnectedSpace.nonempty
  obtain ⟨α, hα, -⟩ := existsUnique_isExtensionHom hAcl hAs hAo
  have hd : Disjoint (range (e ∘ A)) ((𝓡∂ 2).boundary S') := by
    rw [disjoint_left]
    rintro _ ⟨x, rfl⟩ hb
    exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
      (((hes _).mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
        (bijective_mfderiv_of_preserves heo (A x)).2
        (by
          by_contra hx
          exact disjoint_left.1 hAd (mem_range_self x)
            (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).2 hx)))
  have hbα := (bijective_trivialMap_interior p hS₀ hS hAcl hAs hAo hAd α hα).2 i hi
  have hb := (bijective_trivialMap_interior p' hS₀ hS' (hcl.comp hAcl) (hes.comp hAs)
    (fun x => (heo (A x)).comp (hAo x) ((hes _).mdifferentiableAt (by simp))
      ((hAs _).mdifferentiableAt (by simp)))
    hd _ (hα.comp_of_apply_mk hAcl hAs hAo hAd hcl hes heo hφ)).2 i hi
  rw [Boundaries.trivialMap_comp] at hb
  exact (Function.Bijective.of_comp_iff _ hbα).1 hb

end StableMappingClass

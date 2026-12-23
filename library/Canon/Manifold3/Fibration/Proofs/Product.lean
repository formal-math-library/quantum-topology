import Canon.Manifold3.Fibration.Proofs.ArcSystem
import Canon.Manifold3.Fibration.Proofs.ProductCut
import Canon.Manifold3.ThurstonNorm.Proofs.ProductRecognition.EndClasses

/-!
# A manifold between two bordered surfaces that carry its group is a product

An irreducible compact 3-manifold whose boundary is two compact connected bordered surfaces,
each carrying the fundamental group, joined by a product side over their boundaries is the
product of the lower surface with the interval, orientable or not.

Route: no classification of surfaces and no orientability is used; cutting discs over an arc
system of the lower surface cut the manifold into a ball.

## Main results

* `Manifold3.exists_homeomorph_prod_of_boundary`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Manifold3

/-- **A manifold between two surfaces with its fundamental group is a product.**  The boundary is
two surfaces and a side over the boundary of the lower one, which arrives at that of the upper
one; both surfaces are bijective on the fundamental groups.  The homeomorphism keeps the lower
surface and the side and carries the upper end onto the upper surface. -/
theorem exists_homeomorph_prod_of_boundary {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [ConnectedSpace X] [ChartedSpace (EuclideanHalfSpace 3) X]
    [IsManifold (𝓡∂ 3) ∞ X] (hX : Manifold3.IsIrreducible X)
    {P : Type} [TopologicalSpace P] [CompactSpace P] [T2Space P] [ConnectedSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P]
    {Q : Type} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] [ConnectedSpace Q]
    [ChartedSpace (EuclideanHalfSpace 2) Q] [IsManifold (𝓡∂ 2) ∞ Q]
    (hP : ((𝓡∂ 2).boundary P).Nonempty) (i₀ : C(P, X)) (i₁ : C(Q, X)) (h₀ : IsEmbedding i₀)
    (h₁ : IsEmbedding i₁) (hd : Disjoint (range i₀) (range i₁))
    (side : C(↥((𝓡∂ 2).boundary P) × I, X)) (hside : Injective side)
    (hside₀ : ∀ p, side (p, 0) = i₀ p)
    (hside₁ : range (fun p => side (p, 1)) = i₁ '' (𝓡∂ 2).boundary Q)
    (hmeet₀ : ∀ q, side q ∈ range i₀ → q.2 = 0) (hmeet₁ : ∀ q, side q ∈ range i₁ → q.2 = 1)
    (hbd : (𝓡∂ 3).boundary X = range i₀ ∪ range side ∪ range i₁)
    (hi₀ : ∀ p, Bijective (FundamentalGroup.map i₀ p))
    (hi₁ : ∀ q, Bijective (FundamentalGroup.map i₁ q)) :
    ∃ H : P × I ≃ₜ X, (∀ p, H (p, 0) = i₀ p) ∧
      (∀ (p : ↥((𝓡∂ 2).boundary P)) (t : I), H (p, t) = side (p, t)) ∧
      range (fun p => H (p, 1)) = range i₁ := by
  have : LocallyPathConnectedSpace P := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : PathConnectedSpace P := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace Q := Canon.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 2)
  have : PathConnectedSpace Q := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let E : ProductEnds X P Q :=
    { bottom := i₀
      top := i₁
      side := side
      bottom_isEmbedding := h₀
      top_isEmbedding := h₁
      disjoint_ends := hd
      side_injective := hside
      side_zero := hside₀
      range_side_one := hside₁
      side_mem_bottom := hmeet₀
      side_mem_top := hmeet₁
      boundary_eq := hbd
      bottom_bijective := Canon.bijective_map_pathClasses i₀ hi₀
      top_bijective := Canon.bijective_map_pathClasses i₁ hi₁ }
  obtain ⟨k, β, hβ, hopen, hmem, hconn, hnull⟩ := exists_arcSystem hP
  obtain ⟨G, hG, ⟨S⟩⟩ := E.exists_smoothProductStrips β hβ hmem
  obtain ⟨H, hH₀, hHs, hH₁⟩ := S.exists_homeomorph_prod hX hP hβ hopen hmem hconn hnull
  refine ⟨H.trans G.symm, fun p => ?_, fun p t => ?_, ?_⟩
  · exact G.symm_apply_eq.2 (hH₀ p)
  · exact G.symm_apply_eq.2 (hHs p t)
  · show range (G.symm ∘ fun p => H (p, 1)) = range i₁
    rw [range_comp, hH₁, show ((E.map G hG).top : Q → X) = G ∘ i₁ from rfl, range_comp,
      ← image_comp, show (G.symm : X → X) ∘ G = id from funext G.symm_apply_apply, image_id]

end Manifold3

end

/-
Tori with geometrically atoroidal pieces, through the colour cover.
-/
import Canon.Bridge.Proofs.Manifold3.ColourCover.CompleteInterior
import Canon.Bridge.Proofs.Manifold.OrientableHalfSpace
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold3.ColourCover.Boundary
import Canon.Lemmas.Manifold3.ColourCover.CopyComplement
import Canon.Lemmas.Manifold3.ColourCover.Proofs.Existence
import Canon.Manifold3.GeometricDecomposition.Proofs.ChamberFamily

/-!
# Tori with geometrically atoroidal pieces, through the colour cover

A manifold with a colour pattern is a copy in its colour cover.  When the cover is a toral piece
and the closure of the complement of the copy meets two of its boundary components, the manifold
has finitely many bands about tori along which all pieces are geometrically atoroidal.  So every
compact connected orientable irreducible 3-manifold has such bands.

## Main results

* `Manifold3.GeometricDecompositionExistence.exists_topBandFamily_of_colourPattern`
* `Manifold3.GeometricDecompositionExistence.exists_topBandFamily_of_toral`
* `Manifold3.GeometricDecompositionExistence.exists_topBandFamily`: for every boundary.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open NormalSurfaces.TorusUniqueness (TopBandFamily IsGeomAtoroidal IsToralPiece
  exists_bandFamily_isGeomAtoroidal)

namespace Manifold3.GeometricDecompositionExistence

/-- **Tori with geometrically atoroidal pieces from a colour pattern.** -/
theorem exists_topBandFamily_of_colourPattern {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] [CompactSpace X]
    [ConnectedSpace X] (P : ColourPattern X) {f : P.Face} (hf : P.colour f = true)
    (hD : IsToralPiece P.Cover) {a b : P.Cover}
    (ha : a ∈ closure (range (P.copy fun _ => false))ᶜ)
    (hb : b ∈ closure (range (P.copy fun _ => false))ᶜ)
    (haB : a ∈ TopManifold.boundary 3 P.Cover) (hbB : b ∈ TopManifold.boundary 3 P.Cover)
    (hab : b ∉ connectedComponentIn (TopManifold.boundary 3 P.Cover) a) :
    ∃ S : TopBandFamily X, ∀ y ∈ S.cut, IsGeomAtoroidal ↥(S.piece y) := by
  have hX : TopManifold.IsTopologicalManifold 3 X :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have hDt : TopManifold.IsTopologicalManifold 3 P.Cover := P.isTopologicalManifold_cover
  have hbdD : Canon.manifoldBoundary 3 P.Cover = TopManifold.boundary 3 P.Cover := by
    ext z
    exact hD.isIrreducible.1.mem_manifoldBoundary_iff
  have := hD.connectedSpace
  obtain ⟨M, _, _, _, ⟨e⟩⟩ := hD.isIrreducible.exists_halfSpaceModel hD.isOrientableManifold
  have hor := hD.isOrientableManifold.of_homeomorph e
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have := e.compactSpace
  have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have himg : e '' Canon.manifoldBoundary 3 P.Cover = Canon.manifoldBoundary 3 M :=
    Canon.image_manifoldBoundary e
  have hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle) := by
    rw [← Canon.manifoldBoundary_eq_boundary (n := 3) (M := M), ← himg]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨τ⟩ := hD.nonempty_torus x hx
    exact ⟨(Homeomorph.setCongr (e.image_connectedComponentIn hx)).symm.trans
      ((e.image _).symm.trans τ)⟩
  let j : C(X, M) := (e : C(P.Cover, M)).comp (P.copy fun _ => false)
  have hj : IsEmbedding j := e.isEmbedding.comp (P.isEmbedding_copy _)
  have hji : ∀ x, Injective (FundamentalGroup.map j x) := fun x u v huv => by
    refine P.injective_map_copy (fun _ => false) x ?_
    refine (Canon.bijective_fundamentalGroup_map_homeomorph e _).1 ?_
    exact (Canon.fundamentalGroup_map_comp_apply (e : C(P.Cover, M)) _ x u).symm.trans
      (huv.trans (Canon.fundamentalGroup_map_comp_apply (e : C(P.Cover, M)) _ x v))
  set R := range (P.copy fun _ => false)
  have hC : e '' (Rᶜ ∩ (TopManifold.boundary 3 P.Cover)ᶜ) =
      (range j)ᶜ ∩ Canon.manifoldInterior 3 M := by
    rw [image_inter e.injective, e.image_compl, e.image_compl, ← hbdD, himg, ← range_comp]
    exact congrArg _ (compl_compl _)
  have hcl : ∀ z ∈ closure Rᶜ, e z ∈ closure ((range j)ᶜ ∩ Canon.manifoldInterior 3 M) := by
    intro z hz
    rw [← hC, ← e.image_closure]
    refine mem_image_of_mem e (closure_minimal ?_ isClosed_closure hz)
    refine (TopManifold.dense_compl_boundary_of_forall_exists_chart
      hDt.exists_halfSpace_chart).open_subset_closure_inter ?_
    exact (isCompact_range (P.copy _).continuous).isClosed.isOpen_compl
  refine exists_topBandFamily_isGeomAtoroidal
    (Bridge.isOrientableB_halfSpace_of_isOrientableManifold hor)
    (hD.isIrreducible.of_homeomorph e).toManifold3 hbd j hj hji
    (hC ▸ (P.isPreconnected_compl_range_copy hX hf _).image e e.continuous.continuousOn)
    (hcl a ha) (hcl b hb) (himg ▸ mem_image_of_mem e (hbdD ▸ haB))
    (himg ▸ mem_image_of_mem e (hbdD ▸ hbB)) fun h => hab ?_
  rw [← himg, ← e.image_connectedComponentIn (hbdD ▸ haB), e.injective.mem_set_image, hbdD] at h
  exact h

/-- **Tori with geometrically atoroidal pieces for toral boundary**, from the smooth bands. -/
theorem exists_topBandFamily_of_toral {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [CompactSpace X] [ConnectedSpace X] (hX : Manifold.IsOrientableB (𝓡∂ 3) X)
    (hirr : Manifold3.IsIrreducible X)
    (hbd : ∀ x ∈ (𝓡∂ 3).boundary X,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary X) x) ≃ₜ Circle × Circle)) :
    ∃ S : TopBandFamily X, ∀ y ∈ S.cut, IsGeomAtoroidal ↥(S.piece y) := by
  obtain ⟨S, hS⟩ := exists_bandFamily_isGeomAtoroidal hX hirr hbd
  exact ⟨{
    n := S.n
    band := S.band
    isOpenEmbedding := S.isOpenEmbedding
    pairwise_disjoint := S.pairwise_disjoint
    range_subset_interior := fun i => by
      rw [TopManifold.other_manifoldInterior_eq_modelInterior]
      exact S.range_subset_interior i
    isPi1Injective := S.isPi1Injective }, hS⟩

/-- **Every compact connected orientable irreducible 3-manifold has bands about tori along which
all pieces are geometrically atoroidal.** -/
theorem exists_topBandFamily {X : Type} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X]
    [CompactSpace X] [ConnectedSpace X] (hX : Manifold.IsOrientableB (𝓡∂ 3) X)
    (hirr : Manifold3.IsIrreducible X) :
    ∃ S : TopBandFamily X, ∀ y ∈ S.cut, IsGeomAtoroidal ↥(S.piece y) := by
  have hXt : TopManifold.IsTopologicalManifold 3 X :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  by_cases hbd : ∀ x ∈ (𝓡∂ 3).boundary X,
      Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary X) x) ≃ₜ Circle × Circle)
  · exact exists_topBandFamily_of_toral hX hirr hbd
  obtain ⟨x, hx, hxt⟩ : ∃ x ∈ TopManifold.boundary 3 X,
      IsEmpty (connectedComponentIn (TopManifold.boundary 3 X) x ≃ₜ Circle × Circle) := by
    rw [TopManifold.boundary_eq_modelBoundary]
    simpa only [not_forall, exists_prop, not_nonempty_iff] using hbd
  obtain ⟨P, hne, -⟩ := exists_colourPattern X hXt
  obtain ⟨f, hf, -⟩ := hne x hx hxt
  have : IsManifold (𝓡∂ 3) 1 X := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨a, ha, b, hb, hac, hbc, hab⟩ :=
    P.exists_boundary_components_ne hXt hf fun _ => false
  have hab' : b ∉ connectedComponentIn (TopManifold.boundary 3 P.Cover) a := fun h =>
    hab (connectedComponentIn_eq h)
  obtain ⟨W, _, p, hp, hps, _, _, _⟩ := ColourPattern.exists_simplyConnected_cover hXt
  refine exists_topBandFamily_of_colourPattern P hf (ColourPattern.isToralPiece_cover
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hX) hirr hp hps hf fun y hy hdis => ?_)
    hac hbc ha hb hab'
  by_contra hn
  obtain ⟨g, -, z, hz, hzg⟩ := hne y hy (not_nonempty_iff.1 hn)
  exact disjoint_left.1 (hdis g) hz hzg

end Manifold3.GeometricDecompositionExistence

end

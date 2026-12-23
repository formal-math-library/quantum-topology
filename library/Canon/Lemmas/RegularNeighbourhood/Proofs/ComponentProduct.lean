/-
A region of space which both of its boundary surfaces carry is a product.
-/
import Canon.Lemmas.Covering.CircleMapRealisation
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.RegularNeighbourhood.EqualSurfaces
import Canon.Lemmas.RegularNeighbourhood.HigherGenus
import Canon.Lemmas.RegularNeighbourhood.Proofs.IrreducibleRegion
import Canon.Lemmas.RegularNeighbourhood.RegionManifold
import Canon.Manifold3.Fibration.Proofs.ClosedProduct

/-!
# The region between two surfaces which carry its fundamental group

Let the frontier of a compact connected set of three-space consist of two disjoint closed smooth
surfaces, each of which carries the fundamental group of the set.  Then the set is a product region
between them.

Route: the surfaces are orientable, so they have the same genus.  Spheres are concentric up to a
homeomorphism of the space (`isProductRegion_of_spheres`).  Otherwise the set is irreducible
(`isIrreducible_of_surjective`), and an irreducible manifold between two closed surfaces which carry
its fundamental group is a product (`Manifold3.exists_homeomorph_prod_of_boundaryless`).

## Main results

* `ComparisonTheorems.RegularNeighbourhood.isProductRegion_of_bijective`
-/

open Function Metric FurtherNotions Published3 Set Topology
open scoped ContDiff Manifold unitInterval

namespace ComparisonTheorems.RegularNeighbourhood

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A connected closed surface in space is of some genus. -/
theorem exists_isOfType_of_isConnected {S : Set E3} (hS : IsCompact S) (hSc : IsConnected S)
    (hSh : IsHypersurface S) : ∃ g, Surface.IsOfType S g 0 0 := by
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  obtain ⟨s, hs⟩ := hSc.nonempty
  obtain ⟨g, hg⟩ := hSh.exists_isOfType finrank_euclideanSpace_fin hS ⟨s, hs⟩
  rw [PreconnectedSpace.connectedComponent_eq_univ] at hg
  exact ⟨g, hg.of_homeomorph (Homeomorph.Set.univ S)⟩

/-- A homomorphism from the fundamental group of a compact space to the integers which is not
trivial gives a map to the circle without logarithm. -/
theorem exists_circleMap_not_log {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [PathConnectedSpace Y] [LocallyPathConnectedSpace Y] (hY : SemilocallySimplyConnected Y) {y : Y}
    {φ : FundamentalGroup Y y →* Multiplicative ℤ} (hφ : φ ≠ 1) :
    ∃ g : C(Y, Circle), ¬ ∃ F : C(Y, ℝ), ∀ x, Circle.exp (F x) = g x := by
  obtain ⟨g, hg⟩ := Circle.exists_fundamentalGroupEquiv_map_eq hY φ
  refine ⟨g, fun ⟨F, hF⟩ => hφ (MonoidHom.ext fun γ => ?_)⟩
  obtain rfl : Circle.exp.comp F = g := ContinuousMap.ext hF
  have h : FundamentalGroup.map F y γ = 1 := Subsingleton.elim _ _
  rw [← hg, FundamentalGroup.map_comp_apply, h, map_one, map_one, MonoidHom.one_apply]

/-- **The region between two surfaces which carry its fundamental group.**  A compact connected set
of three-space whose frontier consists of two disjoint closed smooth surfaces, each of which carries
the fundamental group of the set, is a product region between them. -/
theorem isProductRegion_of_bijective {C S T : Set E3} (hC : IsCompact C) (hCc : IsConnected C)
    (hfr : frontier C = S ∪ T) (hd : Disjoint S T) (hSC : S ⊆ C) (hTC : T ⊆ C) (hS : IsCompact S)
    (hSc : IsConnected S) (hSh : IsHypersurface S) (hT : IsCompact T) (hTc : IsConnected T)
    (hTh : IsHypersurface T)
    (hSb : ∀ x, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hSC) x))
    (hTb : ∀ x, Bijective (FundamentalGroup.map (ContinuousMap.inclusion hTC) x)) :
    IsProductRegion C S T := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_isConnected hS hSc hSh
  obtain ⟨g', hg'⟩ := exists_isOfType_of_isConnected hT hTc hTh
  obtain ⟨_, _, hbd⟩ := exists_isManifold_of_frontier_eq_union hC.isClosed hCc.isPreconnected hfr hd
    hS.isClosed hT.isClosed hSc.nonempty hTc.nonempty hSh hTh
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCc
  have : ConnectedSpace S := isConnected_iff_connectedSpace.1 hSc
  have : LocallyPathConnectedSpace C :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) C
  have : PathConnectedSpace C := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨s, hs⟩ := hSc.nonempty
  obtain ⟨t, ht⟩ := hTc.nonempty
  obtain ⟨e⟩ := nonempty_homeomorph_of_bijective hg hg' (hSb ⟨s, hs⟩) (hTb ⟨t, ht⟩)
  by_cases hg0 : g = 0
  · subst hg0
    exact isProductRegion_of_spheres hC hCc.isPreconnected hfr hd hS hSh hg hT hTh
      (hg.of_homeomorph e)
  obtain ⟨_, _, hSb0⟩ := exists_isManifold_of_isHypersurface hS.isClosed hSh
  have hsph := isEmpty_homeomorph_sphere hg hg0
  have hP2 := isEmpty_mulEquiv_zmod_two hg
  -- a class that is not trivial
  obtain ⟨χ, hχ⟩ := Manifold3.exists_hom_of_closed_surface hSb0 hsph hP2 ⟨s, hs⟩
  let ψ := MulEquiv.ofBijective _ (hSb ⟨s, hs⟩)
  obtain ⟨u, hu⟩ := exists_circleMap_not_log
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) C)
    (φ := χ.comp ψ.symm.toMonoidHom) fun h => hχ (MonoidHom.ext fun γ => by
      have := DFunLike.congr_fun h (ψ γ)
      rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ψ.symm_apply_apply] at this)
  have hirr := isIrreducible_of_surjective hC hfr hSc.isPreconnected hTc.isPreconnected hSC hTC
    (hSb ⟨s, hs⟩).2 (hTb ⟨t, ht⟩).2 hu
  let i₁ : C(S, C) := (ContinuousMap.inclusion hTC).comp (e : C(S, T))
  have hi₁ : range i₁ = {x : C | (x : E3) ∈ T} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact (e y).2
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, Subtype.ext ?_⟩
      show (e (e.symm ⟨x, hx⟩) : E3) = x
      rw [e.apply_symm_apply]
  have hi₀ : range (ContinuousMap.inclusion hSC) = {x : C | (x : E3) ∈ S} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨H, hH0, hH1⟩ := Manifold3.exists_homeomorph_prod_of_boundaryless hirr hSb0 hsph hP2
    (ContinuousMap.inclusion hSC) i₁ (IsEmbedding.inclusion hSC)
    ((IsEmbedding.inclusion hTC).comp e.isEmbedding)
    (by
      rw [hi₀, hi₁]
      exact disjoint_left.2 fun x h h' => disjoint_left.1 hd h h')
    (by
      rw [hi₀, hi₁, hbd]
      rfl) hSb fun p => by
        have h : ⇑(FundamentalGroup.map i₁ p) =
            FundamentalGroup.map (ContinuousMap.inclusion hTC) (e p) ∘
              FundamentalGroup.map (e : C(S, T)) p :=
          funext fun γ => FundamentalGroup.map_comp_apply _ _ _ _
        rw [h]
        exact (hTb (e p)).comp (FundamentalGroup.map_homeomorph_bijective e p)
  refine ⟨fun p => H p, IsEmbedding.subtypeVal.comp H.isEmbedding,
    fun x => congrArg Subtype.val (hH0 x), ?_, ?_⟩
  · rw [show (fun x => (H (x, 1) : E3)) = Subtype.val ∘ fun x => H (x, 1) from rfl, range_comp, hH1,
      hi₁]
    exact Subtype.coe_image_of_subset hTC
  · rw [show (fun p => (H p : E3)) = Subtype.val ∘ H from rfl, H.surjective.range_comp,
      Subtype.range_coe]

end ComparisonTheorems.RegularNeighbourhood

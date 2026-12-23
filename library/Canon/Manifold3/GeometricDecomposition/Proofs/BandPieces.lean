/-
The pieces of a family of topological bands, and the family of its tori.
-/
import Canon.Manifold3.GeometricDecomposition.Proofs.Reduction
import Canon.Manifold3.GeometricDecomposition.Proofs.Transfer
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.TopBandFamily

/-!
# The pieces of a family of topological bands

A component of the boundary of a piece of a family of bands about tori is an end of a band or a
component of the boundary of the manifold.  The middles of the bands are disjoint two-sided incompressible tori,
and they form a geometric family when every piece is Seifert fibred or hyperbolic.

## Main results

* `Manifold3.GeometricDecompositionTransfer.nonempty_torus_component_piece`
* `Manifold3.GeometricDecompositionTransfer.exists_isGeometricFamily_of_pieces`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff ENNReal

namespace Manifold3.GeometricDecompositionTransfer

open NormalSurfaces.TorusUniqueness (TopBandFamily)
open GeometricDecompositionReduction (IsGeometricFamily)

variable {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [ChartedSpace (EuclideanHalfSpace 3) X] (S : TopBandFamily X)

omit [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] [T2Space X] in
/-- Each level of a band is a torus map that is injective on fundamental groups. -/
theorem injective_map_level (i : Fin S.n) (σ : ℝ) (k : Circle × Circle) :
    Injective (FundamentalGroup.map
      (⟨fun q => S.band i (q, σ), (S.isOpenEmbedding i).continuous.comp (by fun_prop)⟩ :
        C(Circle × Circle, X)) k) := by
  have hj : IsEmbedding fun q => S.band i (q, (0 : ℝ)) :=
    (S.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  refine Canon.fundamentalGroup_map_injective_of_homotopic
    (f := (⟨_, hj.continuous⟩ : C(Circle × Circle, X))) ?_
    (NormalSurfaces.TorusUniqueness.injective_map_of_isPi1Injective_range hj
      (S.isPi1Injective i) k)
  exact ⟨{
    toFun := fun q => S.band i (q.2, σ * q.1)
    continuous_toFun := (S.isOpenEmbedding i).continuous.comp (by fun_prop)
    map_zero_left := fun q => by simp
    map_one_left := fun q => by simp }⟩

omit [SecondCountableTopology X] [ChartedSpace (EuclideanHalfSpace 3) X] in
/-- A point of the ends is on a torus that is relatively clopen among the ends and the boundary and
injective on fundamental groups. -/
theorem exists_end_torus {z : X} (hz : z ∈ S.ends) :
    ∃ g : C(Circle × Circle, X), IsEmbedding g ∧ z ∈ range g ∧ range g ⊆ S.ends ∧
      IsClopen (Subtype.val ⁻¹' range g : Set ↥(S.ends ∪ Canon.manifoldBoundary 3 X)) ∧
      ∀ k, Injective (FundamentalGroup.map g k) := by
  obtain ⟨i, ⟨k, σ⟩, hσ, rfl⟩ := mem_iUnion.1 hz
  let g : C(Circle × Circle, X) :=
    ⟨fun q => S.band i (q, σ), (S.isOpenEmbedding i).continuous.comp (by fun_prop)⟩
  have hgE : range g ⊆ S.ends :=
    range_subset_iff.2 fun q => mem_iUnion.2 ⟨i, (q, σ), hσ, rfl⟩
  refine ⟨g, (S.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft σ), ⟨k, rfl⟩, hgE,
    ⟨(isCompact_range g.continuous).isClosed.preimage continuous_subtype_val, ?_⟩,
    injective_map_level S i σ⟩
  have hσ' : σ = 1 ∨ σ = -1 := hσ
  convert (((S.isOpenEmbedding i).isOpenMap {q | 0 < σ * q.2}
    (isOpen_lt continuous_const (continuous_const.mul continuous_snd))).preimage
      (continuous_subtype_val (p := (· ∈ S.ends ∪ Canon.manifoldBoundary 3 X)))) using 1
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨(q, σ), ?_, rfl⟩
    rcases hσ' with rfl | rfl <;> norm_num
  · rintro ⟨⟨q, t⟩, ht, hqy : S.band i (q, t) = y⟩
    have ht' : 0 < σ * t := ht
    rcases hy with hy | hy
    · obtain ⟨j, ⟨q', t'⟩, hq', hjy : S.band j (q', t') = y⟩ := mem_iUnion.1 hy
      obtain rfl : j = i := by_contra fun hji =>
        disjoint_left.1 (S.pairwise_disjoint hji) ⟨_, hjy⟩ ⟨_, hqy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((S.isOpenEmbedding j).injective (hjy.trans hqy.symm))
      refine ⟨q', ?_⟩
      show S.band j (q', σ) = y
      have hq'' : t' = 1 ∨ t' = -1 := hq'
      rcases hσ' with rfl | rfl <;> rcases hq'' with rfl | rfl <;>
        first | exact hqy | exact absurd ht' (by norm_num)
    · exact absurd (S.range_subset_interior i ⟨_, hqy⟩) hy

/-- A component of the boundary of a piece is a torus at an end of a band, and elsewhere a
component of the boundary of the manifold. -/
theorem nonempty_torus_component_piece {x : X} (hx : x ∈ S.cut)
    (y : Canon.manifoldBoundary 3 ↥(S.piece x))
    (h : (y.1 : X) ∈ Canon.manifoldBoundary 3 X →
      Nonempty (↥(connectedComponentIn (Canon.manifoldBoundary 3 X) y.1) ≃ₜ Circle × Circle)) :
    Nonempty (↥(connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece x)) y.1) ≃ₜ
      Circle × Circle) := by
  let A := S.ends ∪ Canon.manifoldBoundary 3 X
  let L := A ∩ S.piece x
  have hbd : Canon.manifoldBoundary 3 ↥(S.piece x) = Subtype.val ⁻¹' A :=
    S.manifoldBoundary_piece hx
  have hyA : (y.1 : X) ∈ A := hbd.subset y.2
  have hAcut : A ⊆ S.cut := union_subset S.ends_subset_cut fun w hw hmem => by
    obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 hmem
    exact hw (S.range_subset_interior i ⟨p, hp⟩)
  have hsub : connectedComponentIn A (y.1 : X) ⊆ S.piece x := by
    show _ ⊆ connectedComponentIn S.cut x
    exact (connectedComponentIn_mono _ hAcut).trans
      (connectedComponentIn_eq (y.1.2 : (y.1 : X) ∈ connectedComponentIn S.cut x)).ge
  have himg : Subtype.val '' connectedComponentIn (Canon.manifoldBoundary 3 ↥(S.piece x)) y.1 =
      connectedComponentIn A (y.1 : X) := by
    have h1 := NormalSurfaces.TorusUniqueness.image_connectedComponentIn_preimage
      (P := S.piece x) (y := y.1) hyA
    rw [← hbd] at h1
    exact h1.trans <| (connectedComponentIn_mono _ inter_subset_left).antisymm
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hyA) (subset_inter (connectedComponentIn_subset _ _) hsub))
  suffices hT : Nonempty (↥(connectedComponentIn A (y.1 : X)) ≃ₜ Circle × Circle) from
    ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans ((Homeomorph.setCongr himg).trans hT.some)⟩
  rcases hyA with hy | hy
  · obtain ⟨g, hge, hyg, hgE, hgc, -⟩ := exists_end_torus S hy
    refine ⟨(Homeomorph.setCongr ?_).trans hge.toHomeomorph.symm⟩
    rw [NormalSurfaces.TorusUniqueness.connectedComponentIn_eq_of_isClopen
      (hgE.trans subset_union_left) hgc hyg,
      (isPreconnected_range g.continuous).connectedComponentIn hyg]
  · obtain ⟨φ⟩ := h hy
    refine ⟨(Homeomorph.setCongr ?_).trans φ⟩
    refine NormalSurfaces.TorusUniqueness.connectedComponentIn_eq_of_isClopen subset_union_right
      ⟨Canon.isClosed_manifoldBoundary.preimage continuous_subtype_val, ?_⟩ hy
    convert S.isClosed_ends.isOpen_compl.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
    ext ⟨w, hw⟩
    refine ⟨fun hb he => hb (S.ends_subset_interior he), fun he => hw.resolve_left he⟩

/-- **The family of the middles.**  When every piece is Seifert fibred or hyperbolic with a
property of the volume, the middles form a geometric family with that property of the volume. -/
theorem exists_isGeometricFamily_of_pieces (Φ : ℝ≥0∞ → Prop)
    (hpiece : ∀ y ∈ S.cut, Nonempty (SeifertFibration ↥(S.piece y)) ∨
      ∃ H : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 ↥(S.piece y))ᶜ, Φ H.volume) :
    ∃ 𝒯 : Set (Set X), IsGeometricFamily 𝒯 ∧
      ∀ x ∉ ⋃₀ 𝒯, Nonempty (SeifertFibration ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x)) ∨
        ∃ H : Hyperbolic.CompleteStructure
          ↥(connectedComponentIn (⋃₀ 𝒯)ᶜ x \ TopManifold.boundary 3 X), Φ H.volume := by
  obtain ⟨c, hc, h0, hcut, -, hint⟩ := S.exists_collar
  have hd : Disjoint (range c) (TopManifold.boundary 3 X) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← Canon.manifoldBoundary_eq_boundary]
    exact disjoint_left.2 fun z hz hb => hb (hint hz)
  have hX : TopManifold.IsTopologicalManifold 3 X :=
    TopManifold.IsTopologicalManifold.of_chartedSpace
  have hgeo : ∀ x ∉ S.middle, Nonempty (SeifertFibration ↥(connectedComponentIn S.middleᶜ x)) ∨
      ∃ H : Hyperbolic.CompleteStructure
        ↥(connectedComponentIn S.middleᶜ x \ TopManifold.boundary 3 X), Φ H.volume := fun x hx =>
    component_of_pieces S.isCompact_middle hc S.manifoldInterior_middle hd h0 Φ
      (fun y hy => by
        have hy' : y ∈ S.cut := hcut ▸ hy
        have := hpiece y hy'
        rwa [TopBandFamily.piece, ← hcut] at this) hx
  refine ⟨range fun i => range fun k => S.band i (k, 0), ⟨finite_range _, ?_, ?_, fun x hx =>
    (hgeo x hx).imp_right fun ⟨H, _⟩ => ⟨H⟩⟩, hgeo⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact (S.pairwise_disjoint fun h => hne (by rw [h])).mono
      (range_comp_subset_range (fun k => (k, (0 : ℝ))) (S.band i))
      (range_comp_subset_range (fun k => (k, (0 : ℝ))) (S.band j))
  · rintro _ ⟨i, rfl⟩
    let e : Circle × Circle ≃ₜ ↥(range fun k => S.band i (k, 0)) :=
      ((S.isOpenEmbedding i).isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
    exact ⟨⟨e.symm⟩, isTwoSided_range_of_isOpenEmbedding_real (S.isOpenEmbedding i),
      (isLoopIncompressible_of_isPi1Injective
        (TopManifold.isTopologicalManifold_torus.of_homeomorph e)
        (S.isPi1Injective i)).isIncompressible_of_torus hX ⟨e.symm⟩⟩

end Manifold3.GeometricDecompositionTransfer

end

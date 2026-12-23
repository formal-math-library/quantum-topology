/-
The discs of the edges of a tree of pieces are Jordan discs.
-/
import Canon.Lemmas.Kleinian.Jordan.ComponentStabiliser
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeFrontier
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeGroup
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeModelParabolic
import Canon.Lemmas.Manifold3.Pattern.Step.Tiles

/-!
# Edge discs are Jordan discs

An edge group of infinite index in the group of its vertex leaves an element of the group of the
kept faces outside the group of the disc of the edge, so the disc has exterior points.  It is
simply connected, its group is discrete and finitely generated and the points of its frontier are
radial or bounded parabolic.  No accidental parabolic means that no parabolic element is hyperbolic
in a Riemann map's model, so in an atoroidal tree of pieces the disc is a Jordan disc.

## Main results

* `Manifold3.Pattern.TreeOfPieces.exists_notMem_tileStab_edgeFaces`: the element outside.
* `Manifold3.Pattern.TreeOfPieces.isJordanDisc_edgeFaces`: the disc.
* `Manifold3.Pattern.TreeOfPieces.Representatives.isJordanDisc_discs` and
  `Manifold3.Pattern.TreeOfPieces.Representatives.isRadialPoint_or_isBoundedParabolicPoint_discs`:
  the discs of the representative edges, as the assembly asks.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Complex CoxeterExtension Hyperbolic Kleinian Kleinian.Jordan Kleinian.Uniformisation
open MulAction Set
open Kleinian.Gluing (setStabiliser)
open scoped MatrixGroups OnePoint

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) (hD : IsInvariant G D)
  (R : ∀ x, Realisation (stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x)) {x y : V}

include hD in
/-- An edge group of infinite index leaves an element of the group of the kept faces outside the
group of the disc of the edge. -/
theorem exists_notMem_tileStab_edgeFaces (hxy : 𝒯.T.Adj x y)
    (hrel : (𝒯.edgeGroup hD (x, y)).relIndex (𝒯.vertexGroup hD x) = 0) :
    ∃ g ∈ (R x).φ.range ⊔ ((R x).walls.restrict (𝒯.keptFaces x)).group,
      g ∉ (R x).walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
        (𝒯.edgeSymmetries (R x) y) := by
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ : ∃ h ∈ (𝒯.keptToParent hD x).range, h ∉ 𝒯.edgeGroup hD (x, y) := by
    by_contra! h
    rw [← 𝒯.range_keptToParent hD] at hrel
    exact one_ne_zero ((Subgroup.relIndex_eq_one.2 h).symm.trans hrel)
  refine ⟨𝒯.keptHom R x z, 𝒯.keptGroup_eq_sup R x ▸ ⟨z, rfl⟩, fun h => hz ?_⟩
  rw [← 𝒯.map_keptHom_keptEdgeGroup R hxy,
    Subgroup.mem_map_iff_mem (𝒯.keptHom_injective R x)] at h
  rw [← 𝒯.map_keptToParent_keptEdgeGroup hD]
  exact ⟨z, h, rfl⟩

include hD in
/-- **Edge discs are Jordan discs** in an atoroidal tree of pieces. -/
theorem isJordanDisc_edgeFaces (hat : 𝒯.IsAtoroidal hD) (hxy : 𝒯.T.Adj x y) :
    Gluing.IsJordanDisc ((R x).walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries (R x) y)) := by
  have hA := 𝒯.isForgottenClass_edgeFaces (R x) y
  obtain ⟨g, hg, hg'⟩ :=
    𝒯.exists_notMem_tileStab_edgeFaces hD R hxy (hat.relIndex_eq_zero (x, y) hxy)
  have hne := 𝒯.nonempty_edgeFaces hxy
  have := 𝒯.discreteTopology_comap_tileStab_edgeFaces (R x) (y := y)
  have := (𝒯.isSimplyConnected_filledDomain_edgeFaces (R x) hxy).simplyConnectedSpace
  have hext := hA.nonempty_compl_closure (R x).walls_isLocallyFinite (R x).walls_isPermutedBy
    (𝒯.isPermutedBy_keptFaces (R x)) hne hg hg'
  have hfg := 𝒯.fg_comap_tileStab_edgeFaces (R x) hxy
  exact isJordanDisc_of_radial_or_bounded hfg RightAngledWalls.isOpen_filledDomain hext
    (Hyperbolic.frontier_nontrivial RightAngledWalls.isOpen_filledDomain
      (RightAngledWalls.nonempty_filledDomain hne) hext)
    (fun b hb p hp => (RightAngledWalls.moebiusAtInfinity_image_filledDomain hb).subset
      (mem_image_of_mem _ hp))
    (fun p hp => 𝒯.isRadialPoint_or_isBoundedParabolicPoint_edgeFaces (R x) hxy hfg hext hp)
    fun φ h m himg hd hi hφ p hpar =>
      𝒯.sq_trace_le_four_of_isParabolic_edge hD hat R hxy hd hi hφ himg p hpar

namespace Representatives

variable {𝒯} {I J : Type} (r : 𝒯.Representatives I J)

include hD in
/-- The discs of the representative edges are Jordan discs. -/
theorem isJordanDisc_discs (hat : 𝒯.IsAtoroidal hD) (j : J) :
    Gluing.IsJordanDisc (r.discs R j) :=
  𝒯.isJordanDisc_edgeFaces hD R hat (r.adj_vert j)

include hD in
/-- The frontier points of the disc of a representative edge are radial or bounded parabolic for
its stabiliser in the group of the kept faces. -/
theorem isRadialPoint_or_isBoundedParabolicPoint_discs (hat : 𝒯.IsAtoroidal hD) (j : J)
    {p : OnePoint ℂ}
    (hp : p ∈ frontier (r.discs R j)) :
    IsRadialPoint
        ((𝒯.keptGroup R (r.vert (r.piece j)) ⊓ setStabiliser (r.discs R j)).comap moebius) p ∨
      IsBoundedParabolicPoint
        ((𝒯.keptGroup R (r.vert (r.piece j)) ⊓ setStabiliser (r.discs R j)).comap moebius)
        (frontier (r.discs R j)) p := by
  have e : 𝒯.keptGroup R (r.vert (r.piece j)) ⊓ setStabiliser (r.discs R j) = _ :=
    (r.isTiledBy R (fun _ => id) (r.piece j)).stab_eq (j := j) rfl
  rw [e]
  obtain ⟨g, hg, hg'⟩ := 𝒯.exists_notMem_tileStab_edgeFaces hD R (r.adj_vert j)
    (hat.relIndex_eq_zero (_, _) (r.adj_vert j))
  exact 𝒯.isRadialPoint_or_isBoundedParabolicPoint_edgeFaces (R _) (r.adj_vert j)
    (𝒯.fg_comap_tileStab_edgeFaces (R _) (r.adj_vert j))
    ((𝒯.isForgottenClass_edgeFaces (R _) _).nonempty_compl_closure (R _).walls_isLocallyFinite
      (R _).walls_isPermutedBy (𝒯.isPermutedBy_keptFaces (R _))
      (𝒯.nonempty_edgeFaces (r.adj_vert j)) hg hg') hp

end Representatives

end Manifold3.Pattern.TreeOfPieces

end

/-
The frontier of the disc of an edge, for the stabiliser of the disc.
-/
import Canon.Lemmas.Hyperbolic.Reflection.TileRadial
import Canon.Lemmas.Hyperbolic.Reflection.TileStabiliser
import Canon.Lemmas.Kleinian.Jordan.ComponentTranslates
import Canon.Lemmas.Manifold3.Pattern.Step.EdgeClass

/-!
# The frontier of the disc of an edge

In the realisation of a child every point at infinity is radial or a cusp of full rank. The frontier
of the translates of the disc of an edge under the group of the kept faces has no isolated point and
lies in no translate of the cap of a new face, so its points are radial or bounded parabolic for
that group on it, and hence the frontier points of the disc are so for the group of the disc.

## Main results

* `Manifold3.Pattern.TreeOfPieces.isRadialPoint_or_isBoundedParabolicPoint_edgeFaces`: the theorem.
-/

open Hyperbolic Set Filter Topology
open scoped MatrixGroups OnePoint

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D σ V K N) {x : V}
  (R : Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))

/-- **The frontier points of the disc of an edge** are radial or bounded parabolic for the group of
the disc. -/
theorem isRadialPoint_or_isBoundedParabolicPoint_edgeFaces {y : V} (hxy : 𝒯.T.Adj x y)
    (hfg : ((R.walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries R y)).comap moebius).FG)
    (hext : (closure (R.walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries R y)))ᶜ.Nonempty)
    {z : OnePoint ℂ}
    (hz : z ∈ frontier (R.walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y)
      (𝒯.edgeSymmetries R y))) :
    Kleinian.IsRadialPoint ((R.walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
        (𝒯.edgeSymmetries R y)).comap moebius) z ∨
      Kleinian.IsBoundedParabolicPoint ((R.walls.tileStab (𝒯.keptFaces x) (𝒯.edgeFaces x y)
          (𝒯.edgeSymmetries R y)).comap moebius)
        (frontier (R.walls.filledDomain (𝒯.keptFaces x) (𝒯.edgeFaces x y)
          (𝒯.edgeSymmetries R y))) z := by
  set P := R.walls
  set A := 𝒯.edgeFaces x y
  set U := P.filledDomain (𝒯.keptFaces x) A (𝒯.edgeSymmetries R y)
  set H := (P.tileStab (𝒯.keptFaces x) A (𝒯.edgeSymmetries R y)).comap moebius
  set ΓK := (R.φ.range ⊔ (P.restrict (𝒯.keptFaces x)).group).comap moebius
  have hA := 𝒯.isForgottenClass_edgeFaces R y
  have : SimplyConnectedSpace U := 𝒯.isSimplyConnected_filledDomain_edgeFaces R hxy
  have : DiscreteTopology ((R.φ.range ⊔ P.group).comap moebius) :=
    R.discreteTopology_comap le_rfl
  have : DiscreteTopology ΓK := R.discreteTopology_comap (R.sup_restrict_group_le _)
  have hU : IsOpen U := RightAngledWalls.isOpen_filledDomain
  have hfront : (frontier U).Nontrivial := frontier_nontrivial hU
    (RightAngledWalls.nonempty_filledDomain (𝒯.nonempty_edgeFaces hxy)) hext
  have hinv : ∀ h ∈ H, ∀ w, moebiusAtInfinity h w ∈ U ↔ w ∈ U := fun h hh w => by
    have e := RightAngledWalls.moebiusAtInfinity_image_filledDomain hh
    refine ⟨fun hw => ?_, fun hw => e.subset (mem_image_of_mem _ hw)⟩
    obtain ⟨u, hu, hue⟩ := e.symm.subset hw
    rwa [← (Kleinian.Deformation.moebiusHomeomorph h).injective hue]
  have hprec : ∀ γ ∈ ΓK, ∀ w ∈ U, moebiusAtInfinity γ w ∈ U → γ ∈ H := fun γ hγ w hw hγw =>
    hA.mem_tileStab_of_filled R.walls_isLocallyFinite R.walls_isPermutedBy
      (𝒯.isPermutedBy_keptFaces R) hγ
      ⟨sphereMap (moebius γ) w, mem_image_of_mem _ hw, by rwa [sphereMap_moebius]⟩
  refine Kleinian.Jordan.isRadialPoint_or_isBoundedParabolicPoint_of_translates hU hinv hprec
    (Subgroup.comap_mono hA.tileStab_le) hfg RightAngledWalls.neg_one_mem_comap_tileStab hext
    hfront (fun w hw => ?_) hz
  exact R.walls_isPermutedBy.isRadialPoint_or_isBoundedParabolicPoint_comap R.walls_isLocallyFinite
    (hfront.mono (Kleinian.Jordan.frontier_subset_frontier_translates hU hinv hprec))
    (fun v hv h hh i hi => hA.sphereMap_notMem_cap_of_mem_frontier R.walls_isLocallyFinite
      R.walls_isPermutedBy (𝒯.isPermutedBy_keptFaces R) hv hh hi) hw
    (Kleinian.Jordan.accPt_of_mem_frontier_translates hU hinv hprec hext hfront hw)
    (R.conical_or_cusp w)

end Manifold3.Pattern.TreeOfPieces

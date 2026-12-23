/-
Closed Haken Seifert manifolds have normal codes.
-/
import Canon.Lemmas.LowDimensionalTopology.ClosedFibred.Normal
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Manifold3.Hierarchy.Proofs.InputPieces
import Canon.Lemmas.Manifold3.SeifertFibred.ExistsNormalised
import Canon.Manifold3.SeifertInvariants.Proofs.MarkedPresentation.Exists
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ClosedFibred.SurfaceQuotient
import Canon.Lemmas.Manifold3.SeifertFibred.InvariantsUnique
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.Smoothing

/-!
# Codes of closed Haken Seifert manifolds

The group of a witness surface of a closed Haken manifold maps onto the free abelian group of
rank two, so no cyclic subgroup of the fundamental group has finite index.  So a Seifert fibration
has a normal code, and its group presents the fundamental group.

## Main results

* `LowDimensionalTopology.ClosedFibred.index_zpowers_eq_zero_of_closed`: no cyclic subgroup of finite index.
* `LowDimensionalTopology.ClosedFibred.exists_code`: the code.
-/

open Set Function Metric Topology Manifold3 NormalSurfaces.Haken NormalSurfaces.Haken.Hierarchy
open scoped Manifold ContDiff

namespace LowDimensionalTopology.ClosedFibred

variable {M : Type} [TopologicalSpace M]

/-- **A closed Haken manifold has no cyclic subgroup of finite index in its group.** -/
theorem index_zpowers_eq_zero_of_closed (hH : IsTopologicalHaken M)
    (hb : Canon.manifoldBoundary 3 M = ∅) (x : M) (z : FundamentalGroup M x) :
    (Subgroup.zpowers z).index = 0 := by
  obtain ⟨hcpt, hconn, hM, ⟨o⟩, -, S, hw⟩ := hH
  have := hcpt
  have := hconn
  have hor := isOrientableManifold_of_orientation hM o
  have := hM.t2Space
  have hinj := isPi1Injective_of_isWitness hM hw
  obtain ⟨-, h2, -, hS, hSb', hScl, hne, hsph, hproj, -⟩ := hw
  have hSb : Canon.manifoldBoundary 2 S = ∅ := eq_empty_of_forall_notMem fun y hy => by
    have := hSb' y ((TopManifold.boundary_eq_other_of_other hS.toOther).symm ▸ hy)
    rw [hM.boundary_eq_other, hb] at this
    exact this
  obtain ⟨s₀, hs₀⟩ := hne
  have hC := isWitness_connectedComponentIn hM hScl.isCompact
    (h2.toOther hM hS) hS.toOther hSb hinj hs₀ ⟨fun φ => hsph s₀ hs₀ ⟨φ⟩⟩
    ⟨fun φ => hproj s₀ hs₀ (Canon.nonempty_homeomorph_realProjectivePlane_iff.1 ⟨φ⟩)⟩
  obtain ⟨hK, hCc, -, hC2, -⟩ := hC
  obtain ⟨b, hbe, h0, hn⟩ := (Manifold3.isTwoSided_iff_of_isCompact hK).1 hC2
  obtain ⟨c, hc, hc0⟩ := Manifold3.exists_isOpenEmbedding_real_of_bicollarNhd hK hbe h0 hn
  let C : Canon.TwoSidedCut M := ⟨connectedComponentIn S s₀, c, hK, hc, hc0⟩
  have : ConnectedSpace C.surface := isConnected_iff_connectedSpace.1 hCc
  have : CompactSpace C.surface := isCompact_iff_compactSpace.1 C.isCompact
  have hi : IsOpenEmbedding (inclusion (connectedComponentIn_subset S s₀)) := by
    have := hS.toOther.locallyPathConnectedSpace
    refine ⟨.inclusion _, ?_⟩
    rw [range_inclusion]
    show IsOpen (Subtype.val ⁻¹' connectedComponentIn S s₀ : Set S)
    rw [connectedComponentIn_eq_image hs₀, preimage_image_eq _ Subtype.val_injective]
    exact isOpen_connectedComponent
  have hCb : Canon.manifoldInterior 2 C.surface = univ :=
    Canon.manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun y hy =>
      (hSb.subset ((Canon.mem_manifoldBoundary_iff_of_isOpenEmbedding hi y).2 hy)).elim)
  let s : C.surface := Classical.arbitrary _
  obtain ⟨f, hf⟩ := exists_surjective_surface (C.isOrientableManifold_surface hor hCb) hCb
    ⟨fun φ => hsph s₀ hs₀ ⟨φ⟩⟩ s
  have := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPathConnected s.1 x
  refine index_zpowers_eq_zero (e.toMonoidHom.comp
    (FundamentalGroup.map (ContinuousMap.mk Subtype.val : C(C.surface, M)) s)) ?_ f hf z
  exact e.injective.comp ((hinj.connectedComponentIn s₀) s)

/-- **The group of a closed Seifert manifold has admissible invariants**, when no cyclic subgroup
has finite index. -/
theorem exists_admissible_group (hM : TopManifold.IsTopologicalManifold 3 M) [CompactSpace M]
    [ConnectedSpace M] (hor : Canon.IsOrientableManifold 3 M) (hirr : Canon.IsIrreducible M)
    (hb : Canon.manifoldBoundary 3 M = ∅) (S : SeifertFibration M) (x : M)
    (hno : ∀ z : FundamentalGroup M x, (Subgroup.zpowers z).index = 0) :
    ∃ (ε : Bool) (g r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (b : ℤ), IsAdmissible ε g α β ∧
      Nonempty (NormalSurfaces.SeifertClass.SeifertGroup ε g α β b ≃* FundamentalGroup M x) := by
  obtain ⟨N, hN, ⟨e⟩, -⟩ := Canon.IsIrreducible.exists_smoothModel hirr hor hb
  have := hM.t2Space
  have := e.compactSpace
  have := e.t2Space
  have : IsManifold (𝓡 3) 1 N.carrier := IsManifold.of_le (n := ∞) (by simp)
  let o := Manifold.Orientation.ofOther N.orientation
  let T := S.map e
  obtain ⟨I, ⟨hI, hinv⟩, -⟩ := T.existsUnique_normalised o
  obtain ⟨r, α, β, hp, ⟨P⟩⟩ := NormalSurfaces.SeifertClass.exists_markedPresentation hinv
  have := hM.toOther.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let q : NormalSurfaces.SeifertClass.SeifertGroup I.orientableBase I.genus α β I.b ≃*
      FundamentalGroup M x :=
    P.presentation.trans ((MulEquiv.ofBijective _
      (FundamentalGroup.map_homeomorph_bijective e.symm _)).trans
      (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ x))
  have hadm : IsAdmissible I.orientableBase I.genus α β := by
    refine isAdmissible_of_index_zpowers (b := I.b) (fun i => ?_) ?_ fun z => ?_
    · obtain ⟨h0, h1, -⟩ := hI (α i, β i) (hp ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))
      exact ⟨h0, h1⟩
    · exact NormalSurfaces.SeifertClass.genus_ne_zero_of_hasInvariants hinv
    · rw [← Subgroup.index_map_equiv _ q, MonoidHom.map_zpowers]
      exact hno _
  exact ⟨_, _, _, α, β, I.b, hadm, ⟨q⟩⟩

/-- **A closed Haken Seifert manifold has a normal code**, of the group of the manifold. -/
theorem exists_code (hH : IsTopologicalHaken M) (hb : Canon.manifoldBoundary 3 M = ∅)
    (S : SeifertFibration M) (x : M) :
    ∃ c : SeifertCode, isNormalCode c = true ∧
      Nonempty (FundamentalGroup M x ≃* listedGroup (presentation c)) := by
  have hno := index_zpowers_eq_zero_of_closed hH hb
  obtain ⟨hcpt, hconn, hM, ⟨o₀⟩, hirr, -⟩ := hH
  have := hcpt
  have := hconn
  have hor := isOrientableManifold_of_orientation hM o₀
  obtain ⟨ε, g, r, α, β, b, hadm, ⟨q⟩⟩ :=
    exists_admissible_group hM hor (hirr.toOther hM) hb S x (hno x)
  let J : Invariants := ⟨ε, g, r, α, β, b⟩
  refine ⟨J.code, (isNormalCode_iff _).2 ?_, ?_⟩
  · rw [Invariants.ofCode_code]
    exact hadm
  · have hg : Nonempty ((ofCode J.code).group ≃* J.group) := by
      rw [Invariants.ofCode_code]
      exact ⟨MulEquiv.refl _⟩
    obtain ⟨u⟩ := hg
    obtain ⟨w⟩ := nonempty_presentation_iso J.code
    exact ⟨(q.symm.trans u.symm).trans w⟩

end LowDimensionalTopology.ClosedFibred

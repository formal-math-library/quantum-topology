/-
The tree of the free group of the space of fibres of a bordered Seifert piece.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.SlopeFibre
import Canon.Manifold3.TorusDecomposition.Proofs.InteriorEnds
import Canon.Manifold3.ThurstonNorm.Proofs.Smoothing.BoundaryCurves
import Canon.Lemmas.NormalSurfaces.SeifertBase.Charts
import Canon.Lemmas.NormalSurfaces.SeifertBase.FreeTree
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Surface
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced

/-!
# The tree of the space of fibres

A piece is pushed into its interior, so its image in the space of fibres lies in a compact
subsurface with boundary of the points under interior points, which has a free group.  A push
that leaves one fibre in the image kills every orbit class, and the kernel lies in that of the
projection.  The tree of the free group is the first of the two trees of the piece.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_baseTree`: the tree.

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon FundamentalGroup
open scoped Manifold ContDiff

noncomputable section

namespace NormalSurfaces.TorusUniqueness

/-- The class of a constant curve is trivial. -/
theorem curveClass_const {Y : Type*} [TopologicalSpace Y] (y : Y) :
    curveClass (ContinuousMap.const Circle y) = 1 :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

variable {X : Type} [TopologicalSpace X] (hX : IsToralPiece X)
include hX

/-- The points under interior points of a piece have a free group on each compact connected
part, in the form that is used: a map into it factors through a free group. -/
theorem exists_compact_free (S : Manifold3.SeifertFibration X)
    {C : Set (SeifertBase.baseInterior S)}
    (hC : IsCompact C) (hC' : IsConnected C) :
    ∃ L : Set (SeifertBase.baseInterior S), C ⊆ L ∧
      ∀ y : L, IsFreeGroup (FundamentalGroup L y) := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  have := S.t2Space_fibreSpace
  have := S.secondCountableTopology_fibreSpace
  have : CompactSpace (Quotient S.fibres) :=
    ⟨S.fibreMk_surjective.range_eq ▸ isCompact_range S.continuous_fibreMk⟩
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  have : SecondCountableTopology (SeifertBase.baseInterior S) :=
    IsInducing.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace (SeifertBase.baseInterior S) :=
    (SeifertBase.isOpen_baseInterior S).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have himage : SeifertBase.baseInterior S = S.fibreMk '' Canon.manifoldInterior 3 X := by
    ext b
    obtain ⟨y, rfl⟩ := S.fibreMk_surjective b
    refine ⟨fun h => ⟨y, by_contra fun hy => h ⟨y, hbe ▸ hy, rfl⟩, rfl⟩, ?_⟩
    rintro ⟨z, hz, hzy⟩ ⟨w, hw, hwy⟩
    exact (hbe ▸ S.mem_boundary_of_rel hw (S.fibreMk_eq_iff.1 (hzy.trans hwy.symm)) :
      z ∈ Canon.manifoldBoundary 3 X) hz
  have : PreconnectedSpace (SeifertBase.baseInterior S) := by
    refine isPreconnected_iff_preconnectedSpace.1 ?_
    rw [himage]
    exact (hX.isOrientableManifold.1.isPreconnected_manifoldInterior).image _
      S.continuous_fibreMk.continuousOn
  have : NoncompactSpace (SeifertBase.baseInterior S) := by
    refine not_compactSpace_iff.1 fun hc => ?_
    have hcl : IsClosed (SeifertBase.baseInterior S) :=
      (isCompact_iff_compactSpace.2 hc).isClosed
    obtain ⟨b, hb⟩ := hX.boundary_nonempty
    obtain ⟨c, hcC⟩ := hC'.nonempty
    have huniv := (show IsClopen _ from ⟨hcl, SeifertBase.isOpen_baseInterior S⟩).eq_univ ⟨_, c.2⟩
    have hmem : S.fibreMk b ∈ SeifertBase.baseInterior S := huniv ▸ mem_univ _
    exact hmem ⟨b, hbe ▸ hb, rfl⟩
  obtain ⟨𝒜, h𝒜, hcov⟩ :=
    Canon.exists_isSmoothFamily_cover (SeifertBase.exists_plane_chart S)
  obtain ⟨cs, hm, -⟩ := Manifold3.exists_chartedSpace_of_isSmoothFamily h𝒜 hcov
  let := cs
  have := hm
  obtain ⟨L, hL, hL', hCL, csL, hmL, y, hy⟩ := Canon.exists_compactDomain hC hC'
  let := csL
  have := hmL
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have : ConnectedSpace L := isConnected_iff_connectedSpace.1 hL'
  exact ⟨L, hCL, fun z => Canon.SurfaceCells.isFreeGroup_of_not_mem_interior
    (I := 𝓡∂ 2) finrank_euclideanSpace_fin hy z⟩

/-- The group of a piece maps to a free group, killing the orbit classes, with a kernel inside
that of the projection to the space of fibres. -/
theorem exists_freeQuotient (S : Manifold3.SeifertFibration X) (x : X) :
    ∃ (α : Type) (ρ : FundamentalGroup X x →* FreeGroup α),
      (∀ g, ρ g = 1 →
        FundamentalGroup.map (⟨S.fibreMk, S.continuous_fibreMk⟩ : C(X, Quotient S.fibres)) x g
          = 1) ∧
      ∀ d : FundamentalGroup X x, TorusFamily.IsOrbitClass S d → ρ d = 1 := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have : T2Space X := S.isOrientableManifold.t2Space
  have := hX.isOrientableManifold.1.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hbe : TopManifold.boundary 3 X = Canon.manifoldBoundary 3 X :=
    TopManifold.boundary_eq_other_of_other hX.isIrreducible.1
  obtain ⟨C⟩ := hX.isOrientableManifold.1.nonempty_collarPush
  -- one interior fibre
  obtain ⟨ψ₀, -, -, -⟩ :=
    TorusFamily.exists_pushIn C (s := 1 / 2) (by norm_num) le_rfl
  let y₀ : X := ψ₀ x
  have hy₀ : y₀ ∈ Canon.manifoldInterior 3 X := (ψ₀ x).2
  obtain ⟨K, hK⟩ := TorusFamily.exists_fibreModel S y₀
  let γ : C(Circle, X) := K.loop ⟨y₀, interior_subset hK⟩
  have hγ1 : γ 1 = y₀ := K.loop_one _
  have hγrel : ∀ z, S.fibres.r y₀ (γ z) := fun z =>
    (K.range_loop ⟨y₀, interior_subset hK⟩).subset (mem_range_self z)
  have hγint : range γ ⊆ Canon.manifoldInterior 3 X := by
    rintro _ ⟨z, rfl⟩
    by_contra h
    exact (hbe ▸ S.mem_boundary_of_rel (hbe.symm ▸ h) (hγrel z) :
      y₀ ∈ Canon.manifoldBoundary 3 X) hy₀
  obtain ⟨s, hs, hs4, hheight⟩ :=
    TorusFamily.exists_height_lt C (isCompact_range γ.continuous) hγint
  obtain ⟨ψ, hψ, hψval, ⟨H⟩⟩ := TorusFamily.exists_pushIn C hs (hs4.trans (by norm_num))
  let val : C(Canon.manifoldInterior 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmem : ∀ z, ∃ w, (ψ w : X) = γ z := fun z => by
    have : γ z ∈ range (C.push s) := by
      rw [TorusFamily.range_push C hs.le (hs4.trans (by norm_num))]
      rintro ⟨p, hp, hpz⟩
      exact (hheight p (hpz ▸ mem_range_self z)).not_gt hp
    obtain ⟨w, hw⟩ := this
    exact ⟨w, (hψval w).trans hw⟩
  choose γ' hγ' using hmem
  have hγ'c : Continuous γ' := hψ.isInducing.continuous_iff.2
    (IsInducing.subtypeVal.continuous_iff.2 (γ.continuous.congr fun z => (hγ' z).symm))
  let g' : C(Circle, X) := ⟨γ', hγ'c⟩
  -- the compact part of the space of fibres
  have hbase : ∀ w, S.fibreMk (ψ w : X) ∈ SeifertBase.baseInterior S := fun w ⟨b, hb, hbw⟩ =>
    (hbe ▸ S.mem_boundary_of_rel hb (S.fibreMk_eq_iff.1 hbw.symm) :
      (ψ w : X) ∈ Canon.manifoldBoundary 3 X) (ψ w).2
  let Φ : C(X, SeifertBase.baseInterior S) := ⟨fun w => ⟨S.fibreMk (ψ w : X), hbase w⟩,
    (S.continuous_fibreMk.comp (continuous_subtype_val.comp ψ.continuous)).subtype_mk _⟩
  obtain ⟨L, hL, hfree⟩ := exists_compact_free hX S (isCompact_range Φ.continuous)
    (isConnected_range Φ.continuous)
  let Φ' : C(X, L) := ⟨fun w => ⟨Φ w, hL (mem_range_self w)⟩, Φ.continuous.subtype_mk _⟩
  have := hfree (Φ' x)
  let e := IsFreeGroup.toFreeGroup (FundamentalGroup L (Φ' x))
  refine ⟨_, e.toMonoidHom.comp (FundamentalGroup.map Φ' x), fun g hg => ?_, fun d hd => ?_⟩
  · have h1 : FundamentalGroup.map Φ' x g = 1 := e.injective (hg.trans (map_one e).symm)
    let ι : C(L, Quotient S.fibres) :=
      ⟨fun b => ((b : SeifertBase.baseInterior S) : Quotient S.fibres), by fun_prop⟩
    let π : C(X, Quotient S.fibres) := ⟨S.fibreMk, S.continuous_fibreMk⟩
    have h2 : FundamentalGroup.map (π.comp (val.comp ψ)) x g = 1 := by
      have h3 : FundamentalGroup.map (ι.comp Φ') x g = 1 := by
        rw [map_comp_apply, h1]
        exact map_one _
      exact h3
    let P := (ContinuousMap.Homotopy.refl π).comp H
    have h4 := map_eq_mulEquivOfPath_of_homotopy P.symm x g
    exact h4.trans ((congrArg _ h2).trans (map_one _))
  · refine (congrArg e ?_).trans (map_one e)
    -- the orbit class moves to the fibre, and the fibre is killed
    let l : Path x y₀ := PathConnectedSpace.somePath _ _
    have hker : ∀ {u v : X} (r : Path u v) (a : FundamentalGroup X u),
        FundamentalGroup.map Φ' v (fundamentalGroupMulEquivOfPath r a) = 1 →
          FundamentalGroup.map Φ' u a = 1 := fun r a h => by
      rw [map_fundamentalGroupMulEquivOfPath] at h
      exact (fundamentalGroupMulEquivOfPath _).injective (h.trans (map_one _).symm)
    have hγ'γ : g'.Homotopic γ := by
      have h1 : (val.comp ψ).comp g' = γ := ContinuousMap.ext hγ'
      have h2 := ContinuousMap.Homotopic.comp
        (show (ContinuousMap.id X).Homotopic (val.comp ψ) from ⟨H⟩) (.refl g')
      rwa [h1, ContinuousMap.id_comp] at h2
    obtain ⟨r, hr⟩ := exists_path_of_homotopic (f := g') (f' := γ) rfl hγ1 hγ'γ
    have hkill : FundamentalGroup.map Φ' (g' 1) (curveClass g') = 1 := by
      rw [← curveClass_comp]
      have hconst : Φ'.comp g' = ContinuousMap.const Circle (Φ' (g' 1)) :=
        ContinuousMap.ext fun z => Subtype.ext (Subtype.ext (by
          show S.fibreMk (ψ (γ' z) : X) = S.fibreMk (ψ (γ' 1) : X)
          rw [hγ', hγ', hγ1]
          exact (S.fibreMk_eq_iff.2 (hγrel z)).symm))
      have key : ∀ k : C(Circle, L), k = ContinuousMap.const Circle (Φ' (g' 1)) →
          curveClass k = 1 := by
        rintro _ rfl
        exact curveClass_const _
      exact key _ hconst
    have hloop : FundamentalGroup.map Φ' y₀ (K.loopClass ⟨y₀, interior_subset hK⟩ rfl) = 1 := by
      refine hker r.symm _ ?_
      rw [show K.loopClass ⟨y₀, interior_subset hK⟩ rfl =
          fundamentalGroupMulEquivOfPath r (curveClass g') by
            rw [curveClass_eq_mapOfEq, hr]
            rfl, fundamentalGroupMulEquivOfPath_symm_apply]
      exact hkill
    refine hker l d ?_
    rcases (hd.mulEquivOfPath l).eq_or_inv K hK with h | h <;> rw [h]
    · exact hloop
    · rw [map_inv, hloop, inv_one]

/-- The tree of the free group of the space of fibres: the stabilisers are killed by the
projection and the orbit classes fix every vertex. -/
theorem exists_baseTree (S : Manifold3.SeifertFibration X) (x : X) :
    ∃ (V : Type) (_ : MulAction (FundamentalGroup X x) V) (T : SimpleGraph V),
      T.IsTree ∧ Canon.TreeSplitting.PreservesAdj (FundamentalGroup X x) T ∧
        Canon.TreeSplitting.NoInversion (FundamentalGroup X x) T ∧
        (∀ (g : FundamentalGroup X x) (v : V), g • v = v →
          FundamentalGroup.map (⟨S.fibreMk, S.continuous_fibreMk⟩ : C(X, Quotient S.fibres)) x g
            = 1) ∧
        ∀ d : FundamentalGroup X x, TorusFamily.IsOrbitClass S d → ∀ v : V, d • v = v := by
  classical
  obtain ⟨α, ρ, hker, horb⟩ := exists_freeQuotient hX S x
  let : MulAction (FundamentalGroup X x) (FreeGroup α) :=
    MulAction.compHom (FreeGroup α) ρ
  have hsmul : ∀ (g : FundamentalGroup X x) (v : FreeGroup α), g • v = ρ g * v := fun _ _ => rfl
  refine ⟨FreeGroup α, inferInstance, SimpleGraph.mulCayley (range FreeGroup.of),
    SeifertBase.isTree_mulCayley_freeGroup, fun g u v h => ?_, fun g u v h hgu hgv => ?_,
    fun g v h => hker g ?_, fun d hd v => ?_⟩
  · rw [hsmul, hsmul]
    exact SimpleGraph.mulCayley_adj_mul_iff_right.2 h
  · rw [hsmul] at hgu hgv
    have h2 : ρ g ^ 2 * u = 1 * u := by rw [pow_two, mul_assoc, hgu, hgv, one_mul]
    have h1 : ρ g = 1 := (pow_eq_one_iff_left two_ne_zero).1 (mul_right_cancel h2)
    rw [h1, one_mul] at hgu
    exact h.ne hgu
  · rw [hsmul] at h
    exact mul_eq_right.1 h
  · rw [hsmul, horb d hd, one_mul]

end NormalSurfaces.TorusUniqueness

end

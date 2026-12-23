import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceWalls
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.LiftWalls
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.PieceTransfer
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Undoing a surface cut on universal covers

A manifold is cut along a π₁-injective surface each component of which has edge or an infinite
fundamental group. The universal
cover is exhausted by balls when those of the components of the cut side are, and the fundamental
groups of these components inject.

## Main results

* `Canon.CutFrame.isBallExhausted_universalCover`
* `Canon.CutFrame.homotopic_refl_of_component`
-/

noncomputable section

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

universe u

/-- A loop that dies in a space dies also when it is read through a map homotopic to the
identity. -/
theorem homotopic_refl_map_of_homotopic_id {X : Type*} [TopologicalSpace X] {f : C(X, X)}
    (hf : (ContinuousMap.id X).Homotopic f) {a : X} {γ : Path a a}
    (h : (γ.map f.continuous).Homotopic (Path.refl (f a))) : γ.Homotopic (Path.refl a) := by
  obtain ⟨F⟩ := hf
  have h5 := Path.Homotopic.map_trans_evalAt F γ
  rw [← Path.Homotopic.Quotient.eq] at h5 h ⊢
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_refl] at h5 h ⊢
  rw [h, Path.Homotopic.Quotient.trans_refl] at h5
  have h6 := congrArg (fun z => z.trans (Path.Homotopic.Quotient.mk (F.evalAt a)).symm) h5
  simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, ContinuousMap.coe_id, Path.map_id, id_eq] using h6

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

namespace CutFrame

variable (D : CutFrame S)

/-- A loop of a component of the cut side that dies in the manifold dies in the component. -/
theorem homotopic_refl_of_component (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hbd : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty ∨
      ∀ y : connectedComponentIn S x, Infinite (FundamentalGroup (connectedComponentIn S x) y))
    {y : M}
    (a : connectedComponentIn {x | 1 / 2 ≤ D.cutFunction x} y) (γ : Path a a)
    (hγ : (γ.map continuous_subtype_val).Homotopic (Path.refl (a : M))) :
    γ.Homotopic (Path.refl a) := by
  obtain ⟨ι, 𝒲, hcore, hwall⟩ := D.exists_walls hS hinj hbd
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  obtain ⟨W, _, q, hq⟩ := (isTopologicalManifoldWithBoundary_of_chartedSpace
    (n := 3) (M := M)).exists_isUniversalCover
  have : T2Space W := t2Space_of_isCoveringMap hq.isCoveringMap
  obtain ⟨Φ, hΦ⟩ := D.exists_homeomorph_core hS.1
  let Q := {x | 1 / 2 ≤ D.cutFunction x}
  -- the loop pulled back to what is left off the walls
  let toQ : connectedComponentIn Q y → Q := fun z => ⟨z, connectedComponentIn_subset _ _ z.2⟩
  have htoQ : Continuous toQ := continuous_subtype_val.subtype_mk _
  let b : D.cutCore := Φ.symm (toQ a)
  let δ : Path b b := (γ.map htoQ).map Φ.symm.continuous
  have hδ : (δ.map continuous_subtype_val).Homotopic (Path.refl (b : M)) := by
    refine homotopic_refl_map_of_homotopic_id (D.homotopic_id_cutPush hS.1) ?_
    have hb : (⟨D.cutPush, D.continuous_cutPush hS.1⟩ : C(M, M)) b = a := by
      show D.cutPush b = a
      rw [← hΦ, Φ.apply_symm_apply]
    convert hγ.pathCast hb hb using 1
    · ext t
      show D.cutPush (Φ.symm (toQ (γ t))) = γ t
      rw [← hΦ, Φ.apply_symm_apply]
    · ext t
      exact hb
  -- it lies in one piece, where it dies
  let P := connectedComponentIn (𝒲.core ∅) (b : M)
  have hmem : ∀ t, (δ t : M) ∈ P := fun t =>
    (isPreconnected_range (continuous_subtype_val.comp δ.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val δ.source⟩ (range_subset_iff.2 fun s => hcore.symm.subset (δ s).2)
      (mem_range_self t)
  let b' : P := ⟨b, mem_connectedComponentIn (hcore.symm.subset b.2)⟩
  let δ' : Path b' b' :=
    { toFun := fun t => ⟨δ t, hmem t⟩
      source' := Subtype.ext (show (δ 0 : M) = b by rw [δ.source])
      target' := Subtype.ext (show (δ 1 : M) = b by rw [δ.target]) }
  have hd := 𝒲.homotopic_refl_of_piece hq hwall b' δ' hδ
  -- and pushed forward
  have hback : ∀ z : P, (Φ ⟨z, hcore.subset (connectedComponentIn_subset _ _ z.2)⟩ : M) ∈
      connectedComponentIn Q y := fun z => by
    let f : P → M := fun z => Φ ⟨z, hcore.subset (connectedComponentIn_subset _ _ z.2)⟩
    have hf : Continuous f := continuous_subtype_val.comp
      (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))
    have : PreconnectedSpace P :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    rw [connectedComponentIn_eq a.2]
    refine (isPreconnected_range hf).subset_connectedComponentIn ⟨b', ?_⟩
      (range_subset_iff.2 fun w => (Φ _).2) (mem_range_self z)
    exact congrArg Subtype.val (Φ.apply_symm_apply (toQ a))
  let back : C(P, connectedComponentIn Q y) := ⟨fun z => ⟨_, hback z⟩, by fun_prop⟩
  have hb' : back b' = a := Subtype.ext (show (Φ b : M) = a by rw [Φ.apply_symm_apply])
  convert (hd.map back).pathCast hb'.symm hb'.symm using 1
  · ext t
    show (γ t : M) = Φ (Φ.symm (toQ (γ t)))
    rw [Φ.apply_symm_apply]
  · ext t
    exact congrArg Subtype.val hb'.symm

omit [ConnectedSpace M] in
/-- If the universal covers of the components of the cut side are exhausted by balls, so are
those of the manifold. -/
theorem isBallExhausted_universalCover (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hbd : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty ∨
      ∀ y : connectedComponentIn S x, Infinite (FundamentalGroup (connectedComponentIn S x) y))
    [LocallyPathConnectedSpace ↥{x | 1 / 2 ≤ D.cutFunction x}]
    (hball : ∀ y, 1 / 2 ≤ D.cutFunction y → ∀ (V : Type u) [TopologicalSpace V]
      (g : V → connectedComponentIn {x | 1 / 2 ≤ D.cutFunction x} y),
        IsUniversalCover g → IsBallExhausted 3 (univ : Set V))
    (V : Type u) [TopologicalSpace V] (g : V → M) (hg : IsUniversalCover g) :
    IsBallExhausted 3 (univ : Set V) := by
  obtain ⟨ι, 𝒲, hcore, hwall⟩ := D.exists_walls hS hinj hbd
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have : LocallyPathConnectedSpace M := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have hgc := hg.isCoveringMap
  have := hg.simplyConnectedSpace
  have : T2Space V := t2Space_of_isCoveringMap hgc
  have : SecondCountableTopology V := secondCountableTopology_of_isCoveringMap hgc
  have : LocallyCompactSpace V := locallyCompactSpace_of_isCoveringMap hgc
  have : MetrizableSpace V := metrizableSpace_of_t3_secondCountable V
  obtain ⟨Φ, -⟩ := D.exists_homeomorph_core hS.1
  refine 𝒲.isBallExhausted_universalCover hg (fun z => ?_) hwall fun z hz =>
    isBallExhausted_components_of_homeomorph ((Homeomorph.setCongr hcore).trans Φ) hball hz
  let φ := chartAt (EuclideanHalfSpace 3) z
  exact ⟨φ.source, fun w => (φ w).val, φ.open_source, mem_chart_source _ z,
    continuous_subtype_val.comp_continuousOn φ.continuousOn,
    fun a ha b hb hab => φ.injOn ha hb (Subtype.ext hab)⟩

end CutFrame

end Canon

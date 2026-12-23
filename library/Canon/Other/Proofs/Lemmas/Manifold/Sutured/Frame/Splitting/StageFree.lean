import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageLoop
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting

/-!
# Parts that hold no stage

A stage has a loop that is not null-homotopic in it, so none lies in a set of a piece all loops of
which are null-homotopic in the piece with discs retreating into it. Nor does one lie in a part
whose compact sets are deformed within the side into a set with free fundamental groups: such a
stage would have a closed edge other than a sphere with free fundamental group.

## Main results

* `Canon.Sutured.Piece.isStageFree_of_nullhomotopic`,
`Canon.Sutured.Piece.isStageFree_of_deformation`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {V S : Set N}

/-- A set in the piece all loops of which are null-homotopic in the piece is free of stages. -/
theorem Piece.isStageFree_of_nullhomotopic {V : Set N} (hV : V ⊆ P.side)
    (hnull : ∀ γ : C(Circle, P.side), (∀ z, (γ z : N) ∈ V) → γ.Nullhomotopic) :
    P.IsStageFree V := fun k hk hkV hr => by
  obtain ⟨γ, hγ⟩ := hk.exists_not_nullhomotopic
  exact hγ (hr.nullhomotopic γ ⟨fun z => ⟨γ z, hV (hkV (γ z).2)⟩, by fun_prop⟩ (fun z => rfl)
    (hnull _ fun z => hkV (γ z).2))

omit [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- A part of a part without stages has none. -/
theorem Piece.IsStageFree.mono (hV : P.IsStageFree V) (hSV : S ⊆ V) : P.IsStageFree S :=
  fun k hk hkS => hV k hk (hkS.trans hSV)

/-- **No stage in a part with free groups.** If each compact subset of `V` is deformed within the
side of the piece into a subset of it all whose fundamental groups are free, then no stage lies in
`V` into which discs retreat from the side. -/
theorem Piece.isStageFree_of_deformation (hS : S ⊆ P.side)
    (hfree : ∀ y : S, IsFreeGroup (FundamentalGroup S y))
    (hdef : ∀ K ⊆ V, IsCompact K → ∃ H : ℝ × N → N, ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ K) ∧
      MapsTo H (Icc (0 : ℝ) 1 ×ˢ K) P.side ∧ ∀ x ∈ K, H (0, x) = x ∧ H (1, x) ∈ S) :
    P.IsStageFree V := by
  intro k hk hkV hr
  obtain ⟨H, hH, hHP, hH01⟩ := hdef _ hkV hk.isCompactSide.isCompact
  obtain ⟨x, hx⟩ := hk.nonempty_edge
  have hs := hk.isCompactSide
  have hz : IsCompact {y | k y = 0} := hs.isCompact_zeros
  have := isCompact_iff_compactSpace.1 hz
  have hZ := Chartwise.isTopologicalManifoldWithBoundary_zeros hs.contMDiff hs.regular hz
  set X := ↥{y | k y = 0}
  let x₀ : X := ⟨x, hx⟩
  set Y := connectedComponent x₀
  have := hZ.locallyPathConnectedSpace
  have hYo : IsOpen Y := isOpen_connectedComponent
  have hY := hZ.of_isOpenEmbedding hYo.isOpenEmbedding_subtypeVal
  have hYb : manifoldBoundary 2 Y = ∅ := by
    ext y
    rw [mem_manifoldBoundary_iff_of_isOpenEmbedding hYo.isOpenEmbedding_subtypeVal y |>.symm,
      show manifoldBoundary 2 X = ∅ from Chartwise.manifoldBoundary_zeros_eq_empty
        hs.contMDiff hs.regular]
    simp
  have : CompactSpace Y := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace Y := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  set K := connectedComponentIn {y | k y = 0} x
  have hKY : ∀ y : X, (y : N) ∈ K → y ∈ Y := fun y hy => by
    obtain ⟨b, hb, hby⟩ := (connectedComponentIn_eq_image (show x ∈ {y | k y = 0} from hx)).le hy
    rwa [← show b = y from Subtype.ext hby]
  have hV : ∀ y : X, (y : N) ∈ {z | 0 ≤ k z} := fun y => (y.2 : k y = 0).ge
  let e : C(Y, N) := ⟨fun y => y.1.1, continuous_subtype_val.comp continuous_subtype_val⟩
  -- the deformation on the edge
  let D : C(Icc (0 : ℝ) 1 × Y, P.side) :=
    ⟨fun q => ⟨H (q.1, e q.2), hHP ⟨q.1.2, hV _⟩⟩,
      (hH.comp_continuous (by fun_prop) fun q => ⟨q.1.2, hV _⟩).subtype_mk _⟩
  let f : C(Y, S) := ⟨fun y => ⟨H (1, e y), (hH01 _ (hV _)).2⟩,
    (hH.comp_continuous (by fun_prop) fun y : Y => ⟨right_mem_Icc.2 zero_le_one,
      hV _⟩).subtype_mk _⟩
  have hinj : Injective (FundamentalGroup.map f ⟨x₀, mem_connectedComponent⟩) := by
    by_contra hf
    obtain ⟨γ, -, hγ, hfγ⟩ := exists_circleMap_of_not_injective f hf
    refine hγ ?_
    let incl : C(S, P.side) := ⟨inclusion hS, continuous_inclusion hS⟩
    let γ' : C(Circle, P.side) := ⟨fun z => ⟨e (γ z),
      by
        have := hHP (show ((0 : ℝ), e (γ z)) ∈ Icc (0 : ℝ) 1 ×ˢ {w | 0 ≤ k w} from
          ⟨left_mem_Icc.2 zero_le_one, hV _⟩)
        rwa [(hH01 (e (γ z)) (hV _)).1] at this⟩, by fun_prop⟩
    have hγ' : γ'.Nullhomotopic := by
      obtain ⟨y, hy⟩ := hfγ.comp_right incl
      refine ⟨y, ContinuousMap.Homotopic.trans ⟨{
        toFun := fun q => D (q.1, γ q.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => Subtype.ext (hH01 _ (hV _)).1
        map_one_left := fun z => rfl }⟩ hy⟩
    let γS : C(Circle, {y | 0 ≤ k y}) :=
      ⟨fun z => ⟨e (γ z), ((γ z).1.2 : k _ = 0).ge⟩, by fun_prop⟩
    let γK : C(Circle, K) := ⟨fun z => ⟨e (γ z),
      (connectedComponentIn_eq_image (show x ∈ {y | k y = 0} from hx)).ge
        ⟨(γ z).1, (γ z).2, rfl⟩⟩, by fun_prop⟩
    have hnull := (hk.hasInjectiveEdge.discsRetreat.component ⟨x, rfl⟩).nullhomotopic γK γS
      (fun z => rfl) (hr.nullhomotopic γS γ' (fun z => rfl) hγ')
    let i : C(K, Y) := ⟨fun y => ⟨⟨y, connectedComponentIn_subset {y | k y = 0} x y.2⟩,
      hKY _ y.2⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
    rw [show γ = i.comp γK from ContinuousMap.ext fun z => rfl]
    exact hnull.comp_right i
  have := hfree (f ⟨x₀, mem_connectedComponent⟩)
  have : IsFreeGroup (FundamentalGroup Y ⟨x₀, mem_connectedComponent⟩) :=
    IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj).symm
  obtain ⟨φ⟩ := nonempty_homeomorph_sphere_of_isFreeGroup hY hYb ⟨x₀, mem_connectedComponent⟩
  exact (hk.not_sphere x hx).false (((Homeomorph.setCongr
    (connectedComponentIn_eq_image (show x ∈ {y | k y = 0} from hx))).trans
      (IsEmbedding.subtypeVal.homeomorphImage Y).symm).trans φ)

end Canon.Sutured

end

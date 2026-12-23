/-
A connected boundary whose group has finite index has a group of index two.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Commensurable

/-!
# A connected boundary with a group of finite index

Let the group of the connected boundary of a compact aspherical 3-manifold have finite index and
not be the whole group.  The covering of that group is compact.  In it another lift of the
boundary meets the group in finite index and so carries all of it.  So a loop outside the group
normalises it, and the index is two.

## Main results

* `NormalSurfaces.TorusFamily.index_eq_two_of_finiteIndex`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon
open Path.Homotopic (Quotient)

noncomputable section

namespace NormalSurfaces.TorusFamily

/-- Casting the ends of classes of paths is injective. -/
theorem quotient_cast_injective {X : Type*} [TopologicalSpace X] {x y x' y' : X} (hx : x' = x)
    (hy : y' = y) : Injective fun γ : Quotient x y => γ.cast hx hy := by
  subst hx hy
  intro γ δ h
  simpa using h

/-- A covering of finite index of a compact space is compact. -/
theorem compactSpace_of_finiteIndex {X M : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [LocallyPathConnectedSpace M]
    [PathConnectedSpace M] {π : X → M} (hπc : IsCoveringMap π) {x : M} (e : π ⁻¹' {x})
    (G : Subgroup (FundamentalGroup M x)) [G.FiniteIndex]
    (hG : ∀ η ∈ G, hπc.monodromy η e = e) : CompactSpace X := by
  have hlift : ∀ {z : M} (w : π ⁻¹' {z}), ∃ δ : Quotient x z, hπc.monodromy δ e = w :=
    fun {z} w => by
      let l := PathConnectedSpace.somePath (e : X) w
      exact ⟨.mk ((l.map hπc.continuous).cast e.2.symm w.2.symm),
        hπc.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk l) rfl⟩
  have hfib : ∀ z : M, (π ⁻¹' {z}).Finite := fun z => by
    obtain ⟨δ₀⟩ : Nonempty (Quotient x z) := ⟨.mk (PathConnectedSpace.somePath _ _)⟩
    have : Finite (π ⁻¹' {x}) := by
      let _ := hπc.fundamentalGroupMulAction x
      have : Finite (FundamentalGroup M x ⧸ G) := Subgroup.finite_quotient_of_finiteIndex
      refine Finite.of_surjective (fun q : FundamentalGroup M x ⧸ G => q.out • e) fun w => ?_
      obtain ⟨δ, rfl⟩ := hlift w
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul G (δ : FundamentalGroup M x)
      exact ⟨QuotientGroup.mk δ, by
        show _ • e = _
        rw [hk, mul_smul, show (k : FundamentalGroup M x) • e = e from hG _ k.2]
        rfl⟩
    exact Set.finite_coe_iff.1 (Finite.of_surjective _ (hπc.monodromy_bijective δ₀).2)
  refine isCompact_univ_iff.1 ?_
  rw [← PreconnectedSpace.connectedComponent_eq_univ (e : X)]
  exact isCompact_connectedComponent_of_finite_fibre hπc _ fun z =>
    (hfib z).subset inter_subset_right

/-- At a point `y` of a covering over the boundary, the boundary of the covering is
π₁-injective, its group lies over that of the boundary, and it holds all classes over that group. -/
theorem boundary_covering_group {X M A : Type*} [TopologicalSpace X] [TopologicalSpace M]
    [TopologicalSpace A] {π : X → M} (hπc : IsCoveringMap π) {ι : C(A, M)} (hι : IsEmbedding ι)
    {a : A} (hinj : Injective (FundamentalGroup.map ι a)) {D : Set X} (hD : π ⁻¹' range ι = D)
    {y : D} (hy : π y = ι a) :
    let ι' : C(D, X) := ⟨Subtype.val, continuous_subtype_val⟩
    let πC : C(X, M) := ⟨π, hπc.continuous⟩
    Injective (FundamentalGroup.map ι' y) ∧
      (∀ δ, FundamentalGroup.mapOfEq πC hy (FundamentalGroup.map ι' y δ) ∈
        (FundamentalGroup.map ι a).range) ∧
      (FundamentalGroup.map ι a).range.comap (FundamentalGroup.mapOfEq πC hy) ≤
        (FundamentalGroup.map ι' y).range := by
  intro ι' πC
  -- the covering of the boundary
  let q : D → A := fun t => hι.toHomeomorph.symm ⟨π t, hD.symm.subset t.2⟩
  let qC : C(D, A) := ⟨q, hι.toHomeomorph.symm.continuous.comp
    ((hπc.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  have hq : ∀ t, ι (q t) = π t := fun t =>
    congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨π t, hD.symm.subset t.2⟩)
  have hqc : IsCoveringMap q := ((hπc.restrictPreimage (range ι)).homeomorph_comp
    hι.toHomeomorph.symm).comp_homeomorph (Homeomorph.setCongr hD).symm
  have hqy : q y = a := hι.injective ((hq y).trans hy)
  have hproj : ∀ δ : FundamentalGroup D y,
      FundamentalGroup.mapOfEq πC hy (FundamentalGroup.map ι' y δ) =
        FundamentalGroup.map ι a (FundamentalGroup.mapOfEq qC hqy δ) := fun δ => by
    induction δ using Path.Homotopic.Quotient.ind with | mk l => ?_
    rw [FundamentalGroup.mapOfEq_apply, FundamentalGroup.mapOfEq_apply]
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hq (l t)).symm))
  have hinjπ : Injective (FundamentalGroup.mapOfEq πC hy) := fun δ δ' h => by
    simp only [FundamentalGroup.mapOfEq_apply] at h
    exact hπc.injective_path_homotopic_map _ _ (quotient_cast_injective _ _ h)
  have hinj' : Injective (FundamentalGroup.map ι' y) := fun δ δ' h => by
    have h' := hinj (((hproj δ).symm.trans
      (congrArg (FundamentalGroup.mapOfEq πC hy) h)).trans (hproj δ'))
    simp only [FundamentalGroup.mapOfEq_apply] at h'
    exact hqc.injective_path_homotopic_map _ _ (quotient_cast_injective _ _ h')
  -- a class over the group lifts to the boundary
  refine ⟨hinj', fun δ => ⟨_, (hproj δ).symm⟩, ?_⟩
  rintro η ⟨β, hβ⟩
  have hβy : hqc.monodromy β ⟨y, hqy⟩ = ⟨y, hqy⟩ := by
    let z := hqc.monodromy β ⟨y, hqy⟩
    let Γ := hqc.liftPathQuotient β ⟨y, hqy⟩
    have hz : hπc.monodromy (Path.Homotopic.Quotient.map β ι) ⟨y, hy⟩ = ⟨y, hy⟩ := by
      rw [show Path.Homotopic.Quotient.map β ι = _ from hβ]
      exact (hπc.mem_range_mapOfEq_iff_o ⟨(y : X), hy⟩ _).1 ⟨η, rfl⟩
    have hz' : hπc.monodromy (Path.Homotopic.Quotient.map β ι) ⟨y, hy⟩ =
        ⟨(z.1 : X), (hq z.1).symm.trans (congrArg ι z.2)⟩ := by
      refine hπc.monodromy_eq_of_map_eq (Γ.map ι') ?_
      have h := congrArg (fun w => Path.Homotopic.Quotient.map w ι)
        (hqc.map_liftPathQuotient β ⟨y, hqy⟩)
      induction β using Path.Homotopic.Quotient.ind with | mk b => ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        (hq _).symm.trans (congrArg ι
          (congrFun (hqc.liftPath_lifts b y (b.source.trans hqy.symm)) t))))
    have hw : ((z.1 : D) : X) = (y : X) :=
      congrArg (fun w : π ⁻¹' {ι a} => (w : X)) (hz'.symm.trans hz)
    exact Subtype.ext (Subtype.ext hw)
  obtain ⟨δ, hδ⟩ := (hqc.mem_range_mapOfEq_iff_o ⟨y, hqy⟩ β).2 hβy
  exact ⟨δ, hinjπ ((hproj δ).trans ((congrArg _ hδ).trans hβ))⟩

/-- A connected boundary of a compact aspherical 3-manifold whose group is a proper subgroup of
finite index has a group of index two. -/
theorem index_eq_two_of_finiteIndex {M A : Type} [TopologicalSpace M] [TopologicalSpace A]
    [CompactSpace M] [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) {ι : C(A, M)} (hι : IsEmbedding ι)
    (hrange : range ι = manifoldBoundary 3 M) {a : A} (hinj : Injective (FundamentalGroup.map ι a))
    (hne : (FundamentalGroup.map ι a).range ≠ ⊤)
    [hfin : (FundamentalGroup.map ι a).range.FiniteIndex] :
    (FundamentalGroup.map ι a).range.index = 2 := by
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyPathConnectedSpace
  set G := (FundamentalGroup.map ι a).range
  obtain ⟨g, hg⟩ : ∃ g, g ∉ G := by
    by_contra h
    exact hne (eq_top_iff.2 fun x _ => not_not.1 fun hx => h ⟨x, hx⟩)
  refine hM.index_eq_two_of_normalizing_loop hπ hι hrange hinj hg fun α hα => ?_
  -- the covering of the group is compact
  obtain ⟨W, _, p, hp⟩ := hM.exists_isUniversalCover
  obtain ⟨X, _, π, hπc, e, _, hG⟩ := hp.exists_isCoveringMap_range_eq (ι a) G
  let _ := hπc.fundamentalGroupMulAction (ι a)
  have hmem : ∀ η : FundamentalGroup M (ι a), η ∈ G ↔ η • e = e := fun η => by
    rw [← hG]
    exact hπc.mem_range_mapOfEq_iff_o e η
  obtain ⟨hXm, hXπ, hbdX⟩ := manifold_covering hM hπ hπc
  rw [← hrange] at hbdX
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : CompactSpace X := compactSpace_of_finiteIndex hπc e G fun η h => (hmem η).1 h
  -- a lift of the boundary at another point of the fibre
  set y : π ⁻¹' {ι a} := g⁻¹ • e
  have hge : g • y = e := smul_inv_smul g e
  let A' := manifoldBoundary 3 X
  let ι' : C(A', X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmemA : ∀ x : π ⁻¹' {ι a}, (x : X) ∈ A' := fun x => by
    show (x : X) ∈ manifoldBoundary 3 X
    rw [← hbdX, mem_preimage, x.2]
    exact mem_range_self a
  let e' : A' := ⟨e, hmemA e⟩
  let y' : A' := ⟨y, hmemA y⟩
  -- its group has finite index in the group of the covering
  obtain ⟨hinj', hproj, hrng⟩ := boundary_covering_group hπc hι hinj hbdX (y := y') y.2
  let πC : C(X, M) := ⟨π, hπc.continuous⟩
  have hy2 : πC y = ι a := y.2
  have : (G.comap (FundamentalGroup.mapOfEq πC hy2)).FiniteIndex :=
    ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
  have : (FundamentalGroup.map ι' y').range.FiniteIndex := Subgroup.finiteIndex_of_le hrng
  -- so it is the whole group
  have hne' : e' ∉ connectedComponent y' := fun h => by
    have : LocallyPathConnectedSpace A' := by
      have := (hXm.isClosedTopologicalManifold_boundary (m := 1))
      exact this.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    have hj : Joined y' e' := by
      have := (isOpen_connectedComponent (x := y')).locallyPathConnectedSpace
      have : ConnectedSpace (connectedComponent y') :=
        Subtype.connectedSpace isConnected_connectedComponent
      have : PathConnectedSpace (connectedComponent y') :=
        pathConnectedSpace_iff_connectedSpace.2 inferInstance
      exact ⟨(PathConnectedSpace.somePath (⟨y', mem_connectedComponent⟩ : connectedComponent y')
        ⟨e', h⟩).map continuous_subtype_val⟩
    obtain ⟨l⟩ := hj
    have hqc : Continuous fun t : A' => hι.toHomeomorph.symm ⟨π t, hbdX.symm.subset t.2⟩ :=
      hι.toHomeomorph.symm.continuous.comp
        ((hπc.continuous.comp continuous_subtype_val).subtype_mk _)
    have hq : ∀ t : A', ι (hι.toHomeomorph.symm ⟨π t, hbdX.symm.subset t.2⟩) = π t := fun t =>
      congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨π t, hbdX.symm.subset t.2⟩)
    let β : FundamentalGroup A a := Path.Homotopic.Quotient.mk ((l.map hqc).cast
      (hι.injective ((hq y').trans y.2)).symm (hι.injective ((hq e').trans e.2)).symm)
    have hye : FundamentalGroup.map ι a β • y = e :=
      hπc.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk (l.map ι'.continuous))
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hq (l t)).symm)))
    have hy : y = e :=
      MulAction.injective _ (hye.trans ((hmem _).1 ⟨β, rfl⟩).symm)
    exact hg ((hmem g).2 ((congrArg (g • ·) hy.symm).trans hge))
  have htop : (FundamentalGroup.map ι' y').range = ⊤ := by
    have : ConnectedSpace X := inferInstance
    let l : Path (y : X) (e : X) := PathConnectedSpace.somePath _ _
    let L : Quotient (y : X) (e : X) := .mk l
    have hγ : ∀ η : Quotient y' e', η.map ι' ≠ L := fun η h' => by
      induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact hne' ((isPreconnected_range l.continuous).subset_connectedComponent
        l.source_mem_range l.target_mem_range)
    let Φ : FundamentalGroup X (ι' y') ≃* FundamentalGroup X (ι' e') :=
      FundamentalGroup.fundamentalGroupMulEquivOfPath l
    let K := ((FundamentalGroup.map ι' y').range.map Φ.toMonoidHom).comap
      (FundamentalGroup.map ι' e')
    have : ((FundamentalGroup.map ι' y').range.map Φ.toMonoidHom).FiniteIndex :=
      ⟨by rw [show ((FundamentalGroup.map ι' y').range.map Φ.toMonoidHom).index = _ from
          Subgroup.index_map_equiv _ Φ]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    have : K.FiniteIndex :=
      ⟨by rw [Subgroup.index_comap]; exact Subgroup.FiniteIndex.index_ne_zero⟩
    refine ((finiteIndex_range_of_commensurable_boundary_groups hXm hXπ (ι := ι') (a := y')
      (c := e') IsEmbedding.subtypeVal Subtype.range_val hinj' L hγ K fun β hβ => ?_).2 hne').1
    obtain ⟨_, ⟨α', rfl⟩, hα'⟩ := hβ
    refine ⟨α', ?_⟩
    rw [show Path.Homotopic.Quotient.map β ι' = _ from hα'.symm]
    show _ = L.trans (L.symm.trans (Path.Homotopic.Quotient.trans _ L))
    rw [← Path.Homotopic.Quotient.trans_assoc L, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
    rfl
  -- so the conjugate of a class of the group is one
  have hy : (g⁻¹ * α * g) • y = y := by
    rw [mul_smul, mul_smul, hge, (hmem α).1 hα]
  obtain ⟨η, hη⟩ := (hπc.mem_range_mapOfEq_iff_o y _).2 hy
  obtain ⟨δ, rfl⟩ : η ∈ (FundamentalGroup.map ι' y').range := htop ▸ Subgroup.mem_top η
  rw [← hη]
  exact hproj δ

end NormalSurfaces.TorusFamily

end

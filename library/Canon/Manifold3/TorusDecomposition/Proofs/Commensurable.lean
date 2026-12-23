/-
Boundary components of an aspherical 3-manifold with commensurable groups.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups
import Canon.Other.Proofs.Lemmas.Topology.PathClassCast

/-!
# Commensurable groups of boundary components

Let a subgroup of finite index of the group of one boundary component of a compact aspherical
3-manifold move, along a class of paths that is no path of the boundary, into the group of another
component, possibly the same one.  In the covering of the group of the latter some lift of the
former is compact, so the covering is compact and its boundary is the lift of the latter and that
lift.  Hence the latter group has finite index in the fundamental group.  If the components differ,
it is the whole group and there is no third component.

This is the acylindricity of a 3-manifold with torus boundary: two boundary tori, or one of them
along a loop outside its group, share no free abelian group of rank two unless the manifold is
finitely covered by the product of a torus and an interval.

## Main results

* `NormalSurfaces.TorusFamily.isCompact_connectedComponent_of_finite_fibre`
* `NormalSurfaces.TorusFamily.isCompact_connectedComponentIn_of_finite_orbit`
* `NormalSurfaces.TorusFamily.finiteIndex_range_of_commensurable_boundary_groups`

This file contains auxiliary lemmas only.
-/

open Set Function Topology Canon
open Path.Homotopic (Quotient)

noncomputable section

namespace NormalSurfaces.TorusFamily

/-- In a covering of a compact locally connected Hausdorff space a component of the total space
that meets each fibre in a finite set is compact. -/
theorem isCompact_connectedComponent_of_finite_fibre {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] [CompactSpace B] [T2Space B] [LocallyConnectedSpace B] {p : E → B}
    (hp : IsCoveringMap p) (x : E)
    (hfin : ∀ b, (connectedComponent x ∩ p ⁻¹' {b}).Finite) :
    IsCompact (connectedComponent x) := by
  set C := connectedComponent x
  have hloc : ∀ b : B, ∃ V ∈ 𝓝 b, IsCompact (C ∩ p ⁻¹' V) := fun b => by
    obtain ⟨-, U, hbU, hU, -, H, hH⟩ := hp b
    obtain ⟨W, hW, hWc, hWU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hbU)
    obtain ⟨V, hVW, hV, hbV, hVconn⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      inferInstance b W hW
    have hKU : closure V ⊆ U := (closure_minimal hVW hWc).trans hWU
    refine ⟨closure V, Filter.mem_of_superset (hV.mem_nhds hbV) subset_closure, ?_⟩
    let σ : p ⁻¹' {b} → closure V → E := fun i q => H.symm (⟨q, hKU q.2⟩, i)
    have hσ : ∀ i, Continuous (σ i) := fun i =>
      continuous_subtype_val.comp (H.symm.continuous.comp
        ((continuous_subtype_val.subtype_mk _).prodMk continuous_const))
    have hpσ : ∀ i q, p (σ i q) = q := fun i q => by
      have h := hH (H.symm (⟨q, hKU q.2⟩, i))
      rw [H.apply_symm_apply] at h
      exact h.symm
    have : PreconnectedSpace (closure V) :=
      isPreconnected_iff_preconnectedSpace.1 hVconn.isPreconnected.closure
    have : CompactSpace (closure V) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
    -- a sheet over the closure that meets the component lies in it
    let b' : closure V := ⟨b, subset_closure hbV⟩
    have hI : {i | (range (σ i) ∩ C).Nonempty}.Finite := by
      refine Finite.of_finite_image (f := fun i => σ i b') ((hfin b).subset ?_) ?_
      · rintro _ ⟨i, ⟨_, ⟨q, rfl⟩, hqC⟩, rfl⟩
        refine ⟨?_, hpσ i b'⟩
        have h := (isPreconnected_range (hσ i)).subset_connectedComponent
          (mem_range_self q) (mem_range_self b')
        rw [← connectedComponent_eq hqC] at h
        exact h
      · intro i _ j _ h
        exact congrArg Prod.snd (H.symm.injective (Subtype.ext h))
    have hcov : C ∩ p ⁻¹' closure V =
        C ∩ ⋃ i ∈ {i | (range (σ i) ∩ C).Nonempty}, range (σ i) := by
      refine Subset.antisymm (fun e he => ⟨he.1, ?_⟩) fun e he => ⟨he.1, ?_⟩
      · have hmem : (⟨e, hKU he.2⟩ : p ⁻¹' U) = H.symm (⟨p e, hKU he.2⟩,
            (H ⟨e, hKU he.2⟩).2) := by
          rw [eq_comm, H.symm_apply_eq]
          exact Prod.ext (Subtype.ext (hH ⟨e, hKU he.2⟩).symm) rfl
        have hr : e ∈ range (σ (H ⟨e, hKU he.2⟩).2) :=
          ⟨⟨p e, he.2⟩, (congrArg Subtype.val hmem).symm⟩
        exact mem_iUnion₂.2 ⟨_, ⟨e, hr, he.1⟩, hr⟩
      · obtain ⟨i, -, q, rfl⟩ := mem_iUnion₂.1 he.2
        show p (σ i q) ∈ closure V
        rw [hpσ]
        exact q.2
    rw [hcov]
    exact (hI.isCompact_biUnion fun i _ => isCompact_range (hσ i)).inter_left
      isClosed_connectedComponent
  choose V hV hVc using hloc
  obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover V fun b _ => hV b
  convert s.finite_toSet.isCompact_biUnion fun b _ => hVc b
  ext e
  simp only [mem_iUnion, mem_inter_iff, mem_preimage]
  exact ⟨fun he => by
    obtain ⟨b, hb, hbe⟩ := mem_iUnion₂.1 (hs (mem_univ (p e)))
    exact ⟨b, hb, he, hbe⟩, fun ⟨_, _, he, _⟩ => he⟩

/-- Over an embedded compact locally path connected space, a component of the preimage under a
covering is compact when the loops at one of its points move it to finitely many points only. -/
theorem isCompact_connectedComponentIn_of_finite_orbit {X M A : Type*} [TopologicalSpace X]
    [TopologicalSpace M] [T2Space M] [TopologicalSpace A] [CompactSpace A]
    [LocallyPathConnectedSpace A] {π : X → M} (hπc : IsCoveringMap π) {ι : C(A, M)}
    (hι : IsEmbedding ι) {c : A} (y : π ⁻¹' {ι c})
    (horbit : (range fun β : FundamentalGroup A c =>
      hπc.monodromy (FundamentalGroup.map ι c β) y).Finite) :
    IsCompact (connectedComponentIn (π ⁻¹' range ι) (y : X)) := by
  let eA : range ι ≃ₜ A := hι.toHomeomorph.symm
  have := eA.symm.compactSpace
  have : LocallyPathConnectedSpace (range ι) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph eA.isLocalHomeomorph
  have hyX : (y : X) ∈ π ⁻¹' range ι := by
    rw [mem_preimage, y.2]
    exact mem_range_self c
  let q : π ⁻¹' range ι → range ι := (range ι).restrictPreimage π
  have hq : IsCoveringMap q := hπc.restrictPreimage _
  let yE : π ⁻¹' range ι := ⟨y, hyX⟩
  have : LocallyPathConnectedSpace (π ⁻¹' range ι) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hq.isLocalHomeomorph
  rw [connectedComponentIn_eq_image hyX]
  refine (isCompact_connectedComponent_of_finite_fibre hq yE fun b => ?_).image
    continuous_subtype_val
  by_cases hb : (connectedComponent yE ∩ q ⁻¹' {b}).Nonempty
  · -- one path in the component fixes the transport from the fibre over `c`
    have : PathConnectedSpace (connectedComponent yE) := by
      have := (isOpen_connectedComponent (x := yE)).locallyPathConnectedSpace
      have : ConnectedSpace (connectedComponent yE) :=
        Subtype.connectedSpace isConnected_connectedComponent
      exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
    obtain ⟨z₀, hz₀, hqz₀⟩ := hb
    let g : C(connectedComponent yE, A) := ⟨fun t => eA (q t),
      eA.continuous.comp (hq.continuous.comp continuous_subtype_val)⟩
    have hg : ∀ t, ι (g t) = π (t.1 : X) := fun t =>
      congrArg Subtype.val (eA.symm_apply_apply (q t))
    have hg' : ∀ t : connectedComponent yE, q t = b → g t = eA b := fun t h => congrArg eA h
    have hgy : g ⟨yE, mem_connectedComponent⟩ = c := hι.injective ((hg _).trans y.2)
    let path : ∀ t : connectedComponent yE, q t = b → Quotient c (eA b) := fun t h =>
      .mk (((PathConnectedSpace.somePath ⟨yE, mem_connectedComponent⟩ t).map
        g.continuous).cast hgy.symm (hg' t h).symm)
    have hpath : ∀ (t : connectedComponent yE) (h : q t = b),
        (hπc.monodromy ((path t h).map ι) y : X) = (t.1 : X) := fun t h => by
      let l := PathConnectedSpace.somePath (⟨yE, mem_connectedComponent⟩ :
        connectedComponent yE) t
      have hl : hπc.monodromy ((path t h).map ι) y =
          ⟨(t.1 : X), (hg t).symm.trans (congrArg ι (hg' t h))⟩ :=
        hπc.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk
            (l.map (continuous_subtype_val.comp continuous_subtype_val)))
          (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => (hg (l u)).symm)))
      exact congrArg Subtype.val hl
    let τ := path ⟨z₀, hz₀⟩ hqz₀
    refine Finite.of_finite_image (f := fun z : π ⁻¹' range ι => (z : X))
      ((horbit.image fun v => (hπc.monodromy (τ.map ι) v : X)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨z, ⟨hz, hqz⟩, rfl⟩
    refine ⟨_, ⟨(path ⟨z, hz⟩ hqz).trans τ.symm, rfl⟩, ?_⟩
    refine Eq.trans (congrArg Subtype.val ?_) (hpath ⟨z, hz⟩ hqz)
    show hπc.monodromy _ (hπc.monodromy
      (Path.Homotopic.Quotient.map ((path ⟨z, hz⟩ hqz).trans τ.symm) ι) y) = _
    rw [← hπc.monodromy_trans_apply]
    congr 1
    generalize path ⟨z, hz⟩ hqz = r
    simp only [quotient_map_trans, quotient_map_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  · rw [not_nonempty_iff_eq_empty.1 hb]
    exact finite_empty

/-- A connected covering of an aspherical 3-manifold is one, and its boundary is the preimage of
the boundary. -/
theorem manifold_covering {X M : Type} [TopologicalSpace X] [PreconnectedSpace X]
    [TopologicalSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) {π : X → M} (hπc : IsCoveringMap π) :
    IsTopologicalManifoldWithBoundary 3 X ∧ (∀ z : X, Subsingleton (π_ 2 X z)) ∧
      π ⁻¹' manifoldBoundary 3 M = manifoldBoundary 3 X := by
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyPathConnectedSpace
  have := t2Space_of_isCoveringMap hπc
  have := secondCountableTopology_of_isCoveringMap hπc
  refine ⟨⟨inferInstance, inferInstance, fun z => ?_⟩, fun z => ?_, ?_⟩
  · obtain ⟨φ, hz, hφ⟩ := hπc.isLocalHomeomorph z
    obtain ⟨ψ, hψ⟩ := hM.exists_chart (π z)
    exact ⟨φ.trans ψ, hz, show φ z ∈ ψ.source by rwa [← hφ]⟩
  · have := hπ (π z)
    exact hπc.subsingleton_homotopyGroup_total one_le_two z
  · ext z
    obtain ⟨φ, hz, hφ⟩ := hπc.isLocalHomeomorph z
    rw [mem_preimage, OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hz, ← hφ]

/-- The component of a point of an embedded compact space lifts to the covering of its group; the
lift carries the group of the covering, and a class of paths whose lift ends on it is a class of
the embedded space. -/
theorem exists_componentLift {X M A : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace M]
    [TopologicalSpace A] [CompactSpace A] [LocallyPathConnectedSpace A] {π : X → M}
    (hπc : IsCoveringMap π) {ι : C(A, M)} (hι : IsEmbedding ι) {a : A}
    (hinj : Injective (FundamentalGroup.map ι a)) (e : π ⁻¹' {ι a})
    (he : (FundamentalGroup.mapOfEq ⟨π, hπc.continuous⟩ e.2).range =
      (FundamentalGroup.map ι a).range) :
    ∃ B ⊆ π ⁻¹' range ι, (∃ b : B, Bijective
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) b)) ∧
      ∀ {z : A} (δ : Quotient (ι a) (ι z)), (hπc.monodromy δ e : X) ∈ B →
        z ∈ connectedComponent a ∧ ∃ η : Quotient a z, η.map ι = δ := by
  -- the lift of the component of `a`
  let πC : C(X, M) := ⟨π, hπc.continuous⟩
  set G := (FundamentalGroup.map ι a).range
  have hmem : ∀ η : Quotient (ι a) (ι a), η ∈ G ↔ hπc.monodromy η e = e := fun η => by
    rw [← hπc.mem_range_mapOfEq_iff_o e η, he]
  let S : Set A := connectedComponent a
  have : CompactSpace S := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : LocallyPathConnectedSpace S :=
    (isOpen_connectedComponent (x := a)).locallyPathConnectedSpace
  have : PathConnectedSpace S := by
    have : ConnectedSpace S := Subtype.connectedSpace isConnected_connectedComponent
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let a₀ : S := ⟨a, mem_connectedComponent⟩
  let j : C(S, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj : ∀ δ, FundamentalGroup.map (ι.comp j) a₀ δ =
      FundamentalGroup.map ι a (FundamentalGroup.map j a₀ δ) := fun δ => by
    induction δ using Path.Homotopic.Quotient.ind with | mk d => rfl
  have hbj : Bijective (FundamentalGroup.map j a₀) :=
    bijective_map_val_of_connectedComponent_subset mem_connectedComponent subset_rfl
  obtain ⟨F, hFa, hF⟩ : ∃ F : C(S, X), F a₀ = e ∧ π ∘ F = ι.comp j := by
    refine (hπc.existsUnique_continuousMap_lifts_of_range_le (f := ι.comp j) (a₀ := a₀) e.2
      ?_).exists
    rintro _ ⟨δ, rfl⟩
    rw [hπc.mem_range_mapOfEq_iff_o e]
    exact (hmem _).1 ⟨_, (hj δ).symm⟩
  have hFι : ∀ s : S, π (F s) = ι s := fun s => congrFun hF s
  have hFinj : Injective F := fun s t h =>
    Subtype.ext (hι.injective ((hFι s).symm.trans ((congrArg π h).trans (hFι t))))
  set B := range F
  have hB : B ⊆ π ⁻¹' range ι := range_subset_iff.2 fun s => ⟨s, (hFι s).symm⟩
  let e' : S ≃ₜ B := (F.continuous.isClosedEmbedding hFinj).isEmbedding.toHomeomorph
  have hπF : Bijective (FundamentalGroup.map F a₀) := by
    refine bijective_map_of_lift (π := πC) (ContinuousMap.ext (congrFun hF)) hFa e.2 rfl
      (hπc.injective_path_homotopic_map _ _) (fun δ δ' h => ?_) ?_
    · simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h
      exact hbj.1 (hinj ((hj δ).symm.trans (h.trans (hj δ'))))
    · refine Subgroup.ext fun η => ?_
      rw [he]
      simp only [MonoidHom.mem_range, FundamentalGroup.mapOfEq_apply,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      constructor
      · rintro ⟨δ, rfl⟩
        exact ⟨_, (hj δ).symm⟩
      · rintro ⟨α, rfl⟩
        obtain ⟨δ, rfl⟩ := hbj.2 α
        exact ⟨δ, hj δ⟩
  have hπB : Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) (e' a₀)) := by
    have he : ∀ δ, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) (e' a₀)
        (FundamentalGroup.map (e' : C(S, B)) a₀ δ) = FundamentalGroup.map F a₀ δ := fun δ => by
      induction δ using Path.Homotopic.Quotient.ind with | mk d => rfl
    exact (Bijective.of_comp_iff _ (bijective_fundamentalGroup_map_homeomorph e' a₀)).1
      (Eq.mpr (congrArg Bijective (funext he)) hπF)
  -- a point of `B` is the end of a path of the component
  refine ⟨B, hB, ⟨e' a₀, hπB⟩, fun {z} δ hδ => ?_⟩
  obtain ⟨s, hs⟩ := hδ
  have hsz : (s : A) = z :=
    hι.injective ((hFι s).symm.trans ((congrArg π hs).trans (hπc.monodromy δ e).2))
  subst hsz
  refine ⟨s.2, ?_⟩
  let l : Path a₀ s := PathConnectedSpace.somePath _ _
  let η : Quotient a s := .mk (l.map j.continuous)
  have h : hπc.monodromy (η.map ι) e = hπc.monodromy δ e :=
    hπc.monodromy_eq_of_map_eq
      ((Path.Homotopic.Quotient.mk (l.map F.continuous)).cast hFa.symm hs.symm)
      (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hFι (l t))))
  obtain ⟨α, hα⟩ : δ.trans (η.map ι).symm ∈ G := (hmem _).2 (by
    rw [hπc.monodromy_trans_apply, ← h, ← hπc.monodromy_trans_apply,
      Path.Homotopic.Quotient.trans_symm, hπc.monodromy_refl, id_eq])
  refine ⟨Path.Homotopic.Quotient.trans α η, ?_⟩
  rw [quotient_map_trans]
  rw [show Path.Homotopic.Quotient.map α ι = _ from hα, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- If a subgroup of finite index of the group of the component of `c` of the boundary of a
compact aspherical 3-manifold moves, along a class of paths `γ` that is no class of the boundary,
into the group of the component of `a`, then that group has finite index; if the components are
different it is the whole group and there are no further components. -/
theorem finiteIndex_range_of_commensurable_boundary_groups {M A : Type} [TopologicalSpace M]
    [TopologicalSpace A] [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ : ∀ x : M, Subsingleton (π_ 2 M x))
    {ι : C(A, M)} (hι : IsEmbedding ι) (hrange : range ι = manifoldBoundary 3 M) {a c : A}
    (hinj : Injective (FundamentalGroup.map ι a)) (γ : Quotient (ι a) (ι c))
    (hne : ∀ η : Quotient a c, η.map ι ≠ γ) (K : Subgroup (FundamentalGroup A c)) [K.FiniteIndex]
    (hle : ∀ β ∈ K, ∃ α : Quotient a a,
      (α.map ι).trans γ = γ.trans (Path.Homotopic.Quotient.map β ι)) :
    (FundamentalGroup.map ι a).range.FiniteIndex ∧
      (c ∉ connectedComponent a → (FundamentalGroup.map ι a).range = ⊤ ∧
        ∀ z, z ∈ connectedComponent a ∨ z ∈ connectedComponent c) := by
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyPathConnectedSpace
  -- the boundary is a closed surface
  have hbd := hM.isClosedTopologicalManifold_boundary (m := 1)
  let eA : manifoldBoundary 3 M ≃ₜ A :=
    (hι.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm
  have := hbd.compactSpace
  have : CompactSpace A := eA.compactSpace
  have : LocallyPathConnectedSpace A := by
    have := hbd.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
    exact locallyPathConnectedSpace_of_isLocalHomeomorph eA.symm.isLocalHomeomorph
  have : LocallyPathConnectedSpace (manifoldBoundary 3 M) :=
    hbd.isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  -- the covering of the group of the component of `a`
  obtain ⟨W, _, p, hp⟩ := hM.exists_isUniversalCover
  set G := (FundamentalGroup.map ι a).range
  obtain ⟨X, _, π, hπc, e, _, hG⟩ := hp.exists_isCoveringMap_range_eq (ι a) G
  have hmem : ∀ η : Quotient (ι a) (ι a), η ∈ G ↔ hπc.monodromy η e = e := fun η => by
    rw [← hπc.mem_range_mapOfEq_iff_o e η, hG]
  obtain ⟨hXm, hXπ, hbdX⟩ := manifold_covering hM hπ hπc
  have := hXm.t2Space
  rw [← hrange] at hbdX
  obtain ⟨B, hB, ⟨b, hπB⟩, hend⟩ := exists_componentLift hπc hι hinj e hG
  -- the lift of `c` at the end of `γ`
  set y := hπc.monodromy γ e
  have hyB : (y : X) ∉ B := fun h => by
    obtain ⟨η, hη⟩ := (hend γ h).2
    exact hne η hη
  have hyK : ∀ β ∈ K, hπc.monodromy (Path.Homotopic.Quotient.map β ι) y = y := fun β hβ => by
    obtain ⟨α, hα⟩ := hle β hβ
    show hπc.monodromy _ (hπc.monodromy γ e) = _
    rw [← hπc.monodromy_trans_apply, ← hα, hπc.monodromy_trans_apply]
    exact congrArg (hπc.monodromy γ) ((hmem _).1 ⟨α, rfl⟩)
  -- loops at `c` move it to finitely many points only
  let ψ : FundamentalGroup A c → π ⁻¹' {ι c} :=
    fun β => hπc.monodromy (FundamentalGroup.map ι c β) y
  have horbit : (range ψ).Finite := by
    have : Finite (FundamentalGroup A c ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    refine (finite_range fun q : FundamentalGroup A c ⧸ K => ψ q.out).subset ?_
    rintro _ ⟨β, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K β
    refine ⟨QuotientGroup.mk β, ?_⟩
    show hπc.monodromy _ y = hπc.monodromy _ y
    rw [hk, map_mul]
    exact (hπc.monodromy_trans_apply (FundamentalGroup.map ι c k) (FundamentalGroup.map ι c β)
      y).trans (congrArg (hπc.monodromy _) (hyK k k.2))
  -- so the component of the boundary at `y` is compact
  have hyX : (y : X) ∈ π ⁻¹' range ι := by
    rw [mem_preimage, y.2]
    exact mem_range_self c
  have hC := isCompact_connectedComponentIn_of_finite_orbit hπc hι y horbit
  rw [hbdX] at hC
  obtain ⟨_, hunion⟩ :=
    compactSpace_and_manifoldBoundary_eq_union hXm hXπ (hbdX ▸ hB) hπB (hbdX ▸ hyX) hC hyB
  -- hence the covering has finitely many sheets
  refine ⟨?_, fun hac => ?_⟩
  · have hfib : (π ⁻¹' {ι a}).Finite :=
      (isClosed_singleton.preimage hπc.continuous).isCompact.finite
        ⟨(hπc (ι a)).discreteTopology_fiber⟩
    have : Finite (π ⁻¹' {ι a}) := hfib.to_subtype
    have : Finite (FundamentalGroup M (ι a) ⧸ G) := by
      let _ := hπc.fundamentalGroupMulAction (ι a)
      have hstab : G = MulAction.stabilizer (FundamentalGroup M (ι a)) e :=
        Subgroup.ext fun η => hmem η
      rw [hstab]
      exact Finite.of_injective _
        (MulAction.orbitEquivQuotientStabilizer (FundamentalGroup M (ι a)) e).symm.injective
    exact Subgroup.finiteIndex_of_finite_quotient
  have hC_sub : ∀ {z : A} (δ : Quotient (ι a) (ι z)),
      (hπc.monodromy δ e : X) ∈ connectedComponentIn (manifoldBoundary 3 X) (y : X) →
      z ∈ connectedComponent c := fun {z} δ h => by
    rw [← hbdX, connectedComponentIn_eq_image hyX] at h
    obtain ⟨t, ht, hte⟩ := h
    let g : π ⁻¹' range ι → A := fun t => hι.toHomeomorph.symm ⟨π t, t.2⟩
    have hgc : Continuous g := hι.toHomeomorph.symm.continuous.comp
      ((hπc.continuous.comp continuous_subtype_val).subtype_mk _)
    have hg : ∀ t : π ⁻¹' range ι, ι (g t) = π t := fun t =>
      congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨π t, t.2⟩)
    rw [← show g t = z from hι.injective ((hg t).trans ((congrArg π hte).trans
        (hπc.monodromy δ e).2)),
      ← show g ⟨y, hyX⟩ = c from hι.injective ((hg _).trans y.2)]
    exact hgc.image_connectedComponent_subset _ ⟨t, ht, rfl⟩
  have hcases : ∀ {z : A} (δ : Quotient (ι a) (ι z)),
      (z ∈ connectedComponent a ∧ ∃ η : Quotient a z, η.map ι = δ) ∨ z ∈ connectedComponent c :=
    fun {z} δ => by
    have hx : (hπc.monodromy δ e : X) ∈ manifoldBoundary 3 X := by
      rw [← hbdX, mem_preimage, (hπc.monodromy δ e).2]
      exact mem_range_self z
    rw [hunion] at hx
    exact hx.imp (hend δ) (hC_sub δ)
  refine ⟨eq_top_iff.2 fun δ _ => ?_, fun z => ?_⟩
  · rcases hcases (z := a) δ with ⟨-, η, hη⟩ | h
    · exact ⟨η, hη⟩
    · exact absurd (connectedComponent_eq h ▸ mem_connectedComponent) hac
  · have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact (hcases (.mk (PathConnectedSpace.somePath (ι a) (ι z)))).imp_left And.left

end NormalSurfaces.TorusFamily

end

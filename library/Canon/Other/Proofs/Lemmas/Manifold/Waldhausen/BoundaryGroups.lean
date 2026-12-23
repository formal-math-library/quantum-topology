import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.BoundaryClasses
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.CoverBoundary
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.SphereRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Topology.BallExhaustion.SurfaceCover
import Canon.Other.Proofs.Lemmas.Topology.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SubgroupCoverRange

/-!
# Boundary components of a 3-manifold with nested groups

Let the group of a boundary component of a compact aspherical 3-manifold contain, after a change
of base point along a path, the group of another component. In the covering of the first group
both components lift, so that covering is compact with these two as all its boundary and is
trivial: the first component carries the group of the manifold and there is no third one. A single
component that is no sphere never carries the group, as half of its classes modulo two die.

The boundary is given by an embedding `ι` of a space onto it, so that the statements apply to the
edge of a side as they stand.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.path_boundary_or_of_nested_boundary_groups`
* `Canon.IsTopologicalManifoldWithBoundary.bijective_map_of_nested_boundary_groups`
* `Canon.IsTopologicalManifoldWithBoundary.index_eq_two_of_normalizing_loop`
* `Canon.IsTopologicalManifoldWithBoundary.bijective_map_of_eq_boundary_groups`
* `Canon.IsTopologicalManifoldWithBoundary.not_bijective_map_of_connected_boundary`
-/

noncomputable section

open Set Function Metric Topology
open scoped Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

variable {M A : Type} [TopologicalSpace M] [TopologicalSpace A] [CompactSpace M] {ι : C(A, M)}

omit [CompactSpace M] in
/-- A lift carries the group when the map below it is injective with the image of the covering. -/
theorem bijective_map_of_lift {X S : Type} [TopologicalSpace X] [TopologicalSpace S]
    {π : C(X, M)} {F : C(S, X)} {f : C(S, M)} (hf : π.comp F = f) {s : S} {x : X} (hx : F s = x)
    {m : M} (he : π x = m) (hm : f s = m)
    (hπ : Injective fun γ : Quotient x x => γ.map π)
    (hfi : Injective (FundamentalGroup.mapOfEq f hm))
    (hr : (FundamentalGroup.mapOfEq f hm).range = (FundamentalGroup.mapOfEq π he).range) :
    Bijective (FundamentalGroup.map F s) := by
  subst hf hx he
  have hc : ∀ δ, FundamentalGroup.mapOfEq (π.comp F) hm δ =
      Path.Homotopic.Quotient.map (FundamentalGroup.map F s δ) π := fun δ => by
    induction δ using Path.Homotopic.Quotient.ind with | mk d => ?_
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  refine ⟨fun δ δ' h => hfi ((hc δ).trans ((congrArg _ h).trans (hc δ').symm)), fun η => ?_⟩
  obtain ⟨δ, hδ⟩ : FundamentalGroup.mapOfEq π rfl η ∈
      (FundamentalGroup.mapOfEq (π.comp F) hm).range := hr ▸ ⟨η, rfl⟩
  refine ⟨δ, hπ ((hc δ).symm.trans (hδ.trans ?_))⟩
  rw [FundamentalGroup.mapOfEq_apply]
  exact Path.Homotopic.Quotient.cast_rfl_rfl ..

/-- If the group of one component of the boundary contains that of a component, moved along a
path that is no path of the boundary, then every path to the boundary is one of the boundary or
the given path between two of the boundary. -/
theorem IsTopologicalManifoldWithBoundary.path_boundary_or_of_nested_boundary_groups
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) (hι : IsEmbedding ι)
    (hrange : range ι = manifoldBoundary 3 M) {a c : A}
    (hinj : Injective (FundamentalGroup.map ι a)) (γ : Quotient (ι a) (ι c))
    (hne : ∀ η : Quotient a c, η.map ι ≠ γ)
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a, (α.map ι).trans γ = γ.trans (β.map ι))
    (z : A) (δ : Quotient (ι a) (ι z)) :
    (∃ η : Quotient a z, η.map ι = δ) ∨
      ∃ (α : Quotient a a) (η : Quotient c z),
        ((α.map ι).trans γ).trans (η.map ι) = δ := by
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
  -- the covering of the group of the first component
  obtain ⟨W, _, p, hp⟩ := hM.exists_isUniversalCover
  set H := (FundamentalGroup.map ι a).range
  obtain ⟨X, _, π, hπc, e, _, hH⟩ := hp.exists_isCoveringMap_range_eq (ι a) H
  let πC : C(X, M) := ⟨π, hπc.continuous⟩
  have hmem : ∀ η : Quotient (ι a) (ι a), η ∈ H ↔ hπc.monodromy η e = e := fun η => by
    rw [← hπc.mem_range_mapOfEq_iff_o e η, hH]
  have := t2Space_of_isCoveringMap hπc
  have := secondCountableTopology_of_isCoveringMap hπc
  have hbdX : ∀ z : X, z ∈ manifoldBoundary 3 X ↔ π z ∈ range ι := fun z => by
    obtain ⟨φ, hz, hφ⟩ := hπc.isLocalHomeomorph z
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hz, ← hφ, hrange]
  have hXm : IsTopologicalManifoldWithBoundary 3 X := by
    refine ⟨inferInstance, inferInstance, fun z => ?_⟩
    obtain ⟨φ, hz, hφ⟩ := hπc.isLocalHomeomorph z
    obtain ⟨ψ, hψ⟩ := hM.exists_chart (π z)
    exact ⟨φ.trans ψ, hz, show φ z ∈ ψ.source by rwa [← hφ]⟩
  have hXπ : ∀ z : X, Subsingleton (π_ 2 X z) := fun z =>
    have := hπ (π z)
    hπc.subsingleton_homotopyGroup_total one_le_two z
  -- the components and their lifts
  let S : A → Set A := fun z => connectedComponent z
  have hSp : ∀ z, PathConnectedSpace (S z) := fun z => by
    have : IsOpen (S z) := isOpen_connectedComponent
    have := this.locallyPathConnectedSpace
    have : ConnectedSpace (S z) := Subtype.connectedSpace isConnected_connectedComponent
    exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let ιS : ∀ z, C(S z, M) := fun z => ι.comp ⟨Subtype.val, continuous_subtype_val⟩
  have hlift : ∀ (z : A) (x : π ⁻¹' {ι z}),
      (∀ β : Quotient z z, hπc.monodromy (β.map ι) x = x) →
      ∃ F : C(S z, X), F ⟨z, mem_connectedComponent⟩ = x ∧ π ∘ F = ιS z := fun z x hx => by
    have := hSp z
    have : LocallyPathConnectedSpace (S z) :=
      (isOpen_connectedComponent (x := z)).locallyPathConnectedSpace
    refine (hπc.existsUnique_continuousMap_lifts_of_range_le (f := ιS z)
      (a₀ := ⟨z, mem_connectedComponent⟩) x.2 ?_).exists
    rintro _ ⟨β, rfl⟩
    rw [hπc.mem_range_mapOfEq_iff_o x]
    induction β using Path.Homotopic.Quotient.ind with | mk b => ?_
    exact hx (Path.Homotopic.Quotient.mk (b.map continuous_subtype_val))
  -- a component of the boundary of the covering is the image of a lift
  have hcomp : ∀ (z : A) (F : C(S z, X)), π ∘ F = ιS z → ∀ s : S z,
      connectedComponentIn (manifoldBoundary 3 X) (F s) = range F := fun z F hF s => by
    have hmem : ∀ t, F t ∈ manifoldBoundary 3 X := fun t =>
      (hbdX _).2 ⟨t.1, (congrFun hF t).symm⟩
    refine Subset.antisymm (fun w hw => ?_) ?_
    · set D := connectedComponentIn (manifoldBoundary 3 X) (F s)
      have : PreconnectedSpace D :=
        isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
      have hD : ∀ t : D, π t ∈ range ι := fun t =>
        (hbdX _).1 (connectedComponentIn_subset _ _ t.2)
      let g : D → A := fun t => eA ⟨π t, hrange ▸ hD t⟩
      have hg : Continuous g :=
        eA.continuous.comp ((hπc.continuous.comp continuous_subtype_val).subtype_mk _)
      have hιg : ∀ t, ι (g t) = π t := fun t => by
        have h := congrArg Subtype.val (eA.symm_apply_apply ⟨π t, hrange ▸ hD t⟩)
        exact h
      let s' : D := ⟨F s, mem_connectedComponentIn (hmem s)⟩
      have hgs : g s' = s := hι.injective ((hιg s').trans (congrFun hF s))
      have hgS : ∀ t, g t ∈ S z := fun t => by
        have h := (isPreconnected_range hg).subset_connectedComponent
          (⟨s', hgs⟩ : (s : A) ∈ range g) (mem_range_self t)
        rwa [← connectedComponent_eq s.2] at h
      refine ⟨⟨g ⟨w, hw⟩, hgS _⟩, congrFun (hπc.eq_of_comp_eq (g₁ := fun t : D =>
        F ⟨g t, hgS t⟩) (g₂ := fun t => (t : X)) (F.continuous.comp (hg.subtype_mk _))
        continuous_subtype_val (funext fun t => ?_) s' ?_) ⟨w, hw⟩⟩
      · exact (congrFun hF _).trans (hιg t)
      · exact congrArg F (Subtype.ext hgs)
    · have := hSp z
      exact (isPreconnected_range F.continuous).subset_connectedComponentIn ⟨s, rfl⟩
        (range_subset_iff.2 hmem)
  obtain ⟨FA, hFAa, hFA⟩ := hlift a e fun β => (hmem _).1 ⟨β, rfl⟩
  set y := hπc.monodromy γ e
  obtain ⟨FC, hFCc, hFC⟩ := hlift c y fun β => by
    obtain ⟨α, hα⟩ := hle β
    show hπc.monodromy (β.map ι) (hπc.monodromy γ e) = _
    rw [← hπc.monodromy_trans_apply, ← hα, hπc.monodromy_trans_apply]
    exact congrArg (hπc.monodromy γ) ((hmem _).1 ⟨α, rfl⟩)
  set B := range FA
  have hB : B ⊆ manifoldBoundary 3 X :=
    range_subset_iff.2 fun t => (hbdX _).2 ⟨t.1, (congrFun hFA t).symm⟩
  let a₀ : S a := ⟨a, mem_connectedComponent⟩
  let c₀ : S c := ⟨c, mem_connectedComponent⟩
  have hcompact : ∀ z, CompactSpace (S z) := fun z =>
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have := hcompact a
  have := hcompact c
  have hFAinj : Injective FA := fun s t h => Subtype.ext (hι.injective
    ((congrFun hFA s).symm.trans ((congrArg π h).trans (congrFun hFA t))))
  -- the lift of the first component carries the group
  let e' : S a ≃ₜ B := (FA.continuous.isClosedEmbedding hFAinj).isEmbedding.toHomeomorph
  have hπ₁ : Bijective (FundamentalGroup.map FA a₀) := by
    have hS := bijective_map_val_of_connectedComponent_subset (L := S a) (x := a)
      mem_connectedComponent subset_rfl
    have hS' : ∀ δ, FundamentalGroup.map (ιS a) a₀ δ = FundamentalGroup.map ι a
        (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S a, A)) a₀ δ) :=
      fun δ => by
        induction δ using Path.Homotopic.Quotient.ind with | mk d => rfl
    refine bijective_map_of_lift (π := πC) (ContinuousMap.ext (congrFun hFA)) hFAa e.2 rfl
      (hπc.injective_path_homotopic_map _ _) ?_ ?_
    · intro δ δ' h
      simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h
      exact hS.1 (hinj ((hS' δ).symm.trans (h.trans (hS' δ'))))
    · refine Subgroup.ext fun η => ?_
      rw [hH]
      simp only [MonoidHom.mem_range, FundamentalGroup.mapOfEq_apply,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      constructor
      · rintro ⟨δ, rfl⟩
        exact ⟨_, (hS' δ).symm⟩
      · rintro ⟨α, rfl⟩
        obtain ⟨δ, rfl⟩ := hS.2 α
        exact ⟨δ, hS' δ⟩
  have hπB : Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) (e' a₀)) := by
    have he : ∀ δ, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) (e' a₀)
        (FundamentalGroup.map (e' : C(S a, B)) a₀ δ) = FundamentalGroup.map FA a₀ δ := fun δ => by
      induction δ using Path.Homotopic.Quotient.ind with | mk d => rfl
    have hb : Bijective (FundamentalGroup.map (e' : C(S a, B)) a₀) :=
      bijective_fundamentalGroup_map_homeomorph e' a₀
    exact (Bijective.of_comp_iff _ hb).1
      (Eq.mpr (congrArg Bijective (funext he)) hπ₁)
  -- the other lift is compact and elsewhere
  -- paths in a component are lifted by the lift of the component
  have hpath : ∀ (z : A) (F : C(S z, X)) (hF : π ∘ F = ιS z) (x : π ⁻¹' {ι z})
      (hx : F ⟨z, mem_connectedComponent⟩ = x) (s : S z),
      ∃ η : Quotient z s, (hπc.monodromy (η.map ι) x : X) = F s := fun z F hF x hx s => by
    have := hSp z
    set l := PathConnectedSpace.somePath (⟨z, mem_connectedComponent⟩ : S z) s
    refine ⟨.mk (l.map continuous_subtype_val),
      congrArg Subtype.val (hπc.monodromy_eq_of_map_eq (ey := ⟨F s, congrFun hF s⟩)
        ((Path.Homotopic.Quotient.mk (l.map F.continuous)).cast hx.symm rfl) ?_)⟩
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => congrFun hF (l t)))
  have hend : ∀ {w : A} (η : Quotient a w) (δ : Quotient (ι a) (ι w)),
      hπc.monodromy (η.map ι) e = hπc.monodromy δ e → ∃ η' : Quotient a w, η'.map ι = δ :=
    fun {w} η δ h => by
      obtain ⟨α, hα⟩ : δ.trans (η.map ι).symm ∈ H := (hmem _).2 (by
        rw [hπc.monodromy_trans_apply, ← h, ← hπc.monodromy_trans_apply,
          Path.Homotopic.Quotient.trans_symm, hπc.monodromy_refl, id_eq])
      refine ⟨Path.Homotopic.Quotient.trans α η, ?_⟩
      refine ((FundamentalGroupoid.map ι).map_comp _ _).trans ?_
      show (Path.Homotopic.Quotient.map α ι).trans (η.map ι) = δ
      rw [show Path.Homotopic.Quotient.map α ι = _ from hα,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
  have hyb : FC c₀ ∈ manifoldBoundary 3 X := (hbdX _).2 ⟨c, (congrFun hFC c₀).symm⟩
  have hD := hcomp c FC hFC c₀
  obtain ⟨_, hunion⟩ := compactSpace_and_manifoldBoundary_eq_union hXm hXπ hB hπB hyb
    (hD ▸ isCompact_range FC.continuous) (by
      rintro ⟨t, ht⟩
      rw [hFCc] at ht
      have htc : (t : A) = c :=
        hι.injective ((congrFun hFA t).symm.trans ((congrArg π ht).trans y.2))
      obtain ⟨t, htS⟩ := t
      subst htc
      obtain ⟨η, hη⟩ := hpath a FA hFA e hFAa ⟨t, htS⟩
      obtain ⟨η', hη'⟩ := hend η γ (Subtype.ext (hη.trans ht))
      exact hne η' hη')
  rw [hD] at hunion
  set x := hπc.monodromy δ e
  rcases (hunion ▸ (hbdX _).2 ⟨z, x.2.symm⟩ : (x : X) ∈ B ∪ range FC) with ⟨s, hs⟩ | ⟨t, ht⟩
  · have hsz : (s : A) = z := hι.injective ((congrFun hFA s).symm.trans ((congrArg π hs).trans x.2))
    obtain ⟨s, hsS⟩ := s
    subst hsz
    obtain ⟨η, hη⟩ := hpath a FA hFA e hFAa ⟨s, hsS⟩
    exact .inl (hend η δ (Subtype.ext (hη.trans hs)))
  · have htz : (t : A) = z := hι.injective ((congrFun hFC t).symm.trans ((congrArg π ht).trans x.2))
    obtain ⟨t, htS⟩ := t
    subst htz
    obtain ⟨η, hη⟩ := hpath c FC hFC y hFCc ⟨t, htS⟩
    obtain ⟨α, hα⟩ : δ.trans (γ.trans (η.map ι)).symm ∈ H := (hmem _).2 (by
      have h : hπc.monodromy (γ.trans (η.map ι)) e = x := by
        rw [hπc.monodromy_trans_apply]; exact Subtype.ext (hη.trans ht)
      rw [hπc.monodromy_trans_apply, show hπc.monodromy δ e = x from rfl, ← h,
        ← hπc.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hπc.monodromy_refl,
        id_eq])
    refine .inr ⟨α, η, ?_⟩
    rw [show Path.Homotopic.Quotient.map α ι = _ from hα,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- If the group of one component of the boundary contains that of another, moved along a path,
it is all of the group and there is no third component. -/
theorem IsTopologicalManifoldWithBoundary.bijective_map_of_nested_boundary_groups
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) (hι : IsEmbedding ι)
    (hrange : range ι = manifoldBoundary 3 M) {a c : A} (hac : c ∉ connectedComponent a)
    (hinj : Injective (FundamentalGroup.map ι a)) (γ : Quotient (ι a) (ι c))
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a, (α.map ι).trans γ = γ.trans (β.map ι)) :
    Bijective (FundamentalGroup.map ι a) ∧
      ∀ z, z ∈ connectedComponent a ∨ z ∈ connectedComponent c := by
  have hjoin : ∀ {u v : A}, Quotient u v → v ∈ connectedComponent u := fun η => by
    induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
    exact (isPreconnected_range l.continuous).subset_connectedComponent l.source_mem_range
      l.target_mem_range
  have h := fun z δ => hM.path_boundary_or_of_nested_boundary_groups hπ hι hrange hinj γ
    (fun η _ => hac (hjoin η)) hle z δ
  refine ⟨⟨hinj, fun δ => ?_⟩, fun z => ?_⟩
  · rcases h a δ with ⟨η, hη⟩ | ⟨-, η, -⟩
    · exact ⟨η, hη⟩
    · exact absurd (connectedComponent_eq (hjoin η) ▸ mem_connectedComponent) hac
  · have : PathConnectedSpace M := by
      have := hM.locallyPathConnectedSpace
      exact pathConnectedSpace_iff_connectedSpace.2 inferInstance
    exact (h z (.mk (PathConnectedSpace.somePath (ι a) (ι z)))).imp (fun ⟨η, _⟩ => hjoin η)
      fun ⟨_, η, _⟩ => hjoin η

/-- If two components of the boundary have the same group, moved along a path, both carry the
group and there is no third one. -/
theorem IsTopologicalManifoldWithBoundary.bijective_map_of_eq_boundary_groups
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) (hι : IsEmbedding ι)
    (hrange : range ι = manifoldBoundary 3 M) {a c : A} (hac : c ∉ connectedComponent a)
    (ha : Injective (FundamentalGroup.map ι a)) (hc : Injective (FundamentalGroup.map ι c))
    (γ : Quotient (ι a) (ι c))
    (hle : ∀ β : Quotient c c, ∃ α : Quotient a a, (α.map ι).trans γ = γ.trans (β.map ι))
    (hge : ∀ α : Quotient a a, ∃ β : Quotient c c, (α.map ι).trans γ = γ.trans (β.map ι)) :
    Bijective (FundamentalGroup.map ι a) ∧ Bijective (FundamentalGroup.map ι c) ∧
      ∀ z, z ∈ connectedComponent a ∨ z ∈ connectedComponent c := by
  obtain ⟨h, hz⟩ := hM.bijective_map_of_nested_boundary_groups hπ hι hrange hac ha γ hle
  refine ⟨h, (hM.bijective_map_of_nested_boundary_groups hπ hι hrange (fun h' => hac
    ((connectedComponent_eq h') ▸ mem_connectedComponent)) hc γ.symm fun α => ?_).1, hz⟩
  obtain ⟨β, hβ⟩ := hge α
  refine ⟨β, ?_⟩
  have h' := congrArg (fun q => (γ.symm.trans q).trans γ.symm) hβ
  simp [← Path.Homotopic.Quotient.trans_assoc] at h'
  simpa [Path.Homotopic.Quotient.trans_assoc] using h'.symm


/-- A connected boundary whose group is normalised by a loop outside it has a group of index
two. -/
theorem IsTopologicalManifoldWithBoundary.index_eq_two_of_normalizing_loop
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ : ∀ x : M, Subsingleton (π_ 2 M x)) (hι : IsEmbedding ι)
    (hrange : range ι = manifoldBoundary 3 M) {a : A}
    (hinj : Injective (FundamentalGroup.map ι a)) {g : FundamentalGroup M (ι a)}
    (hg : g ∉ (FundamentalGroup.map ι a).range)
    (hle : ∀ h ∈ (FundamentalGroup.map ι a).range, g⁻¹ * h * g ∈ (FundamentalGroup.map ι a).range) :
    (FundamentalGroup.map ι a).range.index = 2 := by
  set H := (FundamentalGroup.map ι a).range
  refine Subgroup.index_eq_two_iff'.2 ⟨g⁻¹, fun b => ?_⟩
  have hγ : ∀ β : Quotient a a, ∃ α : Quotient a a,
      (α.map ι).trans g = Path.Homotopic.Quotient.trans g (β.map ι) := fun β => by
    obtain ⟨α, hα⟩ := hle (FundamentalGroup.map ι a β) ⟨β, rfl⟩
    refine ⟨α, ?_⟩
    have hm : g * FundamentalGroup.map ι a α = FundamentalGroup.map ι a β * g := by
      rw [hα]; group
    exact hm
  have hor : b ∈ H ∨ g⁻¹ * b ∈ H := by
    rcases hM.path_boundary_or_of_nested_boundary_groups hπ hι hrange hinj g
      (fun η h => hg ⟨η, h⟩) hγ a b with ⟨η, hη⟩ | ⟨α, η, h⟩
    · exact .inl ⟨η, hη⟩
    · refine .inr ?_
      have hb : b = FundamentalGroup.map ι a η * (g * FundamentalGroup.map ι a α) := h.symm
      rw [hb, show g⁻¹ * (FundamentalGroup.map ι a η * (g * FundamentalGroup.map ι a α)) =
        g⁻¹ * FundamentalGroup.map ι a η * g * FundamentalGroup.map ι a α by group]
      exact H.mul_mem (hle _ ⟨η, rfl⟩) ⟨α, rfl⟩
  rcases hor with h | h
  · exact .inr ⟨h, fun h' => hg (inv_mem_iff.1 ((H.mul_mem_cancel_right h).1 h'))⟩
  · exact .inl ⟨h, fun h' => hg (inv_mem_iff.1 ((H.mul_mem_cancel_right h').1 h))⟩

/-- A connected boundary that is no sphere does not carry the group of the manifold. -/
theorem IsTopologicalManifoldWithBoundary.not_bijective_map_of_connected_boundary
    [PathConnectedSpace M] [PathConnectedSpace A] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hι : IsEmbedding ι) (hrange : range ι = manifoldBoundary 3 M)
    (hns : IsEmpty (A ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (a : A) :
    ¬ Bijective (FundamentalGroup.map ι a) := fun h => by
  let e := MulEquiv.ofBijective _ h
  have := subsingleton_hom_zmodTwo_of_forall_extends hM ι hι hrange a fun χ =>
    ⟨χ.comp e.symm.toMonoidHom, MonoidHom.ext fun g => congrArg χ (e.symm_apply_apply g)⟩
  have := hM.t2Space
  have := hM.secondCountable
  have hbd := hM.isClosedTopologicalManifold_boundary (m := 1)
  let eA : manifoldBoundary 3 M ≃ₜ A :=
    (hι.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm
  have := hbd.compactSpace
  have : CompactSpace A := eA.compactSpace
  have hAi : manifoldInterior 2 A = univ := by
    rw [← image_manifoldInterior eA, hbd.interior_eq_univ, image_univ, eA.range_coe]
  have : T2Space A := hι.t2Space
  have : SecondCountableTopology A := hι.secondCountableTopology
  refine hns.false (nonempty_homeomorph_sphere_of_homTwoCard_eq_one
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hAi)
    (manifoldBoundary_eq_empty_iff.2 hAi) ?_).some
  rw [homTwoCard_eq a, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, ⟨1⟩⟩

end Canon

end

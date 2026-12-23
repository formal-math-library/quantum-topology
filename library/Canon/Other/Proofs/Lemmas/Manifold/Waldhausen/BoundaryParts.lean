import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundaryGroups

/-!
# Two parts of the boundary of a 3-manifold with common path classes

Let the boundary of a compact aspherical 3-manifold consist of two closed path connected parts, the
first π₁-injective, such that every class of paths of the second to a common point is one of the
first. In the covering of the group of the first both lift, together to a single component of the
boundary; so there is no other, the covering is trivial and the first part carries the group.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.bijective_map_of_boundary_parts`
-/

noncomputable section

open Set Function Topology
open scoped Topology.Homotopy
open Path.Homotopic (Quotient)

namespace Canon

/-- If the boundary is the union of two closed path connected parts, the first π₁-injective, and
every class of paths of the second between common points, read from one of them, is one of the
first, then the first carries the group of the manifold. -/
theorem IsTopologicalManifoldWithBoundary.bijective_map_of_boundary_parts {M : Type}
    [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ : ∀ x : M, Subsingleton (π_ 2 M x))
    {Q P : Set M} [PathConnectedSpace Q] [PathConnectedSpace P] [LocallyPathConnectedSpace Q]
    [LocallyPathConnectedSpace P] (hQ : IsClosed Q) (hP : IsClosed P)
    (hQP : Q ∪ P = manifoldBoundary 3 M) (hne : ¬ P ⊆ Q) {a : M} (haQ : a ∈ Q) (haP : a ∈ P)
    (hinj : Injective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, M)) ⟨a, haQ⟩))
    (hclass : ∀ x (hxQ : x ∈ Q) (hxP : x ∈ P) (γ : Quotient (⟨a, haP⟩ : P) ⟨x, hxP⟩),
      ∃ η : Quotient (⟨a, haQ⟩ : Q) ⟨x, hxQ⟩,
        η.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, M)) =
          γ.map (⟨Subtype.val, continuous_subtype_val⟩ : C(P, M))) :
    Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(Q, M)) ⟨a, haQ⟩) := by
  classical
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyPathConnectedSpace
  let iQ : C(Q, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let iP : C(P, M) := ⟨Subtype.val, continuous_subtype_val⟩
  -- the covering of the group of the first part
  obtain ⟨W, _, p, hp⟩ := hM.exists_isUniversalCover
  set H : Subgroup (FundamentalGroup M a) := (FundamentalGroup.map iQ ⟨a, haQ⟩).range
  obtain ⟨X, _, π, hπc, e, _, hH⟩ := hp.exists_isCoveringMap_range_eq a H
  let πC : C(X, M) := ⟨π, hπc.continuous⟩
  have hmem : ∀ η : Quotient a a, η ∈ H ↔ hπc.monodromy η e = e := fun η => by
    rw [← hπc.mem_range_mapOfEq_iff_o e η, hH]
  have := t2Space_of_isCoveringMap hπc
  have := secondCountableTopology_of_isCoveringMap hπc
  have hbdX : ∀ z : X, z ∈ manifoldBoundary 3 X ↔ π z ∈ Q ∪ P := fun z => by
    obtain ⟨φ, hz, hφ⟩ := hπc.isLocalHomeomorph z
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff φ hz, ← hφ, hQP]
  have hXm : IsTopologicalManifoldWithBoundary 3 X := by
    refine ⟨inferInstance, inferInstance, fun z => ?_⟩
    obtain ⟨φ, hz, hφ⟩ := hπc.isLocalHomeomorph z
    obtain ⟨ψ, hψ⟩ := hM.exists_chart (π z)
    exact ⟨φ.trans ψ, hz, show φ z ∈ ψ.source by rwa [← hφ]⟩
  have hXπ : ∀ z : X, Subsingleton (π_ 2 X z) := fun z =>
    have := hπ (π z)
    hπc.subsingleton_homotopyGroup_total one_le_two z
  -- the lifts of the two parts agree on the common points
  have hlift : ∀ {S : Set M} [PathConnectedSpace S] [LocallyPathConnectedSpace S] (haS : a ∈ S),
      (∀ β : Quotient (⟨a, haS⟩ : S) ⟨a, haS⟩,
        β.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) ∈ H) →
      ∃ F : C(S, X), F ⟨a, haS⟩ = e ∧ π ∘ F = Subtype.val := fun {S} _ _ haS hS => by
    refine (hπc.existsUnique_continuousMap_lifts_of_range_le
      (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) (a₀ := ⟨a, haS⟩) e.2 ?_).exists
    rintro _ ⟨β, rfl⟩
    rw [hπc.mem_range_mapOfEq_iff_o e]
    exact (hmem _).1 (hS β)
  have hmono : ∀ {S : Set M} (F : C(S, X)) (haS : a ∈ S), F ⟨a, haS⟩ = e → π ∘ F = Subtype.val →
      ∀ (s : S) (η : Quotient (⟨a, haS⟩ : S) s),
        (hπc.monodromy (η.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M))) e : X) = F s :=
    fun {S} F haS hFa hF s η => by
      induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
      exact congrArg Subtype.val (hπc.monodromy_eq_of_map_eq
        (γ := (Path.Homotopic.Quotient.mk l).map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)))
        (ex := e) (ey := ⟨F s, congrFun hF s⟩)
        ((Path.Homotopic.Quotient.mk (l.map F.continuous)).cast hFa.symm rfl)
        (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => congrFun hF (l t)))))
  obtain ⟨FQ, hFQa, hFQ⟩ := hlift haQ fun β => ⟨β, rfl⟩
  obtain ⟨FP, hFPa, hFP⟩ := hlift haP fun β => (hclass a haQ haP β).imp fun _ h => h
  have hagree : ∀ x (hxQ : x ∈ Q) (hxP : x ∈ P), FQ ⟨x, hxQ⟩ = FP ⟨x, hxP⟩ := fun x hxQ hxP => by
    let γ : Quotient (⟨a, haP⟩ : P) ⟨x, hxP⟩ := .mk (PathConnectedSpace.somePath _ _)
    obtain ⟨η, hη⟩ := hclass x hxQ hxP γ
    rw [← hmono FQ haQ hFQa hFQ ⟨x, hxQ⟩ η, ← hmono FP haP hFPa hFP ⟨x, hxP⟩ γ, hη]
  -- together they are a component of the boundary of the covering
  let F : M → X := fun x =>
    if hx : x ∈ Q then FQ ⟨x, hx⟩ else if hx' : x ∈ P then FP ⟨x, hx'⟩ else e
  have hFQ' : ∀ x (hx : x ∈ Q), F x = FQ ⟨x, hx⟩ := fun x hx => dif_pos hx
  have hFP' : ∀ x (hx : x ∈ P), F x = FP ⟨x, hx⟩ := fun x hx => by
    by_cases hxQ : x ∈ Q
    · exact (hFQ' x hxQ).trans (hagree x hxQ hx)
    · exact (dif_neg hxQ).trans (dif_pos hx)
  have hπF : ∀ x ∈ Q ∪ P, π (F x) = x := by
    rintro x (hx | hx)
    · rw [hFQ' x hx]; exact congrFun hFQ ⟨x, hx⟩
    · rw [hFP' x hx]; exact congrFun hFP ⟨x, hx⟩
  have hFc : ContinuousOn F (Q ∪ P) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hQ hP <;>
      rw [continuousOn_iff_continuous_domRestrict]
    · exact FQ.continuous.congr fun x => (hFQ' x x.2).symm
    · exact FP.continuous.congr fun x => (hFP' x x.2).symm
  have hUc : IsCompact (Q ∪ P) := hQ.isCompact.union hP.isCompact
  have hUp : IsPreconnected (Q ∪ P) := IsPreconnected.union a haQ haP
    (isPreconnected_iff_preconnectedSpace.2 inferInstance)
    (isPreconnected_iff_preconnectedSpace.2 inferInstance)
  have hFa : F a = e := (hFQ' a haQ).trans hFQa
  have hcomp : connectedComponentIn (manifoldBoundary 3 X) e = F '' (Q ∪ P) := by
    refine Subset.antisymm (fun w hw => ?_) ((hUp.image F hFc).subset_connectedComponentIn
      ⟨a, .inl haQ, hFa⟩ (image_subset_iff.2 fun x hx => (hbdX _).2 ((hπF x hx).symm ▸ hx)))
    set D := connectedComponentIn (manifoldBoundary 3 X) e
    have : PreconnectedSpace D :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have hD : ∀ t : D, π t ∈ Q ∪ P := fun t =>
      (hbdX _).1 (connectedComponentIn_subset _ _ t.2)
    let e₀ : D := ⟨e, mem_connectedComponentIn ((hbdX _).2 (.inl (e.2.symm ▸ haQ)))⟩
    refine ⟨π w, hD ⟨w, hw⟩, congrFun (hπc.eq_of_comp_eq (g₁ := fun t : D => F (π t))
      (g₂ := fun t => (t : X)) (hFc.comp_continuous (hπc.continuous.comp continuous_subtype_val) hD)
      continuous_subtype_val (funext fun t => hπF _ (hD t)) e₀ ?_) ⟨w, hw⟩⟩
    show F (π e) = e
    rw [show π e = a from e.2, hFa]
  -- the lift of the first part carries the group of the covering
  have hFQinj : Injective FQ := fun s t h =>
    Subtype.ext ((congrFun hFQ s).symm.trans ((congrArg π h).trans (congrFun hFQ t)))
  have : CompactSpace Q := isCompact_iff_compactSpace.1 hQ.isCompact
  set A := range FQ
  let e' : Q ≃ₜ A := (FQ.continuous.isClosedEmbedding hFQinj).isEmbedding.toHomeomorph
  have hπQ : Bijective (FundamentalGroup.map FQ ⟨a, haQ⟩) := by
    refine bijective_map_of_lift (π := πC) (f := iQ) (ContinuousMap.ext (congrFun hFQ)) hFQa e.2 rfl
      (hπc.injective_path_homotopic_map _ _) ?_ ?_
    · intro δ δ' h
      simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h
      exact hinj h
    · rw [hH]
      refine Subgroup.ext fun η => ?_
      simp only [H, MonoidHom.mem_range, FundamentalGroup.mapOfEq_apply,
        Path.Homotopic.Quotient.cast_rfl_rfl]
      rfl
  have hπA : Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) (e' ⟨a, haQ⟩)) := by
    have he : ∀ δ, FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X))
        (e' ⟨a, haQ⟩) (FundamentalGroup.map (e' : C(Q, A)) ⟨a, haQ⟩ δ) =
          FundamentalGroup.map FQ ⟨a, haQ⟩ δ := fun δ => by
      induction δ using Path.Homotopic.Quotient.ind with | mk d => rfl
    exact (Bijective.of_comp_iff _ (bijective_fundamentalGroup_map_homeomorph e' _)).1
      (Eq.mpr (congrArg Bijective (funext he)) hπQ)
  obtain ⟨x₀, hx₀P, hx₀Q⟩ := not_subset.1 hne
  have hy : F x₀ ∈ connectedComponentIn (manifoldBoundary 3 X) e :=
    hcomp ▸ mem_image_of_mem F (.inr hx₀P)
  have hyX : F x₀ ∈ manifoldBoundary 3 X := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hunion⟩ := compactSpace_and_manifoldBoundary_eq_union hXm hXπ
    (A := A) (range_subset_iff.2 fun s => (hbdX _).2
      (.inl (by rw [show π (FQ s) = s from congrFun hFQ s]; exact s.2))) hπA hyX
    (by rw [← connectedComponentIn_eq hy, hcomp]; exact hUc.image_of_continuousOn hFc) (by
      rintro ⟨s, hs⟩
      exact hx₀Q ((congrFun hFQ s).symm.trans ((congrArg π hs).trans (hπF x₀ (.inr hx₀P))) ▸ s.2))
  rw [← connectedComponentIn_eq hy, hcomp] at hunion
  -- so the covering has one sheet
  refine ⟨hinj, fun δ => (?_ : δ ∈ H)⟩
  refine (hmem δ).2 (Subtype.ext ?_)
  set x := hπc.monodromy δ e
  rcases (hunion ▸ (hbdX _).2 (.inl (x.2.symm ▸ haQ)) : (x : X) ∈ A ∪ F '' (Q ∪ P))
    with ⟨s, hs⟩ | ⟨z, hz, hzx⟩
  · have hsa : (s : M) = a := (congrFun hFQ s).symm.trans ((congrArg π hs).trans x.2)
    rw [← hs, ← hFQa]
    exact congrArg FQ (Subtype.ext hsa)
  · have hza : z = a := (hπF z hz).symm.trans ((congrArg π hzx).trans x.2)
    rw [← hzx, hza, hFa]

end Canon

end

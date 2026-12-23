import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary
import Canon.Other.Proofs.Lemmas.Topology.EdgeLoop
import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets

/-!
# Surfaces with finitely many interior points removed

Removing finitely many interior points from a connected surface leaves it path connected, and
every loop of the surface is homotopic to one that avoids them.
-/

noncomputable section

open Set Function Topology Metric

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- An interior point of a surface has small simply connected neighbourhoods that stay path
connected without it. -/
theorem exists_punctured_nhds {p : X} (hp : p ∈ manifoldInterior 2 X) {U : Set X} (hU : IsOpen U)
    (hpU : p ∈ U) :
    ∃ B ⊆ U, IsOpen B ∧ p ∈ B ∧ IsSimplyConnected B ∧ IsPathConnected (B \ {p}) := by
  obtain ⟨e, he⟩ := hp
  have hn : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) := Filter.inter_mem
    (e.open_target.mem_nhds (e.map_source he))
    ((e.continuousAt_symm (e.map_source he)).preimage_mem_nhds
      (hU.mem_nhds (by rwa [e.left_inv he])))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hn
  have hc : ContinuousOn e.symm (ball (e p) r) :=
    e.continuousOn_symm.mono (hball.trans inter_subset_left)
  refine ⟨e.symm '' ball (e p) r, ?_, ?_, ⟨e p, mem_ball_self hr, e.left_inv he⟩,
    ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact (hball hz).2
  · exact e.symm.isOpen_image_of_subset_source isOpen_ball (hball.trans inter_subset_left)
  · have : ContractibleSpace (ball (e p) r) :=
      (convex_ball _ _).contractibleSpace ⟨_, mem_ball_self hr⟩
    exact (e.symm.homeomorphOfImageSubsetSource (s := ball (e p) r)
      (hball.trans inter_subset_left) rfl).symm.toHomotopyEquiv.simplyConnectedSpace
  · have heq : e.symm '' ball (e p) r \ {p} = e.symm '' (ball (e p) r \ {e p}) := by
      ext y
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hne⟩
        exact ⟨z, ⟨hz, fun h => hne (by rw [h]; exact e.left_inv he)⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hne⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, fun h => hne ((e.right_inv (hball hz).1).symm.trans (congrArg e h))⟩
    rw [heq]
    refine IsPathConnected.image' ?_ (hc.mono sdiff_subset)
    refine (IsOpen.isConnected_iff_isPathConnected (isOpen_ball.sdiff isClosed_singleton)).1
      ⟨?_, isPreconnected_ball_diff_center ?_ _ r⟩
    · refine ⟨e p + (r / 2) • EuclideanSpace.single 0 1, ?_, ?_⟩
      · simp [dist_eq_norm, norm_smul, abs_of_pos hr, hr]
      · intro h
        have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0)
          (show e p + (r / 2) • EuclideanSpace.single 0 (1 : ℝ) = e p from h)
        simp [hr.ne'] at h'
    · rw [← Module.finrank_eq_rank, finrank_euclideanSpace, Fintype.card_fin]
      exact_mod_cast Nat.one_lt_two

/-- Removing an interior point from a path connected surface leaves it path connected and onto on
fundamental groups. -/
theorem isPathConnected_compl_point_and_surjective [T2Space X] [PathConnectedSpace X]
    [LocallyPathConnectedSpace X] {p : X} (hp : p ∈ manifoldInterior 2 X) :
    IsPathConnected ({p}ᶜ : Set X) ∧ ∀ x : ({p}ᶜ : Set X), Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(({p}ᶜ : Set X), X)) x) := by
  obtain ⟨B, -, hBo, hpB, hBc, hBp⟩ := exists_punctured_nhds hp isOpen_univ (mem_univ p)
  obtain ⟨b, hb⟩ := hBp.nonempty
  have hAo : IsOpen ({p}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  have hbA : b ∈ ({p}ᶜ : Set X) := hb.2
  have hAB : ({p}ᶜ : Set X) ∩ B = B \ {p} := by
    rw [sdiff_eq, inter_comm]
  have hA : IsPathConnected ({p}ᶜ : Set X) := by
    refine (hAo.isConnected_iff_isPathConnected).1 ⟨⟨b, hbA⟩, ?_⟩
    set C := connectedComponentIn ({p}ᶜ : Set X) b with hC
    have hBC : B \ {p} ⊆ C :=
      hBp.isConnected.isPreconnected.subset_connectedComponentIn hb fun y hy => hy.2
    suffices C = ({p}ᶜ : Set X) from this ▸ isPreconnected_connectedComponentIn
    refine (connectedComponentIn_subset _ _).antisymm fun y hy => ?_
    by_contra hyC
    have hopen : ∀ z, IsOpen (connectedComponentIn ({p}ᶜ : Set X) z) := fun z =>
      hAo.connectedComponentIn
    let D := ⋃ z ∈ ({p}ᶜ : Set X) \ C, connectedComponentIn ({p}ᶜ : Set X) z
    have hD : ∀ z ∈ D, z ∈ ({p}ᶜ : Set X) ∧ z ∉ C := by
      intro z hz
      obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
      refine ⟨connectedComponentIn_subset _ _ hzw, fun hzC => hw.2 ?_⟩
      rw [hC, connectedComponentIn_eq hzC, ← connectedComponentIn_eq hzw]
      exact mem_connectedComponentIn hw.1
    obtain ⟨z, -, hz₁, hz₂⟩ := isPreconnected_univ (C ∪ B) D ((hopen b).union hBo)
      (isOpen_biUnion fun z _ => hopen z)
      (fun z _ => by
        by_cases hzC : z ∈ C
        · exact Or.inl (Or.inl hzC)
        · rcases eq_or_ne z p with rfl | hzp
          · exact Or.inl (Or.inr hpB)
          · exact Or.inr (mem_iUnion₂.2 ⟨z, ⟨hzp, hzC⟩, mem_connectedComponentIn hzp⟩))
      ⟨p, mem_univ p, Or.inr hpB⟩
      ⟨y, mem_univ y, mem_iUnion₂.2 ⟨y, ⟨hy, hyC⟩, mem_connectedComponentIn hy⟩⟩
    obtain ⟨hzA, hzC⟩ := hD z hz₂
    rcases hz₁ with h | h
    · exact hzC h
    · exact hzC (hBC ⟨h, hzA⟩)
  refine ⟨hA, ?_⟩
  have := isPathConnected_iff_pathConnectedSpace.1 hA
  let i : C(({p}ᶜ : Set X), X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hb' : Surjective (FundamentalGroup.map i ⟨b, hbA⟩) := by
    refine MonoidHom.range_eq_top.1 (eq_top_iff.2 fun γ _ => ?_)
    refine mem_subgroup_of_two_open hAo hBo (fun x => ?_) hA hBc.isPathConnected (hAB ▸ hBp)
      (hAB ▸ hb : b ∈ ({p}ᶜ : Set X) ∩ B) _ (fun q hq => ?_) γ
    · rcases eq_or_ne x p with rfl | h
      · exact Or.inr hpB
      · exact Or.inl h
    · rcases hq with hq | hq
      · exact ⟨FundamentalGroup.fromPath ⟦
          { toFun := fun t => (⟨q t, hq (mem_range_self t)⟩ : ({p}ᶜ : Set X))
            source' := Subtype.ext q.source
            target' := Subtype.ext q.target }⟧, congrArg (Quotient.mk _) (Path.ext rfl)⟩
      · have h1 : Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.mk (Path.refl b) :=
          Path.Homotopic.Quotient.eq.2 (hBc.path_homotopic hq
            (by rw [Path.refl_range]; exact singleton_subset_iff.2 hb.1))
        rw [h1]
        exact one_mem _
  intro x γ
  let σ : Path (⟨b, hbA⟩ : ({p}ᶜ : Set X)) x := PathConnectedSpace.somePath _ _
  obtain ⟨δ, hδ⟩ := hb'
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (σ.map i.continuous)).symm γ)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath σ δ, ?_⟩
  rw [map_equivOfPath, hδ, MulEquiv.apply_symm_apply]

/-- Removing finitely many interior points from a path connected surface leaves it path connected
and onto on fundamental groups. -/
theorem isPathConnected_compl_finite_and_surjective
    (h : IsTopologicalManifoldWithBoundary 2 X) [PathConnectedSpace X] {P : Set X} (hP : P.Finite)
    (hint : P ⊆ manifoldInterior 2 X) :
    IsPathConnected Pᶜ ∧ ∀ x : (Pᶜ : Set X), Surjective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C((Pᶜ : Set X), X)) x) := by
  have := h.t2Space
  induction P, hP using Set.Finite.induction_on with
  | empty =>
    refine ⟨by simpa using pathConnectedSpace_iff_univ.1 inferInstance, fun x γ => ?_⟩
    induction γ using Path.Homotopic.Quotient.ind with | mk q => ?_
    exact ⟨FundamentalGroup.fromPath ⟦
      { toFun := fun t => (⟨q t, notMem_empty _⟩ : ((∅ : Set X)ᶜ : Set X))
        source' := Subtype.ext q.source
        target' := Subtype.ext q.target }⟧, congrArg (Quotient.mk _) (Path.ext rfl)⟩
  | @insert a S haS hS ih =>
    obtain ⟨hpc, hsurj⟩ := ih ((subset_insert a S).trans hint)
    have := isPathConnected_iff_pathConnectedSpace.1 hpc
    have hSo : IsOpen Sᶜ := hS.isClosed.isOpen_compl
    have := (h.of_isOpenEmbedding hSo.isOpenEmbedding_subtypeVal).locallyPathConnectedSpace
    have ha : (⟨a, haS⟩ : (Sᶜ : Set X)) ∈ manifoldInterior 2 (Sᶜ : Set X) := by
      by_contra hb
      exact (mem_manifoldBoundary_subtype_iff hSo _).1 hb (hint (mem_insert a S))
    obtain ⟨hpc', hsurj'⟩ := isPathConnected_compl_point_and_surjective ha
    have himage : Subtype.val '' ({⟨a, haS⟩}ᶜ : Set (Sᶜ : Set X)) = (insert a S)ᶜ := by
      ext y
      simp [and_comm]
    refine ⟨himage ▸ hpc'.image continuous_subtype_val, fun x γ => ?_⟩
    have hxS : (x : X) ∈ Sᶜ := fun hx => x.2 (mem_insert_of_mem a hx)
    have hxa : (⟨x, hxS⟩ : (Sᶜ : Set X)) ∈ ({⟨a, haS⟩}ᶜ : Set (Sᶜ : Set X)) :=
      fun he => x.2 (Or.inl (congrArg Subtype.val he))
    obtain ⟨δ, hδ⟩ := hsurj ⟨x, hxS⟩ γ
    obtain ⟨ε, hε⟩ := hsurj' ⟨_, hxa⟩ δ
    let k : C(({⟨a, haS⟩}ᶜ : Set (Sᶜ : Set X)), ((insert a S)ᶜ : Set X)) :=
      ⟨fun y => ⟨y.1, himage ▸ mem_image_of_mem _ y.2⟩, by fun_prop⟩
    refine ⟨FundamentalGroup.map k ⟨_, hxa⟩ ε, ?_⟩
    rw [← hδ, ← hε]
    exact ((fundamentalGroup_map_comp ⟨Subtype.val, continuous_subtype_val⟩ k ε).symm.trans
      (fundamentalGroup_map_comp ⟨Subtype.val, continuous_subtype_val⟩
        ⟨Subtype.val, continuous_subtype_val⟩ ε))

end Canon

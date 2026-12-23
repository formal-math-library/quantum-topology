import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Position
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.MeshExistence

/-!
# Meshes without holes around compact sets

In a connected 3-manifold a non-empty compact set lies in the interior of a mesh whose image holds
each compact set whose frontier it holds. A mesh around the set and the components of its
complement with compact closure is cut by a grid so fine that the cells near the set avoid finitely
many arcs from the rim of the mesh to infinity; then the holes of these cells lie in the mesh and
are unions of cells.

## Main results

* `Canon.exists_isCompact_holes_subset`
* `Canon.exists_isMesh_around`
-/

noncomputable section

open Set Filter Function Metric Geometry Topology
open scoped Manifold ContDiff

namespace Canon

/-- In a connected, locally connected, locally compact space the components of the complement of a
non-empty compact set that have compact closure lie in one compact set. -/
theorem exists_isCompact_holes_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [LocallyConnectedSpace X] [PreconnectedSpace X] {C : Set X}
    (hC : IsCompact C) (hne : C.Nonempty) :
    ∃ D, IsCompact D ∧ C ⊆ D ∧
      ∀ y ∉ D, ¬ IsCompact (closure (connectedComponentIn Cᶜ y)) := by
  classical
  obtain ⟨D₀, hD₀, hCD₀, -⟩ := exists_compact_between hC isOpen_univ (subset_univ C)
  have hCD : C ⊆ D₀ := hCD₀.trans interior_subset
  have hfr : frontier D₀ ⊆ Cᶜ := fun z hz hzC => hz.2 (hCD₀ hzC)
  obtain ⟨t, ht⟩ := (hD₀.of_isClosed_subset isClosed_frontier
    hD₀.isClosed.frontier_subset).elim_finite_subcover
      (fun z : frontier D₀ => connectedComponentIn Cᶜ z)
      (fun z => hC.isClosed.isOpen_compl.connectedComponentIn)
      fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, mem_connectedComponentIn (hfr hz)⟩
  let t' := t.filter fun z : frontier D₀ => IsCompact (closure (connectedComponentIn Cᶜ (z : X)))
  refine ⟨D₀ ∪ ⋃ z ∈ t', closure (connectedComponentIn Cᶜ z),
    hD₀.union (t'.isCompact_biUnion fun z hz => (Finset.mem_filter.1 hz).2),
    hCD.trans subset_union_left, fun y hy hcomp => ?_⟩
  set Q := connectedComponentIn Cᶜ y with hQdef
  have hyC : y ∈ Cᶜ := fun h => hy (.inl (hCD h))
  by_cases hmeet : (Q ∩ frontier D₀).Nonempty
  · obtain ⟨z, hzQ, hz⟩ := hmeet
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (ht hz)
    have hQ : Q = connectedComponentIn Cᶜ i :=
      (connectedComponentIn_eq hzQ).trans (connectedComponentIn_eq hzi).symm
    refine hy (.inr (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, hQ ▸ hcomp⟩, ?_⟩))
    exact subset_closure (hQ ▸ mem_connectedComponentIn hyC)
  have hQD : Q ⊆ D₀ᶜ := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
      hD₀.isClosed.isOpen_compl isOpen_interior (disjoint_compl_left.mono_right interior_subset)
      (fun z hz => ?_) ⟨y, mem_connectedComponentIn hyC, fun h => hy (.inl h)⟩
    exact (em (z ∈ D₀)).symm.imp id fun h => by_contra fun h' =>
      hmeet ⟨z, hz, subset_closure h, h'⟩
  have hclosed : IsClosed Q := by
    refine closure_subset_iff_isClosed.1 fun z hz => ?_
    have hzC : z ∈ Cᶜ := fun hzC => by
      obtain ⟨w, hw, hwQ⟩ := mem_closure_iff.1 hz _ isOpen_interior (hCD₀ hzC)
      exact hQD hwQ (interior_subset hw)
    obtain ⟨w, hw, hwQ⟩ := mem_closure_iff.1 hz _
      hC.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzC)
    rw [hQdef, connectedComponentIn_eq hwQ, ← connectedComponentIn_eq hw]
    exact mem_connectedComponentIn hzC
  have huniv := IsClopen.eq_univ ⟨hclosed, hC.isClosed.isOpen_compl.connectedComponentIn⟩
    ⟨y, mem_connectedComponentIn hyC⟩
  obtain ⟨c, hc⟩ := hne
  have hcC : c ∈ Cᶜ := connectedComponentIn_subset Cᶜ y (huniv ▸ mem_univ c :)
  exact hcC hc

/-- Before the end of a segment into the closed cell of its first point, an affine function has
the sign it has at that point. -/
private theorem sign_lineMap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℓ : E →ᴬ[ℝ] ℝ} {y z : E}
    (hz : SignType.sign (ℓ z) = 0 ∨ SignType.sign (ℓ z) = SignType.sign (ℓ y)) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    SignType.sign (ℓ (AffineMap.lineMap y z ρ)) = SignType.sign (ℓ y) := by
  have hval : ℓ (AffineMap.lineMap y z ρ) = (1 - ρ) * ℓ y + ρ * ℓ z := by
    have := ℓ.toAffineMap.apply_lineMap y z ρ
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at this
    rw [AffineMap.lineMap_apply_module]
    simpa using this
  rw [hval]
  rcases hz with h | h
  · rw [sign_eq_zero_iff.1 h, mul_zero, add_zero, sign_mul, sign_pos (sub_pos.2 h1), one_mul]
  · rcases lt_trichotomy (ℓ y) 0 with hy | hy | hy
    · have := sign_eq_neg_one_iff.1 (h.trans (sign_neg hy))
      rw [sign_neg hy, sign_neg]
      nlinarith
    · have := sign_eq_zero_iff.1 (h.trans (by rw [hy, sign_zero]))
      simp [hy, this]
    · have := sign_eq_one_iff.1 (h.trans (sign_pos hy))
      rw [sign_pos hy, sign_pos]
      nlinarith

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A non-empty compact set of a connected 3-manifold lies in the interior of a mesh whose image
holds each compact set whose frontier it holds. -/
theorem exists_isMesh_around [ConnectedSpace M] {C : Set M} (hC : IsCompact C)
    (hne : C.Nonempty) :
    ∃ (n : ℕ) (K : SimplicialComplex ℝ (Fin n → ℝ)) (φ : (Fin n → ℝ) → M),
      IsMesh K φ ∧ C ⊆ interior (φ '' K.space) ∧
        ∀ B, IsCompact B → frontier B ⊆ φ '' K.space → B ⊆ φ '' K.space := by
  classical
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : Nonempty M := ⟨hne.some⟩
  obtain ⟨D, hD, hCD, hfar⟩ := exists_isCompact_holes_subset hC hne
  obtain ⟨n, K₀, φ, hK₀, hDK⟩ := exists_isMesh hD
  have hcont : ContinuousOn φ K₀.space := hK₀.isSmoothComplex.continuousOn
  have hspace : IsCompact K₀.space := hK₀.isSmoothComplex.isCompact_space
  set S₀ := φ '' K₀.space
  have hS₀ : IsCompact S₀ := hK₀.isSmoothComplex.isCompact_image
  have hCS : C ⊆ interior S₀ := hCD.trans hDK
  obtain ⟨D₂, hD₂, hSD₂, hfar₂⟩ :=
    exists_isCompact_holes_subset hS₀ (hne.mono (hCS.trans interior_subset))
  -- connected compact sets from the rim to far points
  have harc : ∀ z ∈ S₀ \ interior S₀, ∃ T : Set M, IsCompact T ∧ IsPreconnected T ∧ T ⊆ Cᶜ ∧
      T ∈ 𝓝 z ∧ ∃ w ∈ T, w ∉ D₂ := fun z hz => by
    set R := connectedComponentIn Cᶜ z
    have hzC : z ∈ Cᶜ := fun h => hz.2 (hCS h)
    have hR : IsOpen R := hC.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨w, hwR, hw⟩ : ∃ w ∈ R, w ∉ D₂ := by
      by_contra! hsub
      exact hfar z (fun h => hz.2 (hDK h))
        (hD₂.of_isClosed_subset isClosed_closure (closure_minimal hsub hD₂.isClosed))
    obtain ⟨γ, hγ⟩ := (hR.isConnected_iff_isPathConnected.1
      (isConnected_connectedComponentIn_iff.2 hzC)).joinedIn z (mem_connectedComponentIn hzC) w hwR
    obtain ⟨Z, hZ, hzZ, hZR⟩ := exists_compact_between isCompact_singleton hR
      (singleton_subset_iff.2 (mem_connectedComponentIn hzC))
    rw [singleton_subset_iff] at hzZ
    set N := connectedComponentIn (interior Z) z
    have hNZ : closure N ⊆ Z :=
      closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hZ.isClosed
    refine ⟨closure N ∪ range γ, (hZ.of_isClosed_subset isClosed_closure hNZ).union
      (isCompact_range γ.continuous), ?_, union_subset ((hNZ.trans hZR).trans
        (connectedComponentIn_subset _ _)) (range_subset_iff.2 fun t =>
          connectedComponentIn_subset _ _ (hγ t)), ?_, w, .inr ⟨1, γ.target⟩, hw⟩
    · exact IsPreconnected.union z (subset_closure (mem_connectedComponentIn hzZ))
        ⟨0, γ.source⟩ isPreconnected_connectedComponentIn.closure
        (isPreconnected_range γ.continuous)
    · exact mem_of_superset (isOpen_interior.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn hzZ)) (subset_closure.trans subset_union_left)
  choose! T hTc hTp hTC hTn hTw using harc
  obtain ⟨t₀, ht₀, hcov⟩ := (hS₀.diff isOpen_interior).elim_nhds_subcover T hTn
  set Tall := ⋃ z ∈ t₀, T z
  have hTall : IsCompact Tall := t₀.isCompact_biUnion fun z hz => hTc z (ht₀ z hz)
  have hdisj : Disjoint Tall C := disjoint_iUnion₂_left.2 fun z hz =>
    disjoint_left.2 fun x hx hxC => hTC z (ht₀ z hz) hx hxC
  -- the cells near the set
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hcont Tallᶜ hTall.isClosed.isOpen_compl
  obtain ⟨r, hr, t, htV, hCt⟩ := exists_finset_closedBall
    (hspace.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hspace.isClosed hC.isClosed)
      inter_subset_left) hV
    fun x hx => (hVeq.subset ⟨fun h => disjoint_left.1 hdisj h hx.2, hx.1⟩).1
  choose P hP using fun a : t =>
    exists_halfSpaceInter_eq_closedBall (a : Fin n → ℝ) (by positivity : 0 ≤ 2 * r)
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK₀.finite
  set L := L₀ ∪ Finset.univ.biUnion P
  set U := K₀.space ∩ ⋃ a : t, halfSpaceInter (P a)
  have hKL : IsSignClosed L K₀.space :=
    IsSignClosed.biUnion fun s hs => (hL₀ s hs).mono Finset.subset_union_left
  have hU : IsSignClosed L U := by
    refine hKL.inter ?_
    have := IsSignClosed.biUnion (L := L) (S := (univ : Set t)) fun a _ =>
      isSignClosed_halfSpaceInter (Q := P a) fun ℓ hℓ => Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hℓ⟩)
    simpa using this
  have hUc : IsCompact U := hspace.inter_right (isClosed_iUnion_of_finite fun a =>
    (hP a).symm ▸ isClosed_closedBall)
  set U' := φ '' U
  have hU'c : IsCompact U' := hUc.image_of_continuousOn (hcont.mono inter_subset_left)
  have hU'S : U' ⊆ S₀ := image_mono inter_subset_left
  have hU'T : Disjoint U' Tall := disjoint_left.2 fun y hy hyT => by
    obtain ⟨x, ⟨hx, hxa⟩, rfl⟩ := hy
    obtain ⟨a, ha⟩ := mem_iUnion.1 hxa
    rw [hP a] at ha
    exact (hVeq.superset ⟨htV a a.2 ha, hx⟩).1 hyT
  have hCU : C ⊆ interior U' := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := interior_subset (hCS hx)
    obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.1 (hCt ⟨hp, hx⟩)
    refine mem_interior.2 ⟨interior S₀ \ φ '' (K₀.space \ ball a (2 * r)), ?_,
      isOpen_interior.sdiff ((hspace.diff isOpen_ball).image_of_continuousOn
        (hcont.mono sdiff_subset)).isClosed, hCS hx, ?_⟩
    · rintro y ⟨hy, hy'⟩
      obtain ⟨q, hq, rfl⟩ := interior_subset hy
      exact mem_image_of_mem φ ⟨hq, mem_iUnion.2 ⟨⟨a, ha⟩, (hP ⟨a, ha⟩).symm ▸
        ball_subset_closedBall (by_contra fun h => hy' ⟨q, ⟨hq, h⟩, rfl⟩)⟩⟩
    · rintro ⟨q, ⟨hq, hqa⟩, hqp⟩
      exact hqa (hK₀.injOn hq hp hqp ▸ closedBall_subset_ball (by linarith) hpa)
  -- the holes of these cells lie in the mesh
  have hhole : ∀ y ∉ U', IsCompact (closure (connectedComponentIn U'ᶜ y)) → y ∈ S₀ := by
    intro y hyU hcomp
    by_contra hyS
    set Q := connectedComponentIn U'ᶜ y
    by_cases hmeet : (Q ∩ (S₀ \ interior S₀)).Nonempty
    · obtain ⟨z, hzQ, hz⟩ := hmeet
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov hz)
      obtain ⟨w, hwT, hw⟩ := hTw i (ht₀ i hi)
      have hTU : T i ⊆ U'ᶜ := fun x hx hxU =>
        disjoint_left.1 hU'T hxU (mem_biUnion hi hx)
      have hwQ : w ∈ Q := by
        rw [show Q = connectedComponentIn U'ᶜ z from connectedComponentIn_eq hzQ]
        exact (hTp i (ht₀ i hi)).subset_connectedComponentIn hzi hTU hwT
      have hsub : connectedComponentIn S₀ᶜ w ⊆ Q := by
        rw [show Q = connectedComponentIn U'ᶜ w from connectedComponentIn_eq hwQ]
        exact connectedComponentIn_mono w (compl_subset_compl.2 hU'S)
      exact hfar₂ w hw (hcomp.of_isClosed_subset isClosed_closure (closure_mono hsub))
    · have hQS : Q ⊆ S₀ᶜ := by
        refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
          hS₀.isClosed.isOpen_compl isOpen_interior
          (disjoint_compl_left.mono_right interior_subset) (fun z hz => ?_)
          ⟨y, mem_connectedComponentIn hyU, hyS⟩
        exact (em (z ∈ S₀)).symm.imp id fun h => by_contra fun h' => hmeet ⟨z, hz, h, h'⟩
      have hQo : IsOpen Q := hU'c.isClosed.isOpen_compl.connectedComponentIn
      have hQc : IsClosed Q := by
        refine closure_subset_iff_isClosed.1 fun z hz => ?_
        have hzU : z ∈ U'ᶜ := fun hzU => by
          have hzS : z ∉ interior S₀ := fun h => by
            obtain ⟨x, hx, hxQ⟩ := mem_closure_iff.1 hz _ isOpen_interior h
            exact hQS hxQ (interior_subset hx)
          obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov ⟨hU'S hzU, hzS⟩)
          exact disjoint_left.1 hU'T hzU (mem_biUnion hi hzi)
        obtain ⟨x, hx, hxQ⟩ := mem_closure_iff.1 hz _
          hU'c.isClosed.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hzU)
        rw [show Q = connectedComponentIn U'ᶜ x from connectedComponentIn_eq hxQ,
          ← connectedComponentIn_eq hx]
        exact mem_connectedComponentIn hzU
      obtain ⟨c, hc⟩ := hne
      have hcU : c ∈ U'ᶜ := connectedComponentIn_subset U'ᶜ y
        (IsClopen.eq_univ ⟨hQc, hQo⟩ ⟨y, mem_connectedComponentIn hyU⟩ ▸ mem_univ c :)
      exact hcU (interior_subset (hCU hc))
  -- with these holes
  set W := {x | x ∈ K₀.space ∧ φ x ∉ U' ∧ IsCompact (closure (connectedComponentIn U'ᶜ (φ x)))}
  have hWU : IsSignClosed L (U ∪ W) := by
    rintro y (hy | ⟨hy, hyU, hyc⟩) z hz
    · exact .inl (hU y hy z hz)
    refine or_iff_not_imp_left.2 fun hzU => ?_
    obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
    have hzs := (hL₀ s hs).mono Finset.subset_union_left y hys z hz
    have hseg : AffineMap.lineMap y z '' Icc (0 : ℝ) 1 ⊆ K₀.space \ U := by
      rintro _ ⟨ρ, hρ, rfl⟩
      refine ⟨K₀.convexHull_subset_space hs ((convex_convexHull ℝ _).segment_subset hys hzs
        (segment_eq_image_lineMap ℝ y z ▸ mem_image_of_mem _ hρ)), fun hρU => ?_⟩
      rcases hρ.2.lt_or_eq with hρ1 | rfl
      · exact hyU (mem_image_of_mem φ
          (hU _ hρU y fun ℓ => .inr (sign_lineMap_eq (hz ℓ) hρ.1 hρ1).symm))
      · rw [AffineMap.lineMap_apply_one] at hρU
        exact hzU hρU
    have hzy : φ z ∈ connectedComponentIn U'ᶜ (φ y) := by
      refine ((isPreconnected_Icc.image _ AffineMap.lineMap_continuous.continuousOn).image φ
        (hcont.mono fun x hx => (hseg hx).1)).subset_connectedComponentIn
        ⟨y, ⟨0, by simp, AffineMap.lineMap_apply_zero _ _⟩, rfl⟩ ?_
        ⟨z, ⟨1, by simp, AffineMap.lineMap_apply_one _ _⟩, rfl⟩
      rintro _ ⟨x, hx, rfl⟩ ⟨u, hu, hux⟩
      exact (hseg hx).2 (hK₀.injOn hu.1 (hseg hx).1 hux ▸ hu)
    refine ⟨K₀.convexHull_subset_space hs hzs, connectedComponentIn_subset _ _ hzy, ?_⟩
    rwa [← connectedComponentIn_eq hzy]
  have hsub : U ∪ W ⊆ K₀.space := union_subset inter_subset_left fun x hx => hx.1
  have hsp := hWU.space_signComplex ((isBounded_space hK₀.finite).subset hsub)
  refine ⟨n, signComplex L (U ∪ W), φ, ?_, ?_, fun B hB hfr y hy => ?_⟩
  · obtain ⟨O, hO, hKO, hφ⟩ := hK₀.contMDiffOn
    refine ⟨finite_faces_signComplex _ _, hK₀.injOn.mono (hsp.symm ▸ hsub),
      ⟨O, hO, (hsp.symm ▸ hsub).trans hKO, hφ⟩, fun s hs x hx w hw => ?_⟩
    obtain ⟨v, hv, htop⟩ := exists_top_signComplex hs
    obtain ⟨s₀, hs₀, hvs⟩ := SimplicialComplex.mem_space_iff.1 (hsub (hs.2.1 v hv).1)
    have hss : (s : Set (Fin n → ℝ)) ⊆ convexHull ℝ (s₀ : Set (Fin n → ℝ)) := fun z hz =>
      (hL₀ s₀ hs₀).mono Finset.subset_union_left v hvs z (htop z (subset_convexHull ℝ _ hz))
    refine hK₀.injective_mfderiv s₀ hs₀ x (convexHull_min hss (convex_convexHull ℝ _) hx) w ?_
    exact vectorSpan_convexHull (s₀ : Set (Fin n → ℝ)) ▸ vectorSpan_mono ℝ hss hw
  · rw [hsp, image_union]
    exact hCU.trans (interior_mono subset_union_left)
  rw [hsp, image_union] at hfr ⊢
  refine or_iff_not_imp_left.2 fun hyU => ?_
  have hcomp : IsCompact (closure (connectedComponentIn U'ᶜ y)) := by
    by_cases hmeet : (connectedComponentIn U'ᶜ y ∩ frontier B).Nonempty
    · obtain ⟨z, hzQ, hz⟩ := hmeet
      rcases hfr hz with h | ⟨x, hx, rfl⟩
      · exact absurd h (connectedComponentIn_subset _ _ hzQ)
      · rw [connectedComponentIn_eq hzQ]
        exact hx.2.2
    · refine hB.of_isClosed_subset isClosed_closure (closure_minimal ?_ hB.isClosed)
      refine (isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_interior
        hB.isClosed.isOpen_compl (disjoint_compl_right.mono_left interior_subset)
        (fun z hz => ?_) ⟨y, mem_connectedComponentIn hyU, ?_⟩).trans interior_subset
      · exact (em (z ∈ B)).imp (fun h => by_contra fun h' =>
          hmeet ⟨z, hz, subset_closure h, h'⟩) id
      · exact by_contra fun h => hmeet ⟨y, mem_connectedComponentIn hyU, subset_closure hy, h⟩
  obtain ⟨x, hx, rfl⟩ := hhole y hyU hcomp
  exact mem_image_of_mem φ ⟨hx, hyU, hcomp⟩

end Canon

end

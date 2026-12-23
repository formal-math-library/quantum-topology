/-
The components of the boundary part of the universal cover are the cusps.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BorderedCover
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.BoundaryCollapse
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.OrderPreserved

/-!
# Boundary points of the universal cover and cusps

Let `P` be a closed part of the boundary of a compact surface `W`, and let the complement of `P`
have an ideal triangulation on a Farey set. The universal cover of the complement lies in that of
`W`. Every point of the latter over `P` is in the closure of exactly one cusp. If `P` has finitely
many components, two such points have the same cusp if and only if they are joined over `P`, and
every cusp has such points.

## Main results

* `StatementNotions.OpenModuli.IsBorderedCover.existsUnique_cusp`: the cusp of a point over `P`.
* `StatementNotions.OpenModuli.IsBorderedCover.cusp_eq_iff_joinedIn`: points with the same cusp.
* `StatementNotions.OpenModuli.IsBorderedCover.exists_comap_nhds_le_cusp`: every cusp has points.
-/

open Set Filter Topology Function Manifold
open scoped Manifold

noncomputable section

namespace StatementNotions.OpenModuli

variable {W E X G : Type*} [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace X] [Group G]
  [MulAction G E] [MulAction G X] {P N : Set W}
  {p : E → {x : W // x ∉ P}} {q : X → W} {j : E → X}

namespace IsBorderedCover

/-- Points that are joined near `P` are moved to points joined over `P`. -/
private theorem joinedIn_collapse {F : C(unitInterval × W, W)} {M : C(unitInterval × X, X)}
    (hF : ∀ x ∈ N, F (1, x) ∈ P) (hM : ∀ t z, q (M (t, z)) = F (t, q z)) {x y : X}
    (hxy : JoinedIn (q ⁻¹' N) x y) : JoinedIn (q ⁻¹' P) (M (1, x)) (M (1, y)) := by
  obtain ⟨γ, hγ⟩ := hxy
  refine ⟨⟨⟨fun t => M (1, γ t), by fun_prop⟩, by simp, by simp⟩, fun t => ?_⟩
  show q (M (1, γ t)) ∈ P
  rw [hM]
  exact hF _ (hγ t)

variable [ChartedSpace (EuclideanHalfSpace 2) W]

/-- The universal cover is locally path connected. -/
theorem locallyPathConnectedSpace (h : IsBorderedCover (G := G) p q j) :
    LocallyPathConnectedSpace X :=
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) W
  h.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace

section Dense

variable [IsManifold (𝓡∂ 2) 1 W]

/-- The points off `P` are dense. -/
theorem denseRange (h : IsBorderedCover (G := G) p q j) (hPb : P ⊆ (𝓡∂ 2).boundary W) :
    DenseRange j := by
  refine Dense.mono (fun x hx => h.range_eq.ge fun hP => ?_)
    ((ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := W)).preimage
      h.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.isOpenMap)
  exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx (hPb hP)

/-- The traces of the neighbourhoods of a point form a proper filter. -/
theorem neBot_comap_nhds (h : IsBorderedCover (G := G) p q j) (hPb : P ⊆ (𝓡∂ 2).boundary W)
    (x : X) : (comap j (𝓝 x)).NeBot :=
  comap_neBot fun _ hA =>
    let ⟨_, h1, e, he⟩ := mem_closure_iff_nhds.1 (h.denseRange hPb x) _ hA
    ⟨e, he ▸ h1⟩

/-- A connected open set stays connected without the points over `P`. -/
theorem isPreconnected_preimage [T2Space W] [CompactSpace W] (h : IsBorderedCover (G := G) p q j)
    (hPb : P ⊆ (𝓡∂ 2).boundary W) {U : Set X} (hU : IsOpen U) (hUc : IsPreconnected U) :
    IsPreconnected (j ⁻¹' U) := by
  have := (𝓡∂ 2).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) W
  have := Subtype.preconnectedSpace hUc
  have hq : IsLocalHomeomorph fun u : U => q u :=
    h.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.comp
      hU.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have h1 := (isPreconnected_preimage_interior hq).image Subtype.val
    continuous_subtype_val.continuousOn
  rw [← h.isOpenEmbedding.toIsInducing.isPreconnected_image, image_preimage_eq_inter_range]
  refine h1.subset_closure ?_ fun x hx => ?_
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨u.2, h.range_eq.ge fun hP => ?_⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hu (hPb hP)
  · have hd := (ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := W)).preimage hq.isOpenMap
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨x, hx.1⟩, hd _, rfl⟩

end Dense

variable {C ι : Type*} [CircularOrder C] [MulAction G C] [SimplyConnectedSpace E]
  {cusp : C → Filter E}

omit [TopologicalSpace X] [MulAction G X] [ChartedSpace (EuclideanHalfSpace 2) W] in
/-- A proper filter lies in at most one cusp. -/
private theorem eq_of_le_cusp (T : FareySet.IdealTriangulation G p cusp ι) {F : Filter E}
    (hF : F.NeBot) {a b : C} (ha : F ≤ cusp a) (hb : F ≤ cusp b) : a = b := by
  by_contra hne
  exact hF.ne (le_bot_iff.1 (T.disjoint_cusp a b hne ha hb))

omit [TopologicalSpace X] [MulAction G X] [ChartedSpace (EuclideanHalfSpace 2) W] in
/-- Near a cusp the covering map is near `P`. -/
private theorem eventually_proj_mem [CompactSpace W] (T : FareySet.IdealTriangulation G p cusp ι)
    (hN : IsOpen N) (hPN : P ⊆ N) (c : C) : ∀ᶠ e in cusp c, (p e : W) ∈ N := by
  have hK : IsCompact {x : {x : W // x ∉ P} | x.1 ∉ N} := by
    rw [Subtype.isCompact_iff]
    have e : Subtype.val '' {x : {x : W // x ∉ P} | x.1 ∉ N} = Nᶜ := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, fun hP => hx (hPN hP)⟩, hx, rfl⟩⟩
    rw [e]
    exact hN.isClosed_compl.isCompact
  filter_upwards [(T.tendsto_cusp c) hK.compl_mem_cocompact] with e he using not_not.1 he

/-- Points in the closure of a small connected set near a cusp are joined near `P`. -/
private theorem exists_mem_cusp_joinedIn [CompactSpace W]
    (T : FareySet.IdealTriangulation G p cusp ι) (h : IsBorderedCover (G := G) p q j)
    (hN : IsOpen N) (hPN : P ⊆ N) (c : C) :
    ∃ B ∈ cusp c, ∀ x ∈ closure (j '' B) ∩ q ⁻¹' N, ∀ y ∈ closure (j '' B) ∩ q ⁻¹' N,
      JoinedIn (q ⁻¹' N) x y := by
  have := h.locallyPathConnectedSpace
  have hqc : Continuous q := h.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨B, hB, hBN, hBc⟩ := T.exists_isPreconnected_cusp c _ (eventually_proj_mem T hN hPN c)
  refine ⟨B, hB, fun x hx y hy => ?_⟩
  have hsub : closure (j '' B) ∩ q ⁻¹' N ⊆ connectedComponentIn (q ⁻¹' N) x := by
    refine (hBc.image j h.isOpenEmbedding.continuous.continuousOn).subset_closure ?_
      inter_subset_left |>.subset_connectedComponentIn hx inter_subset_right
    rintro _ ⟨e, he, rfl⟩
    refine ⟨subset_closure (mem_image_of_mem j he), ?_⟩
    rw [mem_preimage, h.proj_eq]
    exact hBN he
  have hc : IsPathConnected (connectedComponentIn (q ⁻¹' N) x) :=
    ((hN.preimage hqc).connectedComponentIn.isConnected_iff_isPathConnected).1
      (isConnected_connectedComponentIn_iff.2 hx.2)
  exact (hc.joinedIn x (hsub hx) y (hsub hy)).mono (connectedComponentIn_subset _ _)

variable [T2Space W] [CompactSpace W] [IsManifold (𝓡∂ 2) 1 W]

/-- A filter of neighbourhoods of a part of `P` lies in one cusp. -/
private theorem exists_le_cusp (T : FareySet.IdealTriangulation G p cusp ι)
    (h : IsBorderedCover (G := G) p q j) (hPb : P ⊆ (𝓡∂ 2).boundary W) {F : Filter X}
    (hF : (F ⊓ 𝓟 (q ⁻¹' P)).NeBot)
    (hFc : ∀ A ∈ F, ∃ U ∈ F, U ⊆ A ∧ IsOpen U ∧ IsPreconnected U)
    (hFP : ∀ N, IsOpen N → P ⊆ N → q ⁻¹' N ∈ F) : ∃ c, comap j F ≤ cusp c := by
  refine T.exists_le_cusp _ ?_ ?_ fun A hA => ?_
  · refine comap_neBot fun A hA => ?_
    obtain ⟨U, hU, hUA, hUo, -⟩ := hFc A hA
    obtain ⟨x, hx⟩ := hF.nonempty_of_mem (inter_mem_inf hU (mem_principal_self _))
    obtain ⟨e, he⟩ := (h.denseRange hPb).exists_mem_open hUo ⟨x, hx.1⟩
    exact ⟨e, hUA he⟩
  · refine (hasBasis_cocompact.tendsto_right_iff).2 fun K hK => ?_
    have h1 := hFP (Subtype.val '' K)ᶜ (hK.image continuous_subtype_val).isClosed.isOpen_compl ?_
    · filter_upwards [preimage_mem_comap h1] with e he hK
      exact he ⟨p e, hK, (h.proj_eq e).symm⟩
    · rintro _ hx ⟨y, -, rfl⟩
      exact y.2 hx
  · obtain ⟨A', hA', hA'A⟩ := mem_comap.1 hA
    obtain ⟨U, hU, hUA, hUo, hUc⟩ := hFc A' hA'
    exact ⟨j ⁻¹' U, preimage_mem_comap hU, (preimage_mono hUA).trans hA'A,
      h.isPreconnected_preimage hPb hUo hUc⟩

/-- The points over a connected part of `P` lie in the closure of one cusp. -/
theorem exists_comap_nhdsSet_le_cusp (T : FareySet.IdealTriangulation G p cusp ι)
    (h : IsBorderedCover (G := G) p q j) (hPb : P ⊆ (𝓡∂ 2).boundary W) {K : Set X}
    (hK : IsConnected K) (hKP : K ⊆ q ⁻¹' P) : ∃ c, comap j (𝓝ˢ K) ≤ cusp c := by
  have := h.locallyPathConnectedSpace
  have hqc : Continuous q := h.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨x, hx⟩ := hK.nonempty
  refine h.exists_le_cusp T hPb ?_ (fun A hA => ?_) fun N hN hPN =>
    (hN.preimage hqc).mem_nhdsSet.2 (hKP.trans (preimage_mono hPN))
  · exact (principal_neBot_iff.2 hK.nonempty).mono
      (le_inf principal_le_nhdsSet (principal_mono.2 hKP))
  · obtain ⟨U, hU, hKU, hUA⟩ := mem_nhdsSet_iff_exists.1 hA
    exact ⟨connectedComponentIn U x, hU.connectedComponentIn.mem_nhdsSet.2
      (hK.isPreconnected.subset_connectedComponentIn hx hKU),
      (connectedComponentIn_subset _ _).trans hUA, hU.connectedComponentIn,
      isPreconnected_connectedComponentIn⟩

/-- **The cusp of a boundary point.** -/
theorem existsUnique_cusp (T : FareySet.IdealTriangulation G p cusp ι)
    (h : IsBorderedCover (G := G) p q j) (hPb : P ⊆ (𝓡∂ 2).boundary W) {x : X} (hx : q x ∈ P) :
    ∃! c, comap j (𝓝 x) ≤ cusp c := by
  obtain ⟨c, hc⟩ := h.exists_comap_nhdsSet_le_cusp T hPb (isConnected_singleton (x := x))
    (singleton_subset_iff.2 hx)
  rw [nhdsSet_singleton] at hc
  exact ⟨c, hc, fun b hb => eq_of_le_cusp T (h.neBot_comap_nhds hPb x) hb hc⟩

variable [Finite (ConnectedComponents P)]

omit [SimplyConnectedSpace E] [IsManifold (𝓡∂ 2) 1 W] in
/-- A deformation of a neighbourhood of `P` into `P` lifts to the universal cover. -/
private theorem exists_lift_collapse (h : IsBorderedCover (G := G) p q j) (hP : IsClosed P)
    (hPb : P ⊆ (𝓡∂ 2).boundary W) :
    ∃ (N : Set W) (F : C(unitInterval × W, W)) (M : C(unitInterval × X, X)), IsOpen N ∧ P ⊆ N ∧
      (∀ t, ∀ x ∈ P, F (t, x) ∈ P) ∧ (∀ x ∈ N, F (1, x) ∈ P) ∧ (∀ z, M (0, z) = z) ∧
      ∀ t z, q (M (t, z)) = F (t, q z) := by
  obtain ⟨F, hF0, hFP, -, hF1⟩ := exists_collapse hP (P := P)
    (by rwa [TopManifold.boundary_eq_modelBoundary])
  have hqc := h.isQuotientCoveringMap.isCoveringMap
  exact ⟨interior {x | F (1, x) ∈ P}, F,
    hqc.liftHomotopy (F.comp (.prodMap (.id _) ⟨q, hqc.continuous⟩)) (.id _) fun z => hF0 _,
    isOpen_interior, fun x hx => mem_interior_iff_mem_nhds.2 (hF1 x hx), hFP,
    fun x hx => (interior_subset hx : x ∈ {x | F (1, x) ∈ P}),
    fun z => hqc.liftHomotopy_zero _ _ _ _,
    fun t z => congrFun (hqc.liftHomotopy_lifts _ _ _) (t, z)⟩

/-- **Boundary points have the same cusp if and only if they are joined over `P`.** -/
theorem cusp_eq_iff_joinedIn (T : FareySet.IdealTriangulation G p cusp ι)
    (h : IsBorderedCover (G := G) p q j) (hP : IsClosed P) (hPb : P ⊆ (𝓡∂ 2).boundary W) {x y : X}
    {a b : C} (ha : comap j (𝓝 x) ≤ cusp a) (hb : comap j (𝓝 y) ≤ cusp b) (hx : q x ∈ P)
    (hy : q y ∈ P) : a = b ↔ JoinedIn (q ⁻¹' P) x y := by
  constructor
  · rintro rfl
    obtain ⟨N, F, M, hN, hPN, hFP, hF1, hM0, hM⟩ := h.exists_lift_collapse hP hPb
    obtain ⟨B, hB, hBj⟩ := exists_mem_cusp_joinedIn T h hN hPN a
    have hcl : ∀ z, comap j (𝓝 z) ≤ cusp a → z ∈ closure (j '' B) := fun z hz => by
      refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨e, heU, heB⟩ := (h.neBot_comap_nhds hPb z).nonempty_of_mem
        (inter_mem (preimage_mem_comap hU) (hz hB))
      exact ⟨j e, heU, mem_image_of_mem j heB⟩
    have htrack : ∀ z, q z ∈ P → JoinedIn (q ⁻¹' P) z (M (1, z)) := fun z hz =>
      ⟨⟨⟨fun t => M (t, z), by fun_prop⟩, hM0 z, rfl⟩, fun t => by
        show q (M (t, z)) ∈ P
        rw [hM]
        exact hFP t _ hz⟩
    exact (htrack x hx).trans ((joinedIn_collapse hF1 hM (hBj x ⟨hcl x ha, hPN hx⟩ y
      ⟨hcl y hb, hPN hy⟩)).trans (htrack y hy).symm)
  · rintro ⟨γ, hγ⟩
    obtain ⟨c, hc⟩ := h.exists_comap_nhdsSet_le_cusp T hPb (isConnected_range γ.continuous)
      (range_subset_iff.2 hγ)
    have hle : ∀ t, comap j (𝓝 (γ t)) ≤ cusp c := fun t =>
      (comap_mono (nhds_le_nhdsSet (mem_range_self t))).trans hc
    have h0 := hle 0
    have h1 := hle 1
    rw [γ.source] at h0
    rw [γ.target] at h1
    exact (eq_of_le_cusp T (h.neBot_comap_nhds hPb x) ha h0).trans
      (eq_of_le_cusp T (h.neBot_comap_nhds hPb y) h1 hb)

/-- **Every cusp has boundary points.** -/
theorem exists_comap_nhds_le_cusp (T : FareySet.IdealTriangulation G p cusp ι)
    (h : IsBorderedCover (G := G) p q j) (hP : IsClosed P) (hPb : P ⊆ (𝓡∂ 2).boundary W) (c : C) :
    ∃ x, q x ∈ P ∧ comap j (𝓝 x) ≤ cusp c := by
  have := h.locallyPathConnectedSpace
  have hqc : Continuous q := h.isQuotientCoveringMap.isCoveringMap.continuous
  obtain ⟨N, F, M, hN, hPN, hFP, hF1, hM0, hM⟩ := h.exists_lift_collapse hP hPb
  obtain ⟨B, hB, hBj⟩ := exists_mem_cusp_joinedIn T h hN hPN c
  have hnear : ∀ N', IsOpen N' → P ⊆ N' → ∀ᶠ e in cusp c, q (j e) ∈ N' := fun N' hN' hPN' =>
    (eventually_proj_mem T hN' hPN' c).mono fun e he => by rwa [h.proj_eq]
  obtain ⟨e₀, he₀, he₀N⟩ := (T.cusp_neBot c).nonempty_of_mem (inter_mem hB (hnear N hN hPN))
  set x := M (1, j e₀) with hx
  have hxP : q x ∈ P := by
    rw [hx, hM]
    exact hF1 _ he₀N
  -- the neighbourhoods of the part of the cover over `P` that contains `x`
  let L := (𝓝ˢ P).lift' fun N' => connectedComponentIn (q ⁻¹' N') x
  have hmono : Monotone fun N' => connectedComponentIn (q ⁻¹' N') x := fun N₁ N₂ h =>
    connectedComponentIn_mono _ (preimage_mono h)
  have hxL : 𝓝 x ≤ L := by
    refine le_lift'.2 fun N' hN' => ?_
    obtain ⟨U, hU, hPU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN'
    exact mem_of_superset ((hU.preimage hqc).connectedComponentIn.mem_nhds
      (mem_connectedComponentIn (hPU hxP))) (hmono hUN)
  obtain ⟨c', hc'⟩ : ∃ c', comap j L ≤ cusp c' := by
    refine h.exists_le_cusp T hPb ?_ (fun A hA => ?_) fun N' hN' hPN' =>
      mem_of_superset (mem_lift' (hN'.mem_nhdsSet.2 hPN')) (connectedComponentIn_subset _ _)
    · exact (pure_neBot (a := x)).mono
        (le_inf ((pure_le_nhds x).trans hxL) (le_principal_iff.2 hxP))
    · obtain ⟨N', hN', hNA⟩ := (mem_lift'_sets hmono).1 hA
      obtain ⟨U, hU, hPU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN'
      exact ⟨connectedComponentIn (q ⁻¹' U) x, mem_lift' (hU.mem_nhdsSet.2 hPU),
        (hmono hUN).trans hNA, (hU.preimage hqc).connectedComponentIn,
        isPreconnected_connectedComponentIn⟩
  have hcL : cusp c ≤ comap j L := by
    rw [← map_le_iff_le_comap]
    refine le_lift'.2 fun N' hN' => ?_
    obtain ⟨U, hU, hPU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN'
    -- the tracks of the points near `P` stay near `P`
    obtain ⟨O₁, O₂, -, hO₂, h1, hPO, hO⟩ := generalized_tube_lemma isCompact_univ hP.isCompact
      (hU.preimage F.continuous) fun z hz => hPU (hFP z.1 z.2 hz.2)
    rw [mem_map]
    filter_upwards [hB, hnear O₂ hO₂ hPO, hnear N hN hPN] with e heB heO heN
    refine hmono hUN ?_
    have hj : JoinedIn (q ⁻¹' P) x (M (1, j e)) :=
      joinedIn_collapse hF1 hM (hBj _ ⟨subset_closure (mem_image_of_mem j he₀), he₀N⟩ _
        ⟨subset_closure (mem_image_of_mem j heB), heN⟩)
    have ht : JoinedIn (q ⁻¹' U) (M (1, j e)) (j e) := by
      refine JoinedIn.symm ⟨⟨⟨fun t => M (t, j e), by fun_prop⟩, hM0 _, rfl⟩, fun t => ?_⟩
      show q (M (t, j e)) ∈ U
      rw [hM]
      exact hO (show (t, q (j e)) ∈ O₁ ×ˢ O₂ from ⟨h1 (mem_univ t), heO⟩)
    obtain ⟨γ, hγ⟩ := (hj.mono (preimage_mono hPU)).trans ht
    exact (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
      (range_subset_iff.2 hγ) ⟨1, γ.target⟩
  obtain rfl := eq_of_le_cusp T (T.cusp_neBot c) le_rfl (hcL.trans hc')
  exact ⟨x, hxP, (comap_mono hxL).trans hc'⟩

end IsBorderedCover

end StatementNotions.OpenModuli

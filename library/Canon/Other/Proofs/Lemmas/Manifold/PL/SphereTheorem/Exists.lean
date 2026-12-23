import Canon.Other.Proofs.Lemmas.Manifold.PL.CellUnion
import Canon.Other.Proofs.Lemmas.Manifold.PL.CoordinateCharts
import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscImage
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopInterior
import Canon.Other.Proofs.Lemmas.Manifold.PL.Neighbourhood
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.Setting

/-!
# Covered polyhedra exist

A compact set in the interior of a piecewise-linear 3-manifold lies in the interior of a
triangulated 3-manifold around it. Outside that there are finitely many components near the range
of a given covering; adding those which are compact and free of the boundary gives a covered
polyhedron.
-/

open Set Topology Geometry
open scoped Manifold

namespace Canon.SphereTheorem

/-- Let a closed set `Y` have only finitely many connected sets outside its open part `U`. The
components outside `U` which lie in a connected clopen set `R`, are compact and avoid a given set
`B` make up a compact set whose union with `U` is open. -/
theorem exists_filling {T : Type*} [TopologicalSpace T] [LocallyConnectedSpace T]
    {R Y U B : Set T} (hR : IsClopen R) (hRc : IsPreconnected R) (hY : IsClosed Y) (hU : IsOpen U)
    (hUY : U ⊆ Y) (hne : (R ∩ U).Nonempty) {ι : Type*} [Finite ι] {A : ι → Set T}
    (hA : ∀ i, IsPreconnected (A i)) (hAU : ∀ i, A i ⊆ Uᶜ) (hcov : Y \ U ⊆ ⋃ i, A i) :
    ∃ Z, IsCompact Z ∧ Z ⊆ R \ U ∧ Disjoint Z B ∧ IsOpen (U ∪ Z) ∧
      (∀ S, IsPreconnected S → S ⊆ Uᶜ → (S ∩ Z).Nonempty → S ⊆ Z) ∧
      ∀ x ∈ (U ∪ Z)ᶜ, x ∈ R → IsCompact (connectedComponentIn (U ∪ Z)ᶜ x) →
        (connectedComponentIn (U ∪ Z)ᶜ x ∩ B).Nonempty := by
  classical
  let W : T → Set T := connectedComponentIn Uᶜ
  let F : Set (Set T) := W '' (R \ U)
  have hWR : ∀ x ∈ R \ U, W x ⊆ R := fun x hx ↦
    isPreconnected_connectedComponentIn.subset_isClopen hR
      ⟨x, mem_connectedComponentIn hx.2, hx.1⟩
  have hWcl : ∀ x ∈ R \ U, IsClosed (W x) := fun x hx ↦
    isClosed_of_closure_subset <|
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx.2))
        (closure_minimal (connectedComponentIn_subset _ _) hU.isClosed_compl)
  have hmeet : ∀ x ∈ R \ U, ∃ i, (W x ∩ A i).Nonempty := by
    intro x hx
    by_contra! hno
    have hWY : W x ⊆ Yᶜ := fun y hy hyY ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov ⟨hyY, connectedComponentIn_subset _ _ hy⟩)
      exact (hno i).subset (⟨hy, hi⟩ : y ∈ W x ∩ A i)
    have hopen : IsOpen (W x) := isOpen_iff_mem_nhds.2 fun y hy ↦ by
      refine Filter.mem_of_superset (hY.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn (hWY hy))) ?_
      simp only [W, connectedComponentIn_eq hy]
      exact connectedComponentIn_mono _ (compl_subset_compl.2 hUY)
    obtain ⟨z, hzR, hzU⟩ := hne
    exact connectedComponentIn_subset _ _ (hRc.subset_isClopen ⟨hWcl x hx, hopen⟩
      ⟨x, hx.1, mem_connectedComponentIn hx.2⟩ hzR) hzU
  have hF : F.Finite := by
    refine ((Set.finite_range fun j : {j // (A j).Nonempty} ↦ W j.2.some).subset ?_)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, y, hyW, hyA⟩ := hmeet x hx
    refine ⟨⟨i, y, hyA⟩, ?_⟩
    have hs : Set.Nonempty.some (⟨y, hyA⟩ : (A i).Nonempty) ∈ W y :=
      (hA _).subset_connectedComponentIn hyA (hAU _) (Set.Nonempty.some_mem _)
    exact (connectedComponentIn_eq hs).symm.trans (connectedComponentIn_eq hyW).symm
  let G : Set (Set T) := {V ∈ F | IsCompact V ∧ Disjoint V B}
  have hsat : ∀ S, IsPreconnected S → S ⊆ Uᶜ → (S ∩ ⋃₀ G).Nonempty → S ⊆ ⋃₀ G := by
    rintro S hS hSU ⟨z, hzS, V, hV, hzV⟩
    refine (hS.subset_connectedComponentIn hzS hSU).trans ?_
    obtain ⟨x, -, rfl⟩ := hV.1
    rw [← connectedComponentIn_eq hzV]
    exact subset_sUnion_of_mem hV
  refine ⟨⋃₀ G, (hF.subset (sep_subset _ _)).isCompact_sUnion fun V hV ↦ hV.2.1, ?_,
    disjoint_sUnion_left.2 fun V hV ↦ hV.2.2, ?_, hsat, ?_⟩
  · rintro z ⟨_, ⟨⟨x, hx, rfl⟩, -⟩, hz⟩
    exact ⟨hWR x hx hz, connectedComponentIn_subset _ _ hz⟩
  · rw [← isClosed_compl_iff]
    have : (U ∪ ⋃₀ G)ᶜ = Uᶜ ∩ Rᶜ ∪ ⋃₀ (F \ G) := by
      ext z
      constructor
      · intro hz
        rw [compl_union] at hz
        by_cases hzR : z ∈ R
        · exact .inr ⟨W z, ⟨mem_image_of_mem W ⟨hzR, hz.1⟩, fun h ↦ hz.2
            ⟨W z, h, mem_connectedComponentIn hz.1⟩⟩, mem_connectedComponentIn hz.1⟩
        · exact .inl ⟨hz.1, hzR⟩
      · rw [compl_union]
        rintro (⟨hzU, hzR⟩ | ⟨_, ⟨⟨x, hx, rfl⟩, hG⟩, hz⟩)
        · refine ⟨hzU, ?_⟩
          rintro ⟨_, ⟨⟨x, hx, rfl⟩, -⟩, hz⟩
          exact hzR (hWR x hx hz)
        · refine ⟨connectedComponentIn_subset _ _ hz, ?_⟩
          rintro ⟨_, hV, hzV⟩
          obtain ⟨x', -, rfl⟩ := hV.1
          have he : W x = W x' :=
            (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hzV).symm
          exact hG (he ▸ hV)
    rw [this]
    refine (hU.isClosed_compl.inter hR.2.isClosed_compl).union ?_
    rw [sUnion_eq_biUnion]
    refine (hF.subset sdiff_subset).isClosed_biUnion ?_
    rintro _ ⟨⟨x, hx, rfl⟩, -⟩
    exact hWcl x hx
  · intro x hx hxR hc
    rw [compl_union] at hx
    have hsub : W x ⊆ (U ∪ ⋃₀ G)ᶜ := by
      rw [compl_union]
      refine fun y hy ↦ ⟨connectedComponentIn_subset _ _ hy, fun hyZ ↦ hx.2 ?_⟩
      exact hsat _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        ⟨y, hy, hyZ⟩ (mem_connectedComponentIn hx.1)
    have he : connectedComponentIn (U ∪ ⋃₀ G)ᶜ x = W x :=
      (connectedComponentIn_mono x (compl_subset_compl.2 subset_union_left)).antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx.1) hsub)
    rw [he] at hc ⊢
    by_contra hB
    exact hx.2 ⟨W x, ⟨mem_image_of_mem W ⟨hxR, hx.1⟩, hc,
      disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hB)⟩,
      mem_connectedComponentIn hx.1⟩

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- A continuous map carrying an open face into a closed set carries the closed face there. -/
theorem image_convexHull_subset {T : Type*} [TopologicalSpace T] {f : E → T}
    (hf : ContinuousOn f K.space) {u : Finset E} (hu : u ∈ K.faces) {F : Set T} (hF : IsClosed F)
    (h : f '' openFace u ⊆ F) : f '' convexHull ℝ (u : Set E) ⊆ F := by
  rintro _ ⟨y, hy, rfl⟩
  refine closure_minimal h hF (((hf y (K.convexHull_subset_space hu hy)).mono
    (openFace_subset_space hu)).mem_closure_image (mem_closure_iff.2 fun G hG hyG ↦ ?_))
  obtain ⟨w, hw, hwG⟩ := exists_mem_openFace_inter hy hG hyG
  exact ⟨w, hwG, hw⟩

/-- A chart of a set is one of any set with the same part in its domain. -/
theorem isPLChartOn_congr {n : ℕ} [NeZero n] {X X' U : Set E} {f : E → Fin n → ℝ}
    (hf : IsPLChartOn n X U f) (h : X ∩ U = X' ∩ U) : IsPLChartOn n X' U f :=
  ⟨hf.isOpen, h ▸ hf.isPiecewiseAffineOn, h ▸ hf.isEmbedding, h ▸ hf.exists_isOpen⟩

end Complex

variable {M X : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The boundary of a 3-manifold is closed. -/
theorem isClosed_boundary : IsClosed ((𝓡∂ 3).boundary M) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_)
  have h0 : extChartAt (𝓡∂ 3) z z 0 ≠ 0 := fun h ↦
    hz ((mem_boundary_iff_extChartAt_zero (mem_chart_source _ z)).2 h)
  filter_upwards [(chartAt (EuclideanHalfSpace 3) z).open_source.mem_nhds (mem_chart_source _ z),
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.comp
      (continuousAt_extChartAt (I := 𝓡∂ 3) z)).eventually_ne h0] with y hy hy0 hb
  exact hy0 ((mem_boundary_iff_extChartAt_zero hy).1 hb)

variable [IsPLManifold (𝓡∂ 3) M]

/-- A compact set in an open set off the boundary lies, in some coordinates, over the interior of a
finite complex which is a manifold carried into the open set. -/
theorem exists_polyhedral_neighbourhood [Nonempty M] {C V : Set M} (hC : IsCompact C)
    (hV : IsOpen V) (hCV : C ⊆ V) (hVb : Disjoint V ((𝓡∂ 3).boundary M)) :
    ∃ (κ : Type) (_ : Fintype κ) (Φ : M → κ → ℝ) (N : Set M)
      (P : Set (Finset ((κ → ℝ) →ᴬ[ℝ] ℝ))) (K : SimplicialComplex ℝ (κ → ℝ)),
      IsPLCoordinatesOn Φ N P ∧ K.faces.Finite ∧ IsPLManifoldSet 3 K.space ∧
      K.space ⊆ Φ '' N ∧ Function.invFunOn Φ N '' K.space ⊆ V ∧
      IsOpen (Function.invFunOn Φ N '' (K.space \ plBoundary 3 K.space)) ∧
      C ⊆ Function.invFunOn Φ N '' (K.space \ plBoundary 3 K.space) := by
  classical
  obtain ⟨κ, hκ, Φ, N, P, h, hCN⟩ := exists_isPLCoordinatesOn hC
  have hψ : LeftInvOn (Function.invFunOn Φ N) Φ N := h.injOn.leftInvOn_invFunOn
  let D : Set M := interior N ∩ V
  have hD : IsOpen D := isOpen_interior.inter hV
  have hDN : D ⊆ N := fun z hz ↦ interior_subset hz.1
  obtain ⟨G, hG, hGeq⟩ := continuousOn_iff'.1 h.continuousOn_invFunOn D hD
  have hGD : ∀ z ∈ N, (Φ z ∈ G ↔ z ∈ D) := fun z hz ↦ by
    refine ⟨fun hzG ↦ ?_, fun hzD ↦ (hGeq.subset ⟨?_, mem_image_of_mem Φ hz⟩).1⟩
    · have := (hGeq.superset ⟨hzG, mem_image_of_mem Φ hz⟩).1
      rwa [mem_preimage, hψ hz] at this
    · rwa [mem_preimage, hψ hz]
  have hCD : C ⊆ D := subset_inter hCN hCV
  obtain ⟨K₀, S, hK₀, hspace, hone, hhalf⟩ := exists_vertexMap_indicator h.finite
    (h.image_eq ▸ h.isCompact.image h.continuous) (hC.image h.continuous)
    (h.image_eq ▸ image_mono (hCD.trans hDN)) hG
    (image_subset_iff.2 fun z hz ↦ (hGD z (hDN (hCD hz))).2 (hCD hz))
  rw [← h.image_eq] at hspace
  set l := vertexMap K₀ (S.indicator fun _ ↦ (1 : ℝ))
  have hP : ∀ t ∈ K₀.faces, ∀ v ∈ t, S.indicator (fun _ ↦ (1 : ℝ)) v ≠ 1 / 2 := fun t _ v _ ↦ by
    by_cases hv : v ∈ S <;> simp [hv]
  have hlow : ∀ y ∈ K₀.space, 1 / 2 ≤ l y → ∃ z ∈ D, Φ z = y := fun y hy hly ↦ by
    obtain ⟨z, hz, rfl⟩ := hspace.subset hy
    exact ⟨z, (hGD z hz).1 (hhalf _ hy hly), rfl⟩
  have hcharts : ∀ y ∈ K₀.space, 1 / 2 ≤ l y →
      ∃ U f, IsPLChartOn 3 K₀.space U f ∧ y ∈ U := by
    intro y hy hly
    obtain ⟨z, hz, rfl⟩ := hlow y hy hly
    obtain ⟨U, f, hf, hzU, -, -⟩ := h.exists_chart hz.1
    exact ⟨U, f, hspace.symm ▸ hf, hzU⟩
  obtain ⟨hX, hXb⟩ := isPLManifoldSet_superlevel hK₀ hP hcharts
  obtain ⟨K, hK, hKspace, -, -⟩ :=
    exists_triangulation_superlevel hK₀ (S.indicator fun _ ↦ (1 : ℝ)) (1 / 2) (S := ∅) finite_empty
  have hint : K.space \ plBoundary 3 K.space = {y ∈ K₀.space | 1 / 2 < l y} := by
    rw [hKspace, hXb]
    ext y
    constructor
    · rintro ⟨⟨hy, hly⟩, hnot⟩
      exact ⟨hy, hly.lt_of_ne fun e ↦ hnot (.inl ⟨hy, e.symm⟩)⟩
    · rintro ⟨hy, hly⟩
      refine ⟨⟨hy, hly.le⟩, ?_⟩
      rintro (⟨-, e⟩ | ⟨hb, -⟩)
      · exact hly.ne' e
      obtain ⟨z, hz, rfl⟩ := hlow y hy hly.le
      obtain ⟨U, f, hf, hzU, -, hf0⟩ := h.exists_chart hz.1
      rw [← hspace] at hf
      exact disjoint_left.1 hVb hz.2 (hf0.1 ((hf.mem_plBoundary_iff ⟨hy, hzU⟩).1 hb))
  obtain ⟨O, hO, hOeq⟩ := continuousOn_iff'.1
    (isPiecewiseAffineOn_vertexMap hK₀ (S.indicator fun _ ↦ (1 : ℝ))).1 (Ioi (1 / 2)) isOpen_Ioi
  refine ⟨κ, hκ, Φ, N, P, K, h, hK, hKspace ▸ hX,
    fun y hy ↦ hspace.subset (hKspace.subset hy).1, ?_, ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hlow y (hKspace.subset hy).1 (hKspace.subset hy).2
    rw [hψ (hDN hz)]
    exact hz.2
  · rw [hint]
    have : Function.invFunOn Φ N '' {y ∈ K₀.space | 1 / 2 < l y} = D ∩ Φ ⁻¹' O := by
      ext z
      constructor
      · rintro ⟨y, ⟨hy, hly⟩, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hlow y hy hly.le
        rw [hψ (hDN hz)]
        exact ⟨hz, (hOeq.subset ⟨hly, hy⟩).1⟩
      · rintro ⟨hz, hzO⟩
        have hy : Φ z ∈ K₀.space := hspace.superset (mem_image_of_mem Φ (hDN hz))
        exact ⟨Φ z, ⟨hy, (hOeq.superset ⟨hzO, hy⟩).1⟩, hψ (hDN hz)⟩
    rw [this]
    exact hD.inter (hO.preimage h.continuous)
  · rw [hint]
    refine ⟨Φ z, ⟨hspace.superset (mem_image_of_mem Φ (hDN (hCD hz))), ?_⟩, hψ (hDN (hCD hz))⟩
    show (1 / 2 : ℝ) < l (Φ z)
    rw [hone _ (mem_image_of_mem Φ hz)]
    norm_num

variable [TopologicalSpace X] [PathConnectedSpace X]

/-- A compact set in the interior of a 3-manifold and over a covering lies in the interior of a
covered polyhedron, the simplices that meet it keeping off the boundary of the polyhedron. -/
theorem exists_isCoveredPolyhedron {p : X → M} (hp : IsCoveringMap p) {C : Set M}
    (hC : IsCompact C) (hne : C.Nonempty) (hCp : C ⊆ range p)
    (hCi : Disjoint C ((𝓡∂ 3).boundary M)) :
    ∃ (κ : Type) (_ : Fintype κ) (K K₂ : SimplicialComplex ℝ (κ → ℝ)) (ρ : (κ → ℝ) → M)
      (coord : M → κ → ℝ), IsCoveredPolyhedron p K K₂ ρ coord ∧
        C ⊆ ρ '' (K.space \ plBoundary 3 K.space) ∧
        ∀ s ∈ K.faces, (ρ '' convexHull ℝ (s : Set (κ → ℝ)) ∩ C).Nonempty →
          Disjoint (convexHull ℝ (s : Set (κ → ℝ))) (plBoundary 3 K.space) := by
  classical
  have : Nonempty M := ⟨hne.some⟩
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (H := EuclideanHalfSpace 3) (M := M)
  have hrange : IsClopen (range p) := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz ↦ ?_), hp.isOpenMap.isOpen_range⟩
    obtain ⟨-, V, hzV, hV, -, H, hH⟩ := hp z
    refine Filter.mem_of_superset (hV.mem_nhds hzV) ?_
    rintro _ hw ⟨x, rfl⟩
    refine hz ⟨H.symm (⟨z, hzV⟩, (H ⟨x, hw⟩).2), ?_⟩
    rw [← hH, H.apply_symm_apply]
  obtain ⟨ι, hι, Φ, N, P, L, h, hL, hLm, hLN, hLV, hU, hCU⟩ :=
    exists_polyhedral_neighbourhood hC (hrange.2.sdiff isClosed_boundary)
      (fun z hz ↦ ⟨hCp hz, disjoint_left.1 hCi hz⟩) disjoint_sdiff_left
  set ψ := Function.invFunOn Φ N
  set U := ψ '' (L.space \ plBoundary 3 L.space)
  set Y₁ := ψ '' L.space
  have hψN : MapsTo ψ L.space N := fun y hy ↦ Function.invFunOn_mem (hLN hy)
  have hψi : InjOn ψ L.space := fun y hy z hz e ↦ by
    rw [← Function.invFunOn_eq (hLN hy), ← Function.invFunOn_eq (hLN hz)]
    exact congrArg Φ e
  have hLc : IsCompact L.space := hL.isCompact_biUnion fun s _ ↦
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hψc : ContinuousOn ψ L.space := h.continuousOn_invFunOn.mono hLN
  have hY₁ : IsCompact Y₁ := hLc.image_of_continuousOn hψc
  have hUY : U ⊆ Y₁ := image_mono sdiff_subset
  -- the rim lies in finitely many connected sets outside the interior
  let T : Set (Finset (ι → ℝ)) :=
    {t ∈ L.faces | convexHull ℝ (t : Set (ι → ℝ)) ⊆ plBoundary 3 L.space}
  have : Finite T := (hL.subset (sep_subset _ _)).to_subtype
  obtain ⟨Z, hZ, hZU, hZb, hUZ, hsat, hcomp⟩ :=
    exists_filling (B := (𝓡∂ 3).boundary M) hrange (isPreconnected_range hp.continuous)
      hY₁.isClosed hU hUY (hne.mono fun z hz ↦ ⟨hCp hz, hCU hz⟩)
      (A := fun t : T ↦ ψ '' convexHull ℝ ((t : Finset (ι → ℝ)) : Set (ι → ℝ)))
      (fun t ↦ (convex_convexHull ℝ _).isPreconnected.image _
        (hψc.mono fun y hy ↦ (t.2.2 hy).1))
      (fun t ↦ by
        rintro _ ⟨y, hy, rfl⟩ ⟨w, hw, e⟩
        exact hw.2 (hψi hw.1 (t.2.2 hy).1 e ▸ t.2.2 hy))
      (by
        rintro _ ⟨⟨y, hy, rfl⟩, hyU⟩
        have hyb : y ∈ plBoundary 3 L.space := by_contra fun hb ↦ hyU ⟨y, ⟨hy, hb⟩, rfl⟩
        obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 ((biUnion_faces_plBoundary hL hLm).superset hyb)
        exact mem_iUnion.2 ⟨⟨t, ht⟩, mem_image_of_mem ψ hyt⟩)
  set Y := Y₁ ∪ Z
  have hYb : Disjoint Y ((𝓡∂ 3).boundary M) :=
    (disjoint_sdiff_left.mono_left hLV).union_left hZb
  have hYp : Y ⊆ range p := union_subset (hLV.trans sdiff_subset) (hZU.trans sdiff_subset)
  have hint : U ∪ Z ⊆ Y := union_subset_union_left _ hUY
  -- coordinates near the filled set, triangulated with the first polyhedron as a subcomplex
  obtain ⟨κ, hκ, Φ', N', P', h', hYN⟩ := exists_isPLCoordinatesOn (hY₁.union hZ)
  set ρ := Function.invFunOn Φ' N'
  have hρ : LeftInvOn ρ Φ' N' := h'.injOn.leftInvOn_invFunOn
  have hYN' : Y ⊆ N' := fun z hz ↦ interior_subset (hYN hz)
  have hPA : IsPiecewiseAffineOn (Φ' ∘ ψ) L.space :=
    h'.isPiecewiseAffineOn_comp (h.isPLMapOn_invFunOn hLc.isClosed
      (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (ι → ℝ)) _) hLN)
  have hinj : InjOn (Φ' ∘ ψ) L.space := fun y hy z hz e ↦
    hψi hy hz (h'.injOn (hYN' (.inl (mem_image_of_mem ψ hy)))
      (hYN' (.inl (mem_image_of_mem ψ hz))) e)
  obtain ⟨L', g, hL', hL's, hg, hgl⟩ := exists_inverse_of_injOn hL hPA hinj
  obtain ⟨hL'm, hL'b⟩ := isPLManifoldSet_image hLm hPA hg hgl
  rw [← hL's] at hL'm hL'b
  rw [image_comp] at hL's hL'b
  let A₀ : Finset ((κ → ℝ) →ᴬ[ℝ] ℝ) := h'.finite.toFinset.biUnion id
  have hA₀ : IsSignClosed A₀ (⋃ Q ∈ P', halfSpaceInter Q) :=
    IsSignClosed.biUnion fun Q hQ ↦ isSignClosed_halfSpaceInter fun ℓ hℓ ↦
      Finset.mem_biUnion.2 ⟨Q, h'.finite.mem_toFinset.2 hQ, hℓ⟩
  have hNc : IsCompact (Φ' '' N') := h'.isCompact.image h'.continuous
  -- the mesh is less than the distance from the compact set to the new boundary
  have hrim : IsCompact (Φ' '' (Y \ (U ∪ Z))) :=
    ((hY₁.union hZ).diff hUZ).image h'.continuous
  have hdis : Disjoint (Φ' '' C) (Φ' '' (Y \ (U ∪ Z))) := by
    rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    exact hb.2 (.inl (h'.injOn (hYN' hb.1) (hYN' (hint (.inl (hCU ha)))) e ▸ hCU ha))
  obtain ⟨δ, hδ, hδC⟩ := hdis.exists_thickenings (hC.image h'.continuous) hrim.isClosed
  obtain ⟨A₁, hA₁⟩ := exists_dist_le_of_isSignFace hNc.isBounded (show 0 < δ / 3 by positivity)
  obtain ⟨A₂, hA₂⟩ := exists_isSignClosed_convexHull hL'
  let K₂ := signComplex (A₀ ∪ A₁ ∪ A₂) (Φ' '' N')
  have hK₂ : K₂.faces.Finite := finite_faces_signComplex _ _
  have hK₂s : K₂.space = Φ' '' N' := IsSignClosed.space_signComplex (h'.image_eq ▸
    hA₀.mono (Finset.subset_union_left.trans Finset.subset_union_left)) hNc.isBounded
  have hmesh : ∀ u ∈ K₂.faces, ∀ x ∈ convexHull ℝ (u : Set (κ → ℝ)),
      ∀ y ∈ convexHull ℝ (u : Set (κ → ℝ)), dist x y ≤ 2 * (δ / 3) := fun u hu x hx y hy ↦
    dist_le_of_mem_signComplex (fun a ha z hz ↦
      hA₁ a ha z (hz.anti (Finset.subset_union_right.trans Finset.subset_union_left))) hu hx hy
  have hfull : ∀ T ⊆ L'.faces, ∀ u ∈ K₂.faces,
      (openFace u ∩ ⋃ t ∈ T, convexHull ℝ (t : Set (κ → ℝ))).Nonempty →
      convexHull ℝ (u : Set (κ → ℝ)) ⊆ ⋃ t ∈ T, convexHull ℝ (t : Set (κ → ℝ)) := fun T hT u hu ↦
    convexHull_subset_of_openFace_inter
      (IsSignClosed.biUnion fun t ht ↦ (hA₂ t (hT ht)).mono Finset.subset_union_right) hu
  have hρN : ∀ y ∈ K₂.space, ρ y ∈ N' ∧ Φ' (ρ y) = y := fun y hy ↦
    ⟨Function.invFunOn_mem (hK₂s.subset hy), Function.invFunOn_eq (hK₂s.subset hy)⟩
  have hρc : ContinuousOn ρ K₂.space := hK₂s ▸ h'.continuousOn_invFunOn
  have hmemL : ∀ y ∈ K₂.space, ρ y ∈ Y₁ ↔ y ∈ L'.space := fun y hy ↦ by
    rw [hL's]
    refine ⟨fun hm ↦ ⟨ρ y, hm, (hρN y hy).2⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rwa [hρ (hYN' (.inl hz))]
  -- each face is in the filled set, or in the part outside, as soon as its open face meets it
  have hcell : ∀ u ∈ K₂.faces, ∀ y ∈ openFace u,
      (ρ y ∈ Y → ρ '' convexHull ℝ (u : Set (κ → ℝ)) ⊆ Y) ∧
      (ρ y ∈ (U ∪ Z)ᶜ → ρ '' convexHull ℝ (u : Set (κ → ℝ)) ⊆ (U ∪ Z)ᶜ) := by
    intro u hu y hy
    have hy₂ := openFace_subset_space hu hy
    have hconn : IsPreconnected (ρ '' openFace u) :=
      (convex_openFace u).isPreconnected.image _ (hρc.mono (openFace_subset_space hu))
    by_cases hyL : y ∈ L'.space
    · have hL'u := hfull L'.faces subset_rfl u hu ⟨y, hy, hyL⟩
      have huY : ρ '' convexHull ℝ (u : Set (κ → ℝ)) ⊆ Y₁ := by
        rintro _ ⟨w, hw, rfl⟩
        exact (hmemL w (K₂.convexHull_subset_space hu hw)).2 (hL'u hw)
      refine ⟨fun _ ↦ huY.trans subset_union_left, fun hyO ↦ ?_⟩
      have hTb := biUnion_faces_plBoundary hL' hL'm
      have hyb : y ∈ plBoundary 3 L'.space := by
        obtain ⟨w, hw, he⟩ := hL's.subset hyL
        obtain ⟨a, ha, rfl⟩ := hw
        rw [hL'b, ← he]
        refine mem_image_of_mem _ (mem_image_of_mem ψ (by_contra fun hb ↦ ?_))
        exact hyO (.inl ⟨a, ⟨ha, hb⟩, by rw [← he, hρ (hYN' (.inl (mem_image_of_mem ψ ha)))]⟩)
      have hub := hTb ▸ hfull _ (sep_subset _ _) u hu ⟨y, hy, hTb.symm ▸ hyb⟩
      have hout : ρ '' convexHull ℝ (u : Set (κ → ℝ)) ⊆ Uᶜ := by
        rintro _ ⟨w, hw, rfl⟩ ⟨a, ha, e⟩
        obtain ⟨_, ⟨b, hb, rfl⟩, rfl⟩ := hL'b.subset (hub hw)
        rw [hρ (hYN' (.inl (mem_image_of_mem ψ hb.1)))] at e
        exact ha.2 (hψi ha.1 hb.1 e ▸ hb)
      rw [compl_union]
      refine subset_inter hout fun z hz hzZ ↦ hyO (.inr ?_)
      exact hsat _ ((convex_convexHull ℝ _).isPreconnected.image _
        (hρc.mono (K₂.convexHull_subset_space hu))) hout ⟨z, hz, hzZ⟩
        (mem_image_of_mem ρ (openFace_subset_convexHull u hy))
    · have hout : ρ '' openFace u ⊆ Uᶜ := by
        rintro _ ⟨w, hw, rfl⟩ hwU
        exact hyL (hfull L'.faces subset_rfl u hu
          ⟨w, hw, (hmemL w (openFace_subset_space hu hw)).1 (hUY hwU)⟩
          (openFace_subset_convexHull u hy))
      refine ⟨fun hyY ↦ (image_convexHull_subset hρc hu hZ.isClosed ?_).trans subset_union_right,
        fun hyO ↦ image_convexHull_subset hρc hu hUZ.isClosed_compl ?_⟩
      · exact hsat _ hconn hout ⟨ρ y, mem_image_of_mem ρ hy,
          hyY.resolve_left fun hm ↦ hyL ((hmemL y hy₂).1 hm)⟩
      · rw [compl_union]
        refine subset_inter hout fun z hz hzZ ↦ hyO (.inr ?_)
        exact hsat _ hconn hout ⟨z, hz, hzZ⟩ (mem_image_of_mem ρ hy)
  let K : SimplicialComplex ℝ (κ → ℝ) :=
    { faces := {u ∈ K₂.faces | ρ '' convexHull ℝ (u : Set (κ → ℝ)) ⊆ Y}
      isRelLowerSet_faces := fun u hu ↦ ⟨K₂.nonempty_of_mem_faces hu.1, fun v hvu hv ↦
        ⟨K₂.down_closed hu.1 hvu hv,
          (image_mono (convexHull_mono (Finset.coe_subset.2 hvu))).trans hu.2⟩⟩
      indep := fun hu ↦ K₂.indep hu.1
      inter_subset_convexHull := fun hu hv ↦ K₂.inter_subset_convexHull hu.1 hv.1 }
  have hKs : K.space = Φ' '' Y := by
    refine subset_antisymm (fun y hy ↦ ?_) ?_
    · obtain ⟨u, hu, hyu⟩ := SimplicialComplex.mem_space_iff.1 hy
      exact ⟨ρ y, hu.2 (mem_image_of_mem ρ hyu),
        (hρN y (K₂.convexHull_subset_space hu.1 hyu)).2⟩
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, hu, hzu⟩ :=
        exists_face_mem_openFace K₂ (hK₂s.superset (mem_image_of_mem Φ' (hYN' hz)))
      exact SimplicialComplex.mem_space_iff.2 ⟨u, ⟨hu, (hcell u hu _ hzu).1 (by
        rwa [hρ (hYN' hz)])⟩, openFace_subset_convexHull u hzu⟩
  -- the filled set is a manifold with the same interior
  have hchart : ∀ z ∈ Y, ∃ V f, IsPLChartOn 3 K.space V f ∧ Φ' z ∈ V ∧
      (f (Φ' z) 0 = 0 ↔ z ∉ U ∪ Z) := by
    intro z hz
    have restrict : ∀ {X' : Set (κ → ℝ)} {V : Set (κ → ℝ)} {f : (κ → ℝ) → Fin 3 → ℝ} {O : Set M},
        IsPLChartOn 3 X' V f → X' ⊆ Φ' '' N' → IsOpen O → z ∈ O →
        (∀ a ∈ N', a ∈ O → (Φ' a ∈ X' ↔ a ∈ Y)) → Φ' z ∈ V →
        ∃ V', IsPLChartOn 3 K.space V' f ∧ Φ' z ∈ V' := by
      intro X' V f O hf hX' hO hzO hiff hzV
      obtain ⟨G, hG, hGeq⟩ := continuousOn_iff'.1 hρc O hO
      have hzG : Φ' z ∈ G := (hGeq.subset
        ⟨show ρ (Φ' z) ∈ O by rwa [hρ (hYN' hz)],
          hK₂s.superset (mem_image_of_mem Φ' (hYN' hz))⟩).1
      have hmem : ∀ a ∈ N', Φ' a ∈ G → a ∈ O := fun a ha haG ↦ by
        have := (hGeq.superset ⟨haG, hK₂s.superset (mem_image_of_mem Φ' ha)⟩).1
        rwa [mem_preimage, hρ ha] at this
      have he : X' ∩ (V ∩ G) = K.space ∩ (V ∩ G) := by
        rw [hKs]
        ext w
        constructor
        · rintro ⟨hw, hwV⟩
          obtain ⟨a, ha, rfl⟩ := hX' hw
          exact ⟨mem_image_of_mem Φ' ((hiff a ha (hmem a ha hwV.2)).1 hw), hwV⟩
        · rintro ⟨⟨a, ha, rfl⟩, hwV⟩
          exact ⟨(hiff a (hYN' ha) (hmem a (hYN' ha) hwV.2)).2 ha, hwV⟩
      exact ⟨V ∩ G, isPLChartOn_congr (hf.mono (hf.isOpen.inter hG) inter_subset_left) he,
        hzV, hzG⟩
    by_cases hzI : z ∈ U ∪ Z
    · obtain ⟨V, f, hf, hzV, -, hf0⟩ := h'.exists_chart (hYN hz)
      obtain ⟨V', hV', hzV'⟩ := restrict hf subset_rfl hUZ hzI
        (fun a ha haO ↦ iff_of_true (mem_image_of_mem Φ' ha) (hint haO)) hzV
      exact ⟨V', f, hV', hzV', iff_of_false (fun e ↦ disjoint_left.1 hYb hz (hf0.1 e))
        (not_not_intro hzI)⟩
    · have hzY₁ : z ∈ Y₁ := hz.resolve_right fun h ↦ hzI (.inr h)
      have hzb : Φ' z ∈ plBoundary 3 L'.space := by
        obtain ⟨a, ha, rfl⟩ := hzY₁
        rw [hL'b]
        exact mem_image_of_mem _ (mem_image_of_mem ψ
          (by_contra fun hb ↦ hzI (.inl ⟨a, ⟨ha, hb⟩, rfl⟩)))
      obtain ⟨hzL, V, f, hf, hzV, hf0⟩ := hzb
      obtain ⟨V', hV', hzV'⟩ := restrict hf (hL's.subset.trans
        (image_mono fun a ha ↦ hYN' (.inl ha)))
        hZ.isClosed.isOpen_compl (fun h ↦ hzI (.inr h)) (fun a ha haO ↦ by
          rw [hL's, h'.injOn.mem_image_iff (fun b hb ↦ hYN' (.inl hb)) ha]
          exact ⟨.inl, fun hY ↦ hY.resolve_right haO⟩) hzV
      exact ⟨V', f, hV', hzV', iff_of_true hf0 hzI⟩
  have hKm : IsPLManifoldSet 3 K.space := fun y hy ↦ by
    obtain ⟨z, hz, rfl⟩ := hKs.subset hy
    obtain ⟨V, f, hf, hzV, -⟩ := hchart z hz
    exact ⟨V, f, hf, hzV⟩
  have hKint : ρ '' (K.space \ plBoundary 3 K.space) = U ∪ Z := by
    refine subset_antisymm ?_ fun z hz ↦ ?_
    · rintro _ ⟨y, ⟨hy, hyb⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := hKs.subset hy
      obtain ⟨V, f, hf, hzV, hiff⟩ := hchart z hz
      rw [hρ (hYN' hz)]
      exact by_contra fun hn ↦ hyb ((hf.mem_plBoundary_iff ⟨hy, hzV⟩).2 (hiff.2 hn))
    · obtain ⟨V, f, hf, hzV, hiff⟩ := hchart z (hint hz)
      have hzK : Φ' z ∈ K.space := hKs.superset (mem_image_of_mem Φ' (hint hz))
      exact ⟨Φ' z, ⟨hzK, fun hb ↦ hiff.1 ((hf.mem_plBoundary_iff ⟨hzK, hzV⟩).1 hb) hz⟩,
        hρ (hYN' (hint hz))⟩
  refine ⟨κ, hκ, K, K₂, ρ, Φ', ?_, hKint ▸ hCU.trans subset_union_left, ?_⟩
  swap
  · rintro s hs ⟨_, ⟨w, hw, rfl⟩, hwC⟩
    refine disjoint_left.2 fun y hy hyb ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hKs.subset hyb.1
    obtain ⟨V, f, hf, hzV, hiff⟩ := hchart z hz
    have hwz := hmesh s hs.1 _ hy w hw
    refine disjoint_left.1 hδC (Metric.mem_thickening_iff.2 ⟨w, ?_, by linarith⟩)
      (Metric.self_subset_thickening hδ _
        ⟨z, ⟨hz, hiff.1 ((hf.mem_plBoundary_iff ⟨hyb.1, hzV⟩).1 hyb)⟩, rfl⟩)
    exact ⟨ρ w, hwC, (hρN w (K₂.convexHull_subset_space hs.1 hw)).2⟩
  exact
    { isCoveringMap := hp
      finite := hK₂
      subset := fun u hu ↦ hu.1
      manifold := hKm
      isPLMapOn := by
        rw [hK₂s]
        exact h'.isPLMapOn_invFunOn hNc.isClosed
          (isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (κ → ℝ)) _)
          (mapsTo_id _)
      coord_apply := fun y hy ↦ (hρN y hy).2
      continuous_coord := h'.continuous
      nhds := fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := hKs.subset hy
        rw [hρ (hYN' hz)]
        refine Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 (hYN hz)) fun a ha ↦ ?_
        exact ⟨Φ' a, hK₂s.superset (mem_image_of_mem Φ' ha), hρ ha⟩
      isOpen_interior := hKint ▸ hUZ
      image_subset_range := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, rfl⟩ := hKs.subset hy
        rw [hρ (hYN' hz)]
        exact hYp hz
      interior_off_boundary := hKint ▸ hYb.mono_left hint
      exists_outer_face := fun y hy hyO ↦ by
        rw [outside, hKint] at hyO ⊢
        obtain ⟨u, hu, hyu⟩ := exists_face_mem_openFace K₂ hy
        exact ⟨u, hu, openFace_subset_convexHull u hyu, (hcell u hu y hyu).2 hyO⟩
      inter_boundary_nonempty := fun x hx hxp hc ↦ by
        rw [outside, hKint] at hx hc ⊢
        exact hcomp x hx hxp hc }

end Canon.SphereTheorem

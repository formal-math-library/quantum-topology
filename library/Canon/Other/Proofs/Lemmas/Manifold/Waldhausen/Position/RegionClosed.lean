import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceMultiplicity
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Region
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# The region cut off by a piece in a closed manifold

In a closed manifold the loops of the covering of a piece fix the edge of the sheet in the tree of
the first surface, and the piece lies at the end of that edge on its side. So the enclosed set is
off the surface and on that side, and has no second lift of the piece; and each component of the
complement of the connected surface reaches the piece or the far side.

## Main results

* `Canon.PieceEnclosure.off_far_and_missing`
* `Canon.exists_pieceRegion_closed`
-/

noncomputable section

open Set Topology Filter Function MulAction
open scoped unitInterval Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

/-- In a closed manifold cut by a connected π₁-injective surface that is no sphere the enclosed set
of a piece lies off the surface, near it on the side of the piece only, and misses a point over some
point of each component of the complement. -/
theorem PieceEnclosure.off_far_and_missing {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M] {D D' : TwoSidedCut M}
    [ConnectedSpace D.surface] (hM : manifoldInterior 3 M = univ)
    (hS : manifoldInterior 2 D.surface = univ) (hinj : IsPi1Injective D.surface)
    (hsph : IsEmpty (D.surface ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (C : SideCrossing D.surface D'.surface (manifoldBoundary 3 M)) {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ D.surface) {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (D'.surface \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    (V : PieceEnclosure D (pathComponentIn (D'.surface \ D.surface) y₀))
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface) {z₁ : M}
    (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface) :
    (∀ x ∈ V.region, V.proj x ∉ D.surface) ∧
      (∀ q, V.proj q ∈ D.surface → ∀ᶠ x in 𝓝 q, x ∈ V.region →
        ∀ h : V.proj x ∈ range D.collar, 0 < a * (D.coord ⟨V.proj x, h⟩).2) ∧
      ∀ u ∉ D.surface, ∃ b, JoinedIn D.surfaceᶜ u b ∧ b ∉ V.proj '' V.region := by
  classical
  obtain ⟨X, π, G, A, Δ, hπ, _, _, hG, hπG, hGP, hAc, hAS, hKA, -, hApaths, hΔc, hdis, hΔloc, -,
    -⟩ := V
  dsimp only
  set S := D.surface
  set T := D'.surface
  set P := pathComponentIn (T \ S) y₀
  set K := closure P
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have := (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hS).locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isLocalHomeomorph
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  have hlpT := hT.locallyPathConnectedSpace
  have hSc : IsClosed S := D.isCompact.isClosed
  have hTc : IsClosed T := D'.isCompact.isClosed
  have hTSemb : IsOpenEmbedding (inclusion (sdiff_subset : T \ S ⊆ T)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hSc.isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M))
      using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have : LocallyPathConnectedSpace ↥(T \ S) := hTSemb.locallyPathConnectedSpace
  have hPTS : P ⊆ T \ S := pathComponentIn_subset
  have hPK : P ⊆ K := subset_closure
  have hKT : K ⊆ T := hTc.closure_subset_iff.2 fun y hy => (hPTS hy).1
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hSc ⟨hy, hyS⟩
  have hPS : ∀ y ∈ P, y ∉ S := fun y hy => (hPTS hy).2
  have hPpc : IsPathConnected P := isPathConnected_pathComponentIn hy₀
  have hπc := hπ.continuous
  -- the edge of the sheet
  set x₁ := G z₁
  have hx₁ : π x₁ ∈ S := by rw [hπG z₁ hz₁.1]; exact hz₁.2
  have hx₁A : x₁ ∈ A := hKA z₁ hz₁
  set e₀ : Piece (π x₁) S := Piece.of hx₁ (qmk (Path.refl _))
  have hedgeA : ∀ x ∈ A, ∀ (h : π x ∈ S) (Γ : Path x₁ x),
      Piece.of h (qmk (Γ.map hπc)) = e₀ := fun x hx h Γ => by
    obtain ⟨Γ', hΓ', hh⟩ := hApaths x₁ hx₁A x hx Γ
    rw [Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)]
    refine Eq.trans ?_ (Piece.of_trans hx₁ h (qmk (Path.refl _))
      (Γ'.map hπc) fun t => hAS (hΓ' t))
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  have hloops : ∀ Γ : Path x₁ x₁,
      (FundamentalGroup.fromPath (qmk (Γ.map hπc))) • e₀ = e₀ := fun Γ => by
    refine (inv_smul_eq_iff.1 ?_).symm
    rw [Piece.smul_of, inv_inv, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    exact hedgeA x₁ hx₁A hx₁ Γ
  set Sig : Set X := G '' K ∪ A
  have hSig : IsClosed Sig := (((D'.isCompact.of_isClosed_subset isClosed_closure hKT
    ).image_of_continuousOn hG).isClosed).union hAc
  have hedge : ∀ x ∈ Sig, ∀ (h : π x ∈ S) (Γ : Path x₁ x),
      Piece.of h (qmk (Γ.map hπc)) = e₀ := fun x hx h => by
    refine hedgeA x (hx.elim ?_ id) h
    rintro ⟨z, hz, rfl⟩
    exact hKA z ⟨hz, by rwa [hπG z hz] at h⟩
  have hSigP : ∀ x ∈ Sig, π x ∉ S → π x ∈ P ∧ x = G (π x) := fun x hx hxS => by
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · rw [hπG z hz] at hxS ⊢
      exact ⟨hKS hz hxS, rfl⟩
    · exact absurd (hAS hx) hxS
  -- the piece near the start
  have hnb : (𝓝[P] z₁).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hz₁.1
  obtain ⟨U, ⟨hU, hUc⟩, hUR⟩ := (path_connected_basis x₁).mem_iff.1
    (hπc.continuousAt.preimage_mem_nhds
      (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range hx₁)))
  obtain ⟨y, hyside, hyU, hy⟩ := ((((hside ⟨z₁, hz₁.2, hKT hz₁.1⟩ hz₁.1).filter_mono
    nhdsWithin_le_nhds).and (((hG z₁ hz₁.1).mono hPK).tendsto.eventually_mem hU)).and
      eventually_mem_nhdsWithin).exists.imp fun y h => (⟨h.1.1, h.1.2, h.2⟩ : _ ∧ _ ∧ _)
  obtain ⟨δ, hδ⟩ := hUc.joinedIn x₁ (mem_of_mem_nhds hU) (G y) hyU
  have hyR : y ∈ range D.collar := hπG y (hPK hy) ▸ hUR hyU
  have hpos : 0 < a * (D.coord ⟨y, hyR⟩).2 := hyside hy hyR
  have hv : Piece.of (W := Sᶜ) (show π (G y) ∈ Sᶜ by rw [hπG y (hPK hy)]; exact hPS y hy)
      (qmk (δ.map hπc)) = D.side ha e₀ := by
    have key : ∀ {u : M} (hu : u ∈ Sᶜ) (he : u = D.collar ((D.coord ⟨y, hyR⟩).1,
        (D.coord ⟨y, hyR⟩).2)) (η : Path (π x₁) u), (∀ t, η t ∈ range D.collar) →
        Piece.of hu (qmk η) = D.side ha e₀ := by
      rintro _ hu rfl η hη
      rw [show D.side ha e₀ = _ from (D.of_trans_collar hx₁ ha
        (fun h => by rw [h, mul_zero] at hpos; exact hpos.false) hpos η hη
          (qmk (Path.refl _))).symm]
      simp
    exact key _ ((hπG y (hPK hy)).trans (D.collar_coord ⟨y, hyR⟩).symm) _ fun t => hUR (hδ t)
  have hvertex : ∀ x ∈ Sig, ∀ (h : π x ∉ S) (Γ : Path x₁ x),
      Piece.of (W := Sᶜ) h (qmk (Γ.map hπc)) = D.side ha e₀ := fun x hx h Γ => by
    obtain ⟨hxP, hxe⟩ := hSigP x hx h
    obtain ⟨Γ', hΓ', hh⟩ := hGP (G y) (mem_image_of_mem G hy) x (hxe ▸ mem_image_of_mem G hxP)
      (δ.symm.trans Γ)
    rw [← hv, ← Piece.of_trans (W := Sᶜ) _ h (qmk (δ.map hπc)) (Γ'.map hπc) fun t => by
      obtain ⟨w, hw, hwe⟩ := hΓ' t
      show π (Γ' t) ∈ Sᶜ
      rw [← hwe, hπG w (hPK hw)]
      exact hPS w hw]
    congr 1
    rw [← Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)]
    show _ = (qmk (δ.map hπc)).trans (qmk ((δ.symm.trans Γ).map hπc))
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  have hbig : ∀ {v w : Piece (π x₁) Sᶜ}, (D.graph (π x₁)).Adj v w →
      ∃ w', (D.graph (π x₁)).Adj v w' ∧ w' ≠ w := D.exists_adj_ne hM hS hinj hsph
  obtain ⟨hvert, hfar⟩ :=
    D.enclosed_at_vertex hloc hπ ha hbig hloops hΔc hdis hSig hΔloc hedge hvertex
  have hΔS : ∀ x ∈ Δ, π x ∉ S := fun x hx => (hvert x hx).1
  -- no second lift of the piece
  obtain ⟨Φ, hΦ, hΦ0, -, hΦpos⟩ := C.exists_push hTc hSc ⟨D, a, rfl, ha, hside⟩
  let θ : Path (Φ (1, z₁)) z₁ := Path.symm
    ⟨⟨fun s => Φ (s, z₁), hΦ.comp_continuous (by fun_prop) fun _ => ⟨trivial, hz₁.1⟩⟩, hΦ0 z₁, rfl⟩
  have hθ : ∀ u, u ≠ 1 → θ u ∈ P := fun u hu => hΦpos _ (by
    refine lt_of_le_of_ne (unitInterval.symm u).2.1 fun h => hu (Subtype.ext ?_)
    have : ((unitInterval.symm u : I) : ℝ) = 0 := congrArg Subtype.val h.symm
    rw [unitInterval.coe_symm_eq] at this
    show (u : ℝ) = 1
    linarith) z₁ hz₁.1
  have hθK : ∀ u, θ u ∈ K := fun u => by
    rcases eq_or_ne u 1 with rfl | hu
    exacts [θ.target.symm ▸ hz₁.1, hPK (hθ u hu)]
  have hmiss : ∀ x ∈ Δ, π x ∉ P := D.notMem_piece_of_enclosed hloc hπ ha hbig hloops hΔc hdis hSig
    hΔloc hedge hvertex hPpc hPS (hG.mono hPK) (fun w hw => hπG w (hPK hw))
    (fun w hw => .inl (mem_image_of_mem G (hPK hw))) hSigP hz₁.2 θ hθ fun γ hγ0 hγ => by
      have h : ⇑γ = fun u => G (θ u) := hπ.eq_of_comp_eq γ.continuous
        (hG.comp_continuous θ.continuous hθK)
        (funext fun u => (hγ u).trans (hπG _ (hθK u)).symm) 0 (by rw [hγ0, θ.source])
      exact .inl ⟨θ 1, hθK 1, (congrFun h 1).symm⟩
  refine ⟨hΔS, hfar, fun u hu => ?_⟩
  obtain ⟨s, τ, hτ, hj⟩ := D.exists_joinedIn_collar ⟨z₁, hz₁.2⟩ hu
  have hslide : ∀ w : S × ℝ, 0 < τ * w.2 → JoinedIn Sᶜ u (D.collar w) := fun w hw => by
    refine hj.trans ?_
    have hpc : IsPathConnected (Set.univ ×ˢ {t : ℝ | 0 < τ * t} : Set (S × ℝ)) :=
      (pathConnectedSpace_iff_univ.1 inferInstance).prod
        (((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ τ)).isPathConnected ⟨w.2, hw⟩)
    refine ((hpc.image D.isOpenEmbedding.continuous).joinedIn _
      ⟨(s, τ), ⟨trivial, mul_self_pos.2 hτ⟩, rfl⟩ _ ⟨_, ⟨trivial, hw⟩, rfl⟩).mono ?_
    rintro _ ⟨q, ⟨-, hq⟩, rfl⟩ h
    rw [mem_ofPred_eq, D.collar_mem_surface_iff.1 h, mul_zero] at hq
    exact hq.false
  rcases lt_trichotomy (τ * a) 0 with h | h | h
  · -- the far side
    have hev := eventually_forall_fiber hπc hΔc (y := z₁) (p := fun x => x ∈ Δ →
      ∀ h : π x ∈ range D.collar, 0 < a * (D.coord ⟨π x, h⟩).2)
      fun q _ hq => hfar q (hq ▸ hz₁.2)
    have hlim : Tendsto (fun ρ : ℝ => D.collar (⟨z₁, hz₁.2⟩, ρ * τ)) (𝓝[>] 0) (𝓝 z₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
        (D.isOpenEmbedding.continuous.comp (by fun_prop)) 0 _
        (by simpa using D.collar_zero ⟨z₁, hz₁.2⟩))
    obtain ⟨ρ, hρ, (hρ0 : 0 < ρ)⟩ := ((hlim.eventually hev).and self_mem_nhdsWithin).exists
    refine ⟨_, hslide (⟨z₁, hz₁.2⟩, ρ * τ) (by nlinarith [mul_pos hρ0 (mul_self_pos.2 hτ)]), ?_⟩
    rintro ⟨x, hx, he⟩
    have h' := hρ x (subset_closure hx) he hx (he ▸ mem_range_self _)
    simp only [he] at h'
    rw [show (D.coord ⟨_, _⟩).2 = ρ * τ from congrArg Prod.snd
      (D.isOpenEmbedding.injective (D.collar_coord ⟨_, _⟩))] at h'
    nlinarith [mul_neg_of_pos_of_neg hρ0 h]
  · exact absurd h (mul_ne_zero hτ ha)
  · refine ⟨y, ?_, by rintro ⟨x, hx, rfl⟩; exact hmiss x hx hy⟩
    have hw := hslide (D.coord ⟨y, hyR⟩) (by
      nlinarith [mul_pos h hpos, sq_nonneg a, mul_self_pos.2 ha])
    rwa [show D.collar (D.coord ⟨y, hyR⟩) = y from D.collar_coord _] at hw

/-- In a closed manifold a one-sided piece whose paths between rim points are homotopic into a
connected π₁-injective surface that is no sphere cuts off a compact region as in
`Canon.exists_pieceRegion`. -/
theorem exists_pieceRegion_closed {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    (hM : manifoldInterior 3 M = univ) (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    {S : Set M} [ConnectedSpace S] (hS : manifoldInterior 2 S = univ)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {D' : TwoSidedCut M} (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hSinj : IsPi1Injective S)
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface) {y₀ : M} (hy₀ : y₀ ∈ D'.surface \ S)
    (hP : C.IsOneSided (pathComponentIn (D'.surface \ S) y₀))
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ S) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ S) ∧ θ.Homotopic η)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S) :
    let P := pathComponentIn (D'.surface \ S) y₀
    ∃ (W : Set M) (D : TwoSidedCut M) (a : ℝ), D.surface = S ∧ a ≠ 0 ∧ IsCompact W ∧
      IsOpen (W \ (S ∪ closure P)) ∧ IsPreconnected (W \ (S ∪ closure P)) ∧
      (W \ (S ∪ closure P)).Nonempty ∧ closure (W \ (S ∪ closure P)) = W ∧
      W \ (S ∪ closure P) ⊆ manifoldInterior 3 M ∧
      closure P ⊆ W ∧ W ∩ manifoldBoundary 3 M ⊆ closure P ∩ S ∧
      (∀ y ∈ P, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
        (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2)) ∧
      (∀ s ∈ W ∩ S, s ∉ closure P → ∀ᶠ u in 𝓝 s,
        (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2)) ∧
      (∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ W → ∀ h : u ∈ range D.collar,
        0 ≤ a * (D.coord ⟨u, h⟩).2) ∧
      (∀ p ∈ C.rim P, ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧
        ((p : M) ∈ manifoldBoundary 3 M → 0 < s ∧ 0 < t) ∧
        ∀ q : SideCrossingDomain S D'.surface (manifoldBoundary 3 M),
          q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
            (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
            (C.tube q ∈ closure P ↔ q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
            (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2)) ∧
      ∀ z ∈ closure P, ∀ z' ∈ closure P, ∀ η : Path z z', (∀ u, η u ∈ W) →
        ∃ θ : Path z z', (∀ u, θ u ∈ closure P) ∧ η.Homotopic θ := by
  intro P
  obtain ⟨D, a, rfl, ha, hside⟩ := id hP
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ D.surface := fun x hx =>
    absurd hx.2 (not_not.2 (hM ▸ mem_univ x))
  obtain ⟨V⟩ := exists_pieceEnclosure hMm hπ₂ C hSinj hT hTE hy₀ ha hside hpaths hz₁
  obtain ⟨hΞS, hfar, hzero⟩ :=
    V.off_far_and_missing hM hS hSinj hsph C hy₀ ha hside hT hz₁
  obtain ⟨W, hW⟩ := V.exists_region hMm rfl C hT hTE hy₀ hP ha hside hΞS hfar hzero
  exact ⟨W, D, a, rfl, ha, hW⟩

end Canon

end

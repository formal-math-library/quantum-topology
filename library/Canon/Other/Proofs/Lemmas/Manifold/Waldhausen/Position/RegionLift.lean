import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.CutCapData
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.CutBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceCover
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceParity
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.SheetBox
import Canon.Other.Proofs.Lemmas.Topology.SheetCount
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels

/-!
# The lift of the region cut off by a piece

Let a one-sided piece of a second surface have its paths between rim points homotopic into the
first. In the covering with the group of the piece the piece and the sheet over the first surface
enclose a set with compact closure. When it lies off the first surface, near it on one side only,
and misses a point over some point of each component of the complement, it maps injectively, lies
over the side of the piece, and lies on one side of the piece.

## Main definitions

* `Canon.PieceEnclosure`

## Main results

* `Canon.exists_pieceEnclosure`
* `Canon.PieceEnclosure.off_and_far`, `Canon.PieceEnclosure.injOn_and_sides`
-/

noncomputable section

open Set Topology Filter Function
open scoped unitInterval Topology.Homotopy

namespace Canon

/-- A covering with a lift of the closure of a part, a sheet over a cut carrying its group, and an
open set with compact closure that changes only across the two and flips at the part. -/
structure PieceEnclosure {M : Type} [TopologicalSpace M] (D : TwoSidedCut M) (P : Set M) where
  /-- The space of the covering. -/
  space : Type
  /-- Its topology. -/
  [topology : TopologicalSpace space]
  /-- The covering map. -/
  proj : space → M
  /-- The lift of the closure of the part. -/
  lift : M → space
  /-- The sheet over the cut. -/
  sheet : Set space
  /-- The enclosed set. -/
  region : Set space
  isCoveringMap : IsCoveringMap proj
  t2Space : T2Space space
  pathConnectedSpace : PathConnectedSpace space
  continuousOn_lift : ContinuousOn lift (closure P)
  proj_lift : ∀ z ∈ closure P, proj (lift z) = z
  paths_lift : ∀ x ∈ lift '' P, ∀ y ∈ lift '' P, ∀ Γ : Path x y,
    ∃ Γ' : Path x y, (∀ t, Γ' t ∈ lift '' P) ∧ Γ.Homotopic Γ'
  isClosed_sheet : IsClosed sheet
  sheet_subset : sheet ⊆ proj ⁻¹' D.surface
  lift_mem_sheet : ∀ z ∈ closure P ∩ D.surface, lift z ∈ sheet
  sheet_joinedIn : ∀ x ∈ sheet, ∀ y, JoinedIn (proj ⁻¹' D.surface) x y → y ∈ sheet
  paths_sheet : ∀ x ∈ sheet, ∀ y ∈ sheet, ∀ Γ : Path x y,
    ∃ Γ' : Path x y, (∀ t, Γ' t ∈ sheet) ∧ Γ.Homotopic Γ'
  isCompact_closure : IsCompact (closure region)
  disjoint : Disjoint region (lift '' closure P ∪ sheet)
  eventually_iff : ∀ x ∉ lift '' closure P ∪ sheet, ∀ᶠ w in 𝓝 x, w ∈ region ↔ x ∈ region
  notMem_boundary : ∀ x ∈ region, proj x ∉ manifoldBoundary 3 M
  flip : ∀ y ∈ P, ∀ φ : OpenPartialHomeomorph space (EuclideanSpace ℝ (Fin 3)),
    lift y ∈ φ.source → (∀ x ∈ φ.source, x ∈ lift '' closure P ∪ sheet ↔ φ x 0 = 0) →
      ∃ U ∈ 𝓝 (lift y), ∀ v ∈ U, ∀ w ∈ U, 0 < φ v 0 → φ w 0 < 0 → (v ∈ region ↔ w ∉ region)

instance {M : Type} [TopologicalSpace M] {D : TwoSidedCut M} {P : Set M}
    (W : PieceEnclosure D P) : TopologicalSpace W.space :=
  W.topology

/-- A one-sided piece whose paths between rim points are homotopic into the first surface has a
covering in which it and the sheet over the first surface enclose a set. -/
theorem exists_pieceEnclosure {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    {D D' : TwoSidedCut M} (C : SideCrossing D.surface D'.surface (manifoldBoundary 3 M))
    (hSinj : IsPi1Injective D.surface)
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ D.surface) {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ D.surface) {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (D'.surface \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface) :
    Nonempty (PieceEnclosure D (pathComponentIn (D'.surface \ D.surface) y₀)) := by
  let P := pathComponentIn (D'.surface \ D.surface) y₀
  set S := D.surface
  set T := D'.surface
  set E := manifoldBoundary 3 M
  set K := closure P
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := D.locallyPathConnectedSpace_surface
  have hlpT := hT.locallyPathConnectedSpace
  have hS : IsClosed S := D.isCompact.isClosed
  have hTc : IsClosed T := D'.isCompact.isClosed
  have hTSemb : IsOpenEmbedding (inclusion (sdiff_subset : T \ S ⊆ T)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hS.isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M))
      using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have : LocallyPathConnectedSpace ↥(T \ S) := hTSemb.locallyPathConnectedSpace
  have hPTS : P ⊆ T \ S := pathComponentIn_subset
  have hPemb : IsOpenEmbedding (inclusion (hPTS.trans sdiff_subset)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    exact SideCrossing.isOpen_piece hS
  have : LocallyPathConnectedSpace P := hPemb.locallyPathConnectedSpace
  have hPpc : IsPathConnected P := isPathConnected_pathComponentIn hy₀
  have hPK : P ⊆ K := subset_closure
  have hKT : K ⊆ T := hTc.closure_subset_iff.2 fun y hy => (hPTS hy).1
  have hKc : IsCompact K := D'.isCompact.of_isClosed_subset isClosed_closure hKT
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hS ⟨hy, hyS⟩
  -- the covering, the sheet and the enclosed set
  have hP : C.IsOneSided P := ⟨D, a, rfl, ha, hside⟩
  obtain ⟨Φ, hΦ, hΦ0, hΦP, hΦpos⟩ := C.exists_push hTc hS hP
  have hΦK : ∀ s, ∀ x ∈ K, Φ (s, x) ∈ K := fun s x hx => by
    rcases s.2.1.eq_or_lt with h | h
    · rw [show s = 0 from Subtype.ext h.symm, hΦ0]
      exact hx
    · exact hPK (hΦpos s h x hx)
  have hΦ1 : ∀ x ∈ K, Φ (1, x) ∈ P := fun x hx => hΦpos 1 (by simp) x hx
  obtain ⟨X, _, π, G, hπ, _, _, hXm, hXπ₂, hXbd, hG, hπG, hsurj⟩ :=
    hM.exists_pieceCover hπ₂ hPpc hPK hΦ hΦ0 hΦP hΦ1
  obtain ⟨A, hAc, hApc, hAS, hKA, hAjoin, hzA, hbij⟩ :=
    exists_sheet hπ hS hSinj hG hπG hsurj hΦ hΦK hΦ0 hΦ1 hPK hPpc hpaths hz₁
  obtain ⟨V, r, hV, hKV, hrK, hr, hrF⟩ := C.exists_retraction hTc hS hP
  have hKF : K \ (K ∩ S) = P := Set.ext fun y =>
    ⟨fun h => hKS h.1 fun hh => h.2 ⟨h.1, hh⟩, fun h => ⟨hPK h, fun hh => (hPTS h).2 hh.2⟩⟩
  have hbd : ∀ y : T, y ∈ manifoldBoundary 2 T → (y : M) ∈ S := fun y hy => by
    refine hTE ⟨y.2, ?_⟩
    have h := (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) D'.isOpenEmbedding (y, 0)).2
    rw [D'.collar_zero] at h
    exact h ((hT.mem_manifoldBoundary_prod_real_iff (p := (y, 0))).2 hy)
  obtain ⟨Ξ, Cc, hCc, hΞC, hΞdis, hΞloc, hflip⟩ := exists_pieceParity hXm hXπ₂ (F := K ∩ S) hT hKc
    hKT (by rw [hKF]; exact SideCrossing.isOpen_piece hS) (fun y hy hyK => ⟨hyK, hbd y hy⟩) hV hKV
    hrK hr (fun z hz => ⟨hrK z, hrF z (by rwa [hKF] at hz)⟩) hG hπG hAc hApc hKA
    (fun z hz => fun h => (hPTS (hKF ▸ hz)).2 (by
      have := hAS h
      rwa [mem_preimage, hπG z hz.1] at this)) hbij
  exact ⟨{ space := X, proj := π, lift := G, sheet := A, region := Ξ, isCoveringMap := hπ,
           t2Space := inferInstance, pathConnectedSpace := inferInstance, continuousOn_lift := hG,
           proj_lift := hπG, paths_lift := hsurj, isClosed_sheet := hAc, sheet_subset := hAS,
           lift_mem_sheet := hKA, sheet_joinedIn := hAjoin,
           paths_sheet := fun x hx y hy Γ =>
             exists_path_homotopic_of_surjective hApc (a := ⟨G z₁, hzA⟩) hbij.2 hx hy Γ,
           isCompact_closure := hCc.of_isClosed_subset isClosed_closure
             (hCc.isClosed.closure_subset_iff.2 fun x hx => (hΞC hx).1),
           disjoint := hΞdis, eventually_iff := hΞloc,
           notMem_boundary := fun x hx h => (hΞC hx).2 ((hXbd x).2 h),
           flip := fun y hy => hflip y (hKF.symm ▸ hy) }⟩

/-- In a manifold where each component of the first surface reaches the boundary the enclosed set is
off the first surface, and near it only on the side of the piece. -/
theorem PieceEnclosure.off_and_far {M : Type} [TopologicalSpace M] [T2Space M] {D : TwoSidedCut M}
    {P : Set M} (W : PieceEnclosure D P)
    (hSb : ∀ s ∈ D.surface, ∃ b ∈ manifoldBoundary 3 M, JoinedIn D.surface s b) {a : ℝ}
    (hKside : ∀ s ∈ D.surface, ∀ᶠ u in 𝓝 s, u ∈ closure P →
      ∀ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2) (ha : a ≠ 0) :
    (∀ x ∈ W.region, W.proj x ∉ D.surface) ∧
      ∀ q, W.proj q ∈ D.surface → ∀ᶠ x in 𝓝 q, x ∈ W.region →
        ∀ h : W.proj x ∈ range D.collar, 0 < a * (D.coord ⟨W.proj x, h⟩).2 := by
  obtain ⟨X, π, G, A, Ξ, hπ, _, _, hG, hπG, -, -, hAS, hKA, hAjoin, -, -, hΞdis, hΞloc, hΞE, -⟩ := W
  set S := D.surface
  set K := closure P
  set Sig : Set X := G '' K ∪ A
  have hSigπ : ∀ {x}, x ∈ Sig → π x ∈ S ∪ K := fun {x} hx => by
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact .inr (by rwa [hπG z hz])
    · exact .inl (hAS hx)
  have hΞSig : ∀ {x}, x ∈ Ξ → x ∉ Sig := fun {x} hx => disjoint_left.1 hΞdis hx
  have hΞo : IsOpen Ξ := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hΞloc x (hΞSig hx)] with w hw using hw.2 hx
  have hoff : ∀ {x}, x ∈ closure Ξ → x ∉ Sig → x ∈ Ξ := fun {x} hx hxs => by
    obtain ⟨w, hw, hwΞ⟩ := mem_closure_iff_nhds.1 hx _ (hΞloc x hxs)
    exact hw.1 hwΞ
  have hconst : ∀ {Z : Set X}, IsPreconnected Z → (∀ x ∈ Z, x ∉ Sig) → (Z ∩ Ξ).Nonempty → Z ⊆ Ξ :=
    fun {Z} hZ hZs hne => by
    refine hZ.subset_left_of_subset_union hΞo (v := (closure Ξ)ᶜ) isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx h => h (subset_closure hx)) (fun x hx => ?_) hne
    by_cases h : x ∈ closure Ξ
    · exact .inl (hoff h (hZs x hx))
    · exact .inr h
  have hGA : ∀ {x}, x ∈ G '' K → π x ∈ S → x ∈ A := fun {x} ⟨z, hz, e⟩ hx => by
    subst e
    exact hKA z ⟨hz, by rwa [hπG z hz] at hx⟩
  -- no point over the first surface
  have hΞS : ∀ x ∈ Ξ, π x ∉ S := fun x hx hxS => by
    obtain ⟨b, hb, hj⟩ := hSb _ hxS
    obtain ⟨y, hy, δ, hδ⟩ := hπ.exists_joinedIn_preimage hj
    have hA : ∀ u, δ u ∉ A := fun u hu => hΞSig hx (.inr (hAjoin _ hu x
      ⟨(δ.subpath 0 u).symm.cast rfl δ.source.symm, fun v => by
        obtain ⟨w, -, hw⟩ := (Path.range_subpath δ 0 u) ▸
          mem_range_self (f := δ.subpath 0 u) (unitInterval.symm v)
        show π (δ.subpath 0 u (unitInterval.symm v)) ∈ S
        rw [← hw]
        exact hδ w⟩))
    have hsub := hconst (Z := range δ) (isConnected_range δ.continuous).isPreconnected
      (by
        rintro _ ⟨u, rfl⟩ (h | h)
        exacts [hA u (hGA h (hδ u)), hA u h])
      ⟨x, ⟨0, δ.source⟩, hx⟩
    exact hΞE _ (hsub ⟨1, δ.target⟩) (hy.symm ▸ hb)
  refine ⟨hΞS, fun q hqS => ?_⟩
  filter_upwards [hπ.continuous.continuousAt.eventually
    (D.exists_joinedIn_boundary_of_side hSb hKside hqS)] with x hx hxΞ hR
  have h0 : (D.coord ⟨π x, hR⟩).2 ≠ 0 := fun h => hΞS x hxΞ (by
    rw [← show _ = π x from D.collar_coord ⟨π x, hR⟩, ← Prod.mk.eta (p := D.coord _)]
    exact D.collar_mem_surface_iff.2 h)
  by_contra! hle
  obtain ⟨b, hb, hj⟩ := hx hR (hle.lt_of_ne (mul_ne_zero ha h0))
  obtain ⟨y, hy, δ, hδ⟩ := hπ.exists_joinedIn_preimage hj
  refine hΞE _ (hconst (Z := range δ) (isConnected_range δ.continuous).isPreconnected ?_
    ⟨_, ⟨0, δ.source⟩, hxΞ⟩ ⟨1, δ.target⟩) (hy.symm ▸ hb)
  rintro _ ⟨u, rfl⟩ h
  exact hδ u (hSigπ h)

/-- An enclosed set off the first surface, near it on one side only, which misses a point over some
point of each component of the complement, is open, maps injectively, lies off both, has its closed
piece once, lies on one side of the piece and on its side of the first surface. -/
theorem PieceEnclosure.injOn_and_sides {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M) {D D' : TwoSidedCut M}
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ D.surface) {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ D.surface) {a : ℝ}
    (W : PieceEnclosure D (pathComponentIn (D'.surface \ D.surface) y₀))
    (hΞS : ∀ x ∈ W.region, W.proj x ∉ D.surface)
    (hfar : ∀ q, W.proj q ∈ D.surface → ∀ᶠ x in 𝓝 q, x ∈ W.region →
      ∀ h : W.proj x ∈ range D.collar, 0 < a * (D.coord ⟨W.proj x, h⟩).2)
    (hzero : ∀ u ∉ D.surface, ∃ b, JoinedIn D.surfaceᶜ u b ∧ b ∉ W.proj '' W.region) :
    let P := pathComponentIn (D'.surface \ D.surface) y₀
    IsOpen W.region ∧ InjOn W.proj W.region ∧
      (∀ x ∈ W.region, W.proj x ∉ D.surface ∧ W.proj x ∉ closure P ∧
        W.proj x ∉ manifoldBoundary 3 M) ∧
      (∀ x ∈ closure W.region, x ∉ W.region → W.proj x ∈ D.surface ∪ closure P) ∧
      (∀ x ∈ closure W.region, W.proj x ∈ P → x = W.lift (W.proj x)) ∧
      (∀ y ∈ P, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
        (u ∈ W.proj '' W.region ↔ ∃ h : u ∈ range D'.collar, 0 < c * (D'.coord ⟨u, h⟩).2)) ∧
      ∀ q ∈ closure W.region, W.proj q ∈ D.surface → q ∉ W.lift '' closure P → ∀ᶠ x in 𝓝 q,
        ∀ h : W.proj x ∈ range D.collar, 0 < a * (D.coord ⟨W.proj x, h⟩).2 → x ∈ W.region := by
  revert hΞS hfar hzero
  obtain ⟨X, π, G, A, Ξ, hπ, _, _, hG, hπG, -, hAc, hAS, hKA, -, -, hΞc, hΞdis, hΞloc, hΞE,
    hflip⟩ := W
  intro hΞS hfar hzero
  dsimp only at hΞS hfar hzero ⊢
  set P := pathComponentIn (D'.surface \ D.surface) y₀
  set S := D.surface
  set T := D'.surface
  set E := manifoldBoundary 3 M
  set K := closure P
  have := hM.locallyPathConnectedSpace
  have := D.locallyPathConnectedSpace_surface
  have hlpT := hT.locallyPathConnectedSpace
  have hS : IsClosed S := D.isCompact.isClosed
  have hTc : IsClosed T := D'.isCompact.isClosed
  have hTSemb : IsOpenEmbedding (inclusion (sdiff_subset : T \ S ⊆ T)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hS.isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M))
      using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have : LocallyPathConnectedSpace ↥(T \ S) := hTSemb.locallyPathConnectedSpace
  have hPTS : P ⊆ T \ S := pathComponentIn_subset
  have hPemb : IsOpenEmbedding (inclusion (hPTS.trans sdiff_subset)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    exact SideCrossing.isOpen_piece hS
  have : LocallyPathConnectedSpace P := hPemb.locallyPathConnectedSpace
  have hPpc : IsPathConnected P := isPathConnected_pathComponentIn hy₀
  have hPK : P ⊆ K := subset_closure
  have hKT : K ⊆ T := hTc.closure_subset_iff.2 fun y hy => (hPTS hy).1
  have hKc : IsCompact K := D'.isCompact.of_isClosed_subset isClosed_closure hKT
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hS ⟨hy, hyS⟩
  have hbd : ∀ y : T, y ∈ manifoldBoundary 2 T → (y : M) ∈ S := fun y hy => by
    refine hTE ⟨y.2, ?_⟩
    have h := (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) D'.isOpenEmbedding (y, 0)).2
    rw [D'.collar_zero] at h
    exact h ((hT.mem_manifoldBoundary_prod_real_iff (p := (y, 0))).2 hy)
  set Sig : Set X := G '' K ∪ A
  have hSig : IsClosed Sig := ((hKc.image_of_continuousOn hG).isClosed).union hAc
  have hπc := hπ.continuous
  have hπl := hπ.isLocalHomeomorph
  have hSigπ : ∀ {x}, x ∈ Sig → π x ∈ S ∪ K := fun {x} hx => by
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · exact .inr (by rwa [hπG z hz])
    · exact .inl (hAS hx)
  have hΞSig : ∀ {x}, x ∈ Ξ → x ∉ Sig := fun {x} hx => disjoint_left.1 hΞdis hx
  have hΞo : IsOpen Ξ := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hΞloc x (hΞSig hx)] with w hw using hw.2 hx
  have hoff : ∀ {x}, x ∈ closure Ξ → x ∉ Sig → x ∈ Ξ := fun {x} hx hxs => by
    obtain ⟨w, hw, hwΞ⟩ := mem_closure_iff_nhds.1 hx _ (hΞloc x hxs)
    exact hw.1 hwΞ
  have hconst : ∀ {Z : Set X}, IsPreconnected Z → (∀ x ∈ Z, x ∉ Sig) → (Z ∩ Ξ).Nonempty → Z ⊆ Ξ :=
    fun {Z} hZ hZs hne => by
    refine hZ.subset_left_of_subset_union hΞo (v := (closure Ξ)ᶜ) isClosed_closure.isOpen_compl
      (disjoint_left.2 fun x hx h => h (subset_closure hx)) (fun x hx => ?_) hne
    by_cases h : x ∈ closure Ξ
    · exact .inl (hoff h (hZs x hx))
    · exact .inr h
  have hnear : ∀ q ∈ closure Ξ, π q ∈ S → q ∉ G '' K → ∀ᶠ x in 𝓝 q,
      ∀ h : π x ∈ range D.collar, 0 < a * (D.coord ⟨π x, h⟩).2 → x ∈ Ξ := fun q hq hqS hqK => by
    obtain ⟨N, ρ, L, hNc, hsN, hρ, hLc, hL0, hL, hLn⟩ := D.exists_sheetBox hπl hqS
      ((hKc.image_of_continuousOn hG).isClosed.isOpen_compl.mem_nhds hqK)
    set H := N ×ˢ (Ioo (-ρ) ρ ∩ {t | 0 < a * t})
    have hHsub : H ⊆ N ×ˢ Ioo (-ρ) ρ := prod_mono subset_rfl inter_subset_left
    have hH : L '' H ⊆ Ξ := by
      refine hconst ((hNc.isConnected.isPreconnected.prod ((convex_Ioo _ _).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ a))).isPreconnected).image _
          (hLc.mono hHsub)) ?_ ?_
      · rintro _ ⟨⟨s, t⟩, hw, rfl⟩ (h | h)
        · exact (hL _ (hHsub hw)).2 h
        · have h' := hAS h
          rw [mem_preimage, (hL _ (hHsub hw)).1, D.collar_mem_surface_iff] at h'
          have := hw.2.2
          rw [h'] at this
          simp at this
      · obtain ⟨x, hx, hxΞ⟩ :=
          mem_closure_iff_nhds.1 hq _ (Filter.inter_mem hLn (hfar q hqS))
        obtain ⟨⟨s, t⟩, hw, rfl⟩ := hx.1
        have hR : π (L (s, t)) ∈ range D.collar := ⟨_, (hL _ hw).1.symm⟩
        have h0 := hx.2 hxΞ hR
        rw [show (D.coord ⟨_, hR⟩).2 = t from congrArg Prod.snd (D.isOpenEmbedding.injective
          ((D.collar_coord ⟨_, hR⟩).trans (hL _ hw).1))] at h0
        exact ⟨_, ⟨(s, t), ⟨hw.1, hw.2, h0⟩, rfl⟩, hxΞ⟩
    filter_upwards [hLn] with x ⟨⟨s, t⟩, hw, hx⟩ hR hpos
    subst hx
    rw [show (D.coord ⟨_, hR⟩).2 = t from congrArg Prod.snd (D.isOpenEmbedding.injective
      ((D.collar_coord ⟨_, hR⟩).trans (hL _ hw).1))] at hpos
    exact hH ⟨_, ⟨hw.1, hw.2, hpos⟩, rfl⟩
  -- counting the sheets
  let n : M → ℕ := fun u => (π ⁻¹' {u} ∩ Ξ).ncard
  have hfin : ∀ u, (π ⁻¹' {u} ∩ Ξ).Finite := fun u =>
    (hπl.finite_fiber_inter hΞc u).subset (inter_subset_inter_right _ subset_closure)
  have hn0 : ∀ {u}, u ∉ π '' Ξ → n u = 0 := fun {u} hu =>
    Set.ncard_eq_zero (hfin u) |>.2
      (Set.eq_empty_iff_forall_notMem.2 fun x hx => hu ⟨x, hx.2, hx.1⟩)
  have hnloc : ∀ u ∉ S ∪ K, ∀ᶠ v in 𝓝 u, n v = n u := fun u hu =>
    hπl.eventually_ncard_fiber_eq hΞo hΞc fun x hx hxu =>
      hoff hx fun h => hu (hxu ▸ hSigπ h)
  have hnP : ∀ y ∈ P, ∀ᶠ v in 𝓝 y,
      n y ≤ n v ∧ n v ≤ n y + 1 ∧ (v ∈ P → n v = n y) := fun y hy => by
    have hGy : G y ∉ Ξ := fun h => hΞSig h (.inl (mem_image_of_mem G (hPK hy)))
    obtain ⟨e, hqe, he⟩ := hπl (G y)
    obtain ⟨W, hW, hdisj⟩ := ((hfin y).insert (G y)).t2_separation
    set W₁ := e.source ∩ W (G y)
    have hW₁ : IsOpen W₁ := e.open_source.inter (hW _).2
    have hqW : G y ∈ W₁ := ⟨hqe, (hW _).1⟩
    set Ξ₁ := Ξ \ closure W₁
    have hfib : ∀ {x}, x ∈ π ⁻¹' {y} ∩ Ξ → x ∉ closure W₁ := fun {x} hx h => by
      obtain ⟨x', hx', hx''⟩ := mem_closure_iff_nhds.1 h _ ((hW x).2.mem_nhds (hW x).1)
      exact disjoint_left.1 (hdisj (mem_insert_of_mem _ hx) (mem_insert _ _)
        fun e => hGy (e ▸ hx.2)) hx' hx''.2
    have hclΞ : ∀ {x}, x ∈ closure Ξ → π x = y → x ≠ G y → x ∈ Ξ := fun {x} hx hxy hne =>
      hoff hx fun h => by
        rcases h with ⟨z, hz, rfl⟩ | h
        · rw [hπG z hz] at hxy
          exact hne (by rw [hxy])
        · exact (hPTS hy).2 (hxy ▸ hAS h)
    have h1 := hπl.eventually_ncard_fiber_eq (D := Ξ₁) (hΞo.sdiff isClosed_closure)
      (hΞc.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)) (y := y)
      fun x hx hxy => by
        have hne : x ≠ G y := fun e => by
          subst e
          obtain ⟨x', hx', hx''⟩ := mem_closure_iff_nhds.1 hx _ (hW₁.mem_nhds hqW)
          exact hx''.2 (subset_closure hx')
        have hxΞ := hclΞ (closure_mono sdiff_subset hx) hxy hne
        exact ⟨hxΞ, hfib ⟨hxy, hxΞ⟩⟩
    have hsame : π ⁻¹' {y} ∩ Ξ₁ = π ⁻¹' {y} ∩ Ξ :=
      Subset.antisymm (inter_subset_inter_right _ sdiff_subset) fun x hx =>
        ⟨hx.1, hx.2, hfib hx⟩
    rw [hsame] at h1
    have h2 := eventually_forall_fiber hπc hΞc (y := y)
      (p := fun x => x ∈ W₁ ∨ x ∉ closure W₁) fun x hx hxy => by
        by_cases hxe : x = G y
        · subst hxe
          filter_upwards [hW₁.mem_nhds hqW] with x' hx' using .inl hx'
        · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
            (hfib ⟨hxy, hclΞ hx hxy hxe⟩)] with x' hx' using .inr hx'
    have h3 : ∀ᶠ v in 𝓝[K] y, G v ∈ W₁ := (hG y (hPK hy)).tendsto.eventually (hW₁.mem_nhds hqW)
    rw [eventually_nhdsWithin_iff] at h3
    filter_upwards [h1, h2, h3] with v hv1 hv2 hv3
    have hsplit : π ⁻¹' {v} ∩ Ξ = (π ⁻¹' {v} ∩ Ξ₁) ∪ (π ⁻¹' {v} ∩ Ξ ∩ W₁) := Set.ext fun x =>
      ⟨fun hx => (hv2 x (subset_closure hx.2) hx.1).symm.imp (fun h => ⟨hx.1, hx.2, h⟩)
        fun h => ⟨hx, h⟩, fun hx => hx.elim (fun h => ⟨h.1, h.2.1⟩) fun h => h.1⟩
    have hsub : (π ⁻¹' {v} ∩ Ξ ∩ W₁).Subsingleton := fun x hx x' hx' => e.injOn hx.2.1 hx'.2.1
      (by rw [← he]; exact (show π x = v from hx.1.1).trans (show π x' = v from hx'.1.1).symm)
    have hone : (π ⁻¹' {v} ∩ Ξ ∩ W₁).ncard ≤ 1 :=
      (Set.ncard_le_one hsub.finite).2 hsub
    have hge : n y ≤ n v := by
      show (π ⁻¹' {y} ∩ Ξ).ncard ≤ (π ⁻¹' {v} ∩ Ξ).ncard
      rw [← hv1]
      exact Set.ncard_le_ncard (inter_subset_inter_right _ sdiff_subset) (hfin v)
    have hle : n v ≤ n y + (π ⁻¹' {v} ∩ Ξ ∩ W₁).ncard := by
      show (π ⁻¹' {v} ∩ Ξ).ncard ≤ (π ⁻¹' {y} ∩ Ξ).ncard + _
      conv_lhs => rw [hsplit]
      exact (Set.ncard_union_le _ _).trans (by rw [hv1])
    refine ⟨hge, hle.trans (by omega), fun hvP => le_antisymm (hle.trans ?_) hge⟩
    rw [show π ⁻¹' {v} ∩ Ξ ∩ W₁ = ∅ from Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_]
    · simp
    refine hΞSig hx.1.2 (.inl ⟨v, hPK hvP, e.injOn (hv3 (hPK hvP)).1 hx.2.1 ?_⟩)
    rw [← he, hπG v (hPK hvP)]
    exact (show π x = v from hx.1.1).symm
  have hnle : ∀ u ∉ S, n u ≤ 1 ∧ (u ∈ P → n u = 0) := fun u huS => by
    set W := pathComponentIn Sᶜ u
    have hWo : IsOpen W := hS.isOpen_compl.pathComponentIn u
    have hWpre : IsPreconnected W :=
      (isPathConnected_pathComponentIn huS).isConnected.isPreconnected
    have hWS : W ⊆ Sᶜ := pathComponentIn_subset
    have huW : u ∈ W := mem_pathComponentIn_self huS
    obtain ⟨b, hbW, hb⟩ := hzero u huS
    have hb0 : n b = 0 := hn0 hb
    by_cases hmeet : (W ∩ P).Nonempty
    · obtain ⟨y, hyW, hyP⟩ := hmeet
      -- the piece has one number
      have hPn : ∀ y' ∈ P, n y' = n y := by
        refine fun y' hy' => hPpc.isConnected.isPreconnected.constant ?_ hy' hyP
        intro v hv
        exact continuousWithinAt_const.congr_of_eventuallyEq
          (eventually_nhdsWithin_iff.2 ((hnP v hv).mono fun w hw => hw.2.2)) rfl
      set Z := {v | v ∈ W ∧ (n v = n y ∨ n v = n y + 1)}
      have hPW : ∀ v ∈ W, v ∈ K → v ∈ P := fun v hv hvK => hKS hvK (hWS hv)
      have hloc : ∀ v ∈ W, ∀ᶠ v' in 𝓝 v, (v ∈ Z → v' ∈ Z) ∧ (v' ∈ Z → v ∈ Z) := fun v hv => by
        by_cases hvP : v ∈ P
        · filter_upwards [hnP v hvP, hWo.mem_nhds hv] with v' hv' hv'W
          rw [hPn v hvP] at hv'
          exact ⟨fun _ => ⟨hv'W, by omega⟩, fun _ => ⟨hv, .inl (hPn v hvP)⟩⟩
        · filter_upwards [hnloc v (fun h => h.elim (hWS hv) fun h => hvP (hPW v hv h)),
            hWo.mem_nhds hv] with v' hv' hv'W
          exact ⟨fun h => ⟨hv'W, hv'.symm ▸ h.2⟩, fun h => ⟨hv, hv' ▸ h.2⟩⟩
      have hall : W ⊆ Z := by
        refine hWpre.subset_left_of_subset_union (u := Z) (v := W \ Z) ?_ ?_
          (disjoint_left.2 fun v h h' => h'.2 h) (fun v hv => (em (v ∈ Z)).imp id fun h => ⟨hv, h⟩)
          ⟨y, hyW, hyW, .inl rfl⟩
        · exact isOpen_iff_mem_nhds.2 fun v hv => by
            filter_upwards [hloc v hv.1] with v' hv' using hv'.1 hv
        · exact isOpen_iff_mem_nhds.2 fun v hv => by
            filter_upwards [hloc v hv.1, hWo.mem_nhds hv.1] with v' hv' hv'W
              using ⟨hv'W, fun h => hv.2 (hv'.2 h)⟩
      have hy0 : n y = 0 := by
        have := (hall hbW).2
        omega
      exact ⟨by have := (hall huW).2; omega, fun huP => (hPn u huP).trans hy0⟩
    · have hconstn : n u = n b := hWpre.constant
        (fun v hv => continuousWithinAt_const.congr_of_eventuallyEq
          (nhdsWithin_le_nhds (hnloc v fun h => h.elim (hWS hv)
            fun h => hmeet ⟨v, hv, hKS h (hWS hv)⟩)) rfl) huW hbW
      exact ⟨by omega, fun _ => hconstn.trans hb0⟩
  have hinj : InjOn π Ξ := fun x hx x' hx' h => by
    exact (Set.ncard_le_one (hfin (π x))).1 (hnle _ (hΞS x hx)).1 _ ⟨rfl, hx⟩ _ ⟨h.symm, hx'⟩
  have hΞK : ∀ x ∈ Ξ, π x ∉ K := fun x hx h => by
    have hxP : π x ∈ P := hKS h (hΞS x hx)
    have h0 := (hnle _ (hΞS x hx)).2 hxP
    exact Set.eq_empty_iff_forall_notMem.1 ((Set.ncard_eq_zero (hfin _)).1 h0) x ⟨rfl, hx⟩
  have hclP : ∀ x ∈ closure Ξ, π x ∈ P → x = G (π x) := fun x hx hxP => by
    by_cases h : x ∈ Sig
    · rcases h with ⟨z, hz, rfl⟩ | h
      · rw [hπG z hz]
      · exact absurd (hAS h) (hPTS hxP).2
    · exact absurd (hPK hxP) (hΞK x (hoff hx h))
  refine ⟨hΞo, hinj, fun x hx => ⟨hΞS x hx, hΞK x hx, hΞE x hx⟩,
    fun x hx hxΞ => hSigπ (not_not.1 fun h => hxΞ (hoff hx h)), hclP, fun y hy => ?_, hnear⟩
  -- the two sides of the piece
  obtain ⟨e, hqe, he⟩ := hπl (G y)
  have hyT : y ∈ T := (hPTS hy).1
  have hyi : (⟨y, hyT⟩ : T) ∈ manifoldInterior 2 T :=
    not_not.1 fun h => (hPTS hy).2 (hbd ⟨y, hyT⟩ h)
  have hGn : ∀ᶠ v in 𝓝[K] y, G v ∈ e.source :=
    (hG y (hPK hy)).tendsto.eventually (e.open_source.mem_nhds hqe)
  obtain ⟨U₀, hU₀, hU₀P⟩ := mem_nhds_subtype T ⟨y, hyT⟩ _ |>.1
    ((SideCrossing.isOpen_piece (y₀ := y₀) hS).mem_nhds (show (⟨y, hyT⟩ : T) ∈ _ from hy))
  rw [eventually_nhdsWithin_iff] at hGn
  have hey : e (G y) = y := by rw [← he, hπG y (hPK hy)]
  obtain ⟨φ, hyφ, hφO, hφ⟩ := D'.exists_flatChart ⟨y, hyT⟩ hyi (O := (e.target ∩ Sᶜ ∩ U₀) ∩
      {v | v ∈ K → G v ∈ e.source})
    (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
      (e.open_target.mem_nhds
        (show y ∈ e.target by rw [← hey]; exact e.map_source hqe))
      (hS.isOpen_compl.mem_nhds (hPTS hy).2)) hU₀) hGn)
  have hψs : ∀ x, x ∈ (e.trans φ).source ↔ x ∈ e.source ∧ π x ∈ φ.source := fun x => by
    rw [he]; rfl
  have hψa : ∀ x, (e.trans φ) x = φ (π x) := fun x => by rw [he]; rfl
  have hqψ : G y ∈ (e.trans φ).source := (hψs _).2 ⟨hqe, by rw [hπG y (hPK hy)]; exact hyφ⟩
  have hPφ : ∀ v ∈ φ.source, v ∈ T → v ∈ P := fun v hv hvT =>
    hU₀P (show (⟨v, hvT⟩ : T) ∈ Subtype.val ⁻¹' U₀ from (hφO hv).1.2)
  obtain ⟨U, hU, hUflip⟩ := hflip y hy (e.trans φ) hqψ fun x hx => by
    rw [hψa]
    obtain ⟨hxe, hxφ⟩ := (hψs x).1 hx
    rw [← (hφ _ hxφ).1]
    refine ⟨fun h => ?_, fun h => .inl ⟨π x, hPK (hPφ _ hxφ h), ?_⟩⟩
    · rcases hSigπ h with h' | h'
      exacts [absurd h' (hφO hxφ).1.1.2, hKT h']
    · have hK' := hPK (hPφ _ hxφ h)
      exact e.injOn ((hφO hxφ).2 hK') hxe (by rw [← he, hπG _ hK'])
  set U' := interior U ∩ (e.trans φ).source
  have hU'o : IsOpen U' := isOpen_interior.inter (e.trans φ).open_source
  have hqU' : G y ∈ U' := ⟨mem_interior_iff_mem_nhds.2 hU, hqψ⟩
  have himg : π '' U' ∈ 𝓝 y := by
    have := (hπl.isOpenMap _ hU'o).mem_nhds (mem_image_of_mem π hqU')
    rwa [hπG y (hPK hy)] at this
  have hfibre := eventually_forall_fiber hπc hΞc (y := y) (p := (· ∈ U')) fun x hx hxy => by
    have hxG : x = G y := hxy ▸ hclP x hx (hxy.symm ▸ hy)
    exact hxG ▸ hU'o.mem_nhds hqU'
  have hevent : ∀ᶠ u in 𝓝 y, ∃ x ∈ U', π x = u ∧ u ∈ φ.source ∧ (u ∈ π '' Ξ ↔ x ∈ Ξ) := by
    filter_upwards [hfibre, himg] with u hu ⟨x, hx, hxu⟩
    refine ⟨x, hx, hxu, hxu ▸ ((hψs x).1 hx.2).2, ⟨fun ⟨x', hx', hx'u⟩ => ?_, fun h => ⟨x, h, hxu⟩⟩⟩
    have hx'U := hu x' (subset_closure hx') hx'u
    rwa [e.injOn ((hψs x).1 hx.2).1 ((hψs x').1 hx'U.2).1 (by rw [← he, hxu, hx'u])]
  -- a point on the upper side
  have hcy : D'.collar (⟨y, hyT⟩, 0) = y := D'.collar_zero _
  have hpre : ∀ᶠ t : ℝ in 𝓝 0, ∃ x ∈ U', π x = D'.collar (⟨y, hyT⟩, t) ∧
      D'.collar (⟨y, hyT⟩, t) ∈ φ.source ∧ (D'.collar (⟨y, hyT⟩, t) ∈ π '' Ξ ↔ x ∈ Ξ) :=
    (Continuous.tendsto' (D'.isOpenEmbedding.continuous.comp (by fun_prop)) 0 y hcy).eventually
      hevent
  obtain ⟨r₀, hr₀, hr₀'⟩ := Metric.eventually_nhds_iff.1 hpre
  obtain ⟨xp, hxp, hxpu, hxpφ, -⟩ := hr₀' (y := r₀ / 2) (by simp [abs_of_pos hr₀, hr₀])
  obtain ⟨xm, hxm, hxmu, hxmφ, -⟩ := hr₀' (y := -(r₀ / 2)) (by simp [abs_of_pos hr₀, hr₀])
  have hval : ∀ {x}, x ∈ U' → ∀ h : π x ∈ range D'.collar,
      (e.trans φ) x 0 = (D'.coord ⟨π x, h⟩).2 := fun {x} hx h => by
    obtain ⟨h', hh⟩ := (hφ _ ((hψs x).1 hx.2).2).2
    rw [hψa, hh]
  have hcc : ∀ t, ∀ h : D'.collar (⟨y, hyT⟩, t) ∈ range D'.collar,
      (D'.coord ⟨_, h⟩).2 = t := fun t h =>
    congrArg Prod.snd (D'.isOpenEmbedding.injective (D'.collar_coord ⟨_, h⟩))
  have hp0 : 0 < (e.trans φ) xp 0 := by
    obtain ⟨h', hh⟩ := (hφ _ hxpφ).2
    rw [hψa, hxpu, hh, hcc]
    positivity
  have hm0 : (e.trans φ) xm 0 < 0 := by
    obtain ⟨h', hh⟩ := (hφ _ hxmφ).2
    rw [hψa, hxmu, hh, hcc]
    linarith
  classical
  refine ⟨if xp ∈ Ξ then 1 else -1, by split_ifs <;> norm_num, ?_⟩
  filter_upwards [hevent] with u ⟨x, hx, hxu, huφ, hiff⟩
  subst hxu
  rw [hiff]
  obtain ⟨hR, hh⟩ := (hφ _ huφ).2
  have hx0 := hval hx hR
  simp only [exists_prop_of_true hR]
  have hxΞ0 : x ∈ Ξ → (e.trans φ) x 0 ≠ 0 := fun h h0 => by
    rw [hψa, ← (hφ _ huφ).1] at h0
    exact hΞK x h (hPK (hPφ _ huφ h0))
  rw [← hx0]
  have hin : ∀ {v}, v ∈ U' → v ∈ U := fun h => interior_subset h.1
  rcases lt_trichotomy ((e.trans φ) x 0) 0 with hlt | heq | hgt
  · have h := hUflip xp (hin hxp) x (hin hx) hp0 hlt
    split_ifs with hp
    · exact iff_of_false (h.1 hp) (by linarith)
    · exact iff_of_true (not_not.1 fun hh' => hp (h.2 hh')) (by linarith)
  · exact iff_of_false (fun h => hxΞ0 h heq) (by rw [heq, mul_zero]; exact lt_irrefl _)
  · have h := hUflip x (hin hx) xm (hin hxm) hgt hm0
    have h' := hUflip xp (hin hxp) xm (hin hxm) hp0 hm0
    split_ifs with hp
    · exact iff_of_true (h.2 (h'.1 hp)) (by linarith)
    · exact iff_of_false (fun hh' => hp (h'.2 (h.1 hh'))) (by linarith)

end Canon

end

import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RegionLift

/-!
# The region cut off by a piece

A one-sided piece of a second surface whose paths between rim points are homotopic into the first
cuts off, with a part of the first surface, a compact region. Along the piece and along that part
off the rim the region is one side of the surface, along the rim one quadrant of the tube, and each
path in it between points of the piece is homotopic into the piece.

## Main results

* `Canon.PieceEnclosure.exists_region`
* `Canon.exists_pieceRegion`
-/

noncomputable section

open Set Topology Filter Function
open scoped unitInterval Topology.Homotopy

namespace Canon

/-- Where a set is one open side of a collared set its closure is the closed side. -/
theorem TwoSidedCut.eventually_mem_closure_iff {M : Type*} [TopologicalSpace M] (D : TwoSidedCut M)
    {U : Set M} {y : M} (hy : y ∈ range D.collar) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ u in 𝓝 y, u ∈ U ↔ ∃ h : u ∈ range D.collar, 0 < c * (D.coord ⟨u, h⟩).2) :
    ∀ᶠ u in 𝓝 y, u ∈ closure U ↔ ∃ h : u ∈ range D.collar, 0 ≤ c * (D.coord ⟨u, h⟩).2 := by
  obtain ⟨O, hOh, hO, hyO⟩ := eventually_nhds_iff.1
    (h.and (D.isOpenEmbedding.isOpen_range.eventually_mem hy))
  have hcc : ∀ w, ∀ h : D.collar w ∈ range D.collar, D.coord ⟨_, h⟩ = w := fun w h =>
    D.isOpenEmbedding.injective (D.collar_coord ⟨_, h⟩)
  filter_upwards [hO.mem_nhds hyO] with u hu
  obtain ⟨⟨s, t⟩, rfl⟩ := (hOh u hu).2
  refine ⟨fun hcl => ⟨mem_range_self _, ?_⟩, fun ⟨hR, hle⟩ => ?_⟩
  · rw [hcc]
    by_contra! hneg
    obtain ⟨_, ⟨hvO, w, hw, rfl⟩, hvU⟩ := mem_closure_iff_nhds.1 hcl _
      (Filter.inter_mem (hO.mem_nhds hu) (D.isOpenEmbedding.image_mem_nhds.2
        ((isOpen_lt (f := fun w : D.surface × ℝ => c * w.2) (by fun_prop)
          (continuous_const (y := (0 : ℝ)))).mem_nhds hneg)))
    obtain ⟨hR', hpos⟩ := (hOh _ hvO).1.1 hvU
    rw [hcc] at hpos
    exact hpos.not_gt hw
  · rw [hcc] at hle
    have hlim : Tendsto (fun ρ : ℝ => D.collar (s, t + ρ * c)) (𝓝[>] 0) (𝓝 (D.collar (s, t))) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (D.isOpenEmbedding.continuous.comp (by fun_prop)) 0 _ (by simp))
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [hlim (hO.mem_nhds hu), self_mem_nhdsWithin] with ρ hρO (hρ : 0 < ρ)
    refine (hOh _ hρO).1.2 ⟨mem_range_self _, ?_⟩
    rw [hcc]
    nlinarith [mul_pos hρ (mul_self_pos.2 hc)]

/-- Where a set is one open side of a collared set at a point of the cut, the point has small
neighbourhoods that meet the set in connected parts. -/
theorem TwoSidedCut.exists_preconnected_side {M : Type*} [TopologicalSpace M] (D : TwoSidedCut M)
    [LocallyPathConnectedSpace D.surface] {U : Set M} {y : M} (hy : y ∈ D.surface) {c : ℝ}
    (h : ∀ᶠ u in 𝓝 y, u ∈ U ↔ ∃ h : u ∈ range D.collar, 0 < c * (D.coord ⟨u, h⟩).2) {O : Set M}
    (hO : O ∈ 𝓝 y) : ∃ N ⊆ O, N ∈ 𝓝 y ∧ IsPreconnected (N ∩ U) := by
  obtain ⟨O₁, hO₁, hO₁o, hyO₁⟩ := eventually_nhds_iff.1 (h.and (Filter.eventually_mem_set.2 hO))
  have hcy : D.collar (⟨y, hy⟩, 0) = y := D.collar_zero _
  have hpre : D.collar ⁻¹' O₁ ∈ 𝓝 ((⟨y, hy⟩ : D.surface), (0 : ℝ)) :=
    D.isOpenEmbedding.continuous.continuousAt (hcy.symm ▸ hO₁o.mem_nhds hyO₁)
  rw [nhds_prod_eq] at hpre
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hpre
  obtain ⟨N, ⟨hN, hNc⟩, hNA⟩ := (path_connected_basis (⟨y, hy⟩ : D.surface)).mem_iff.1 hA
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  have hin : ∀ w ∈ N ×ˢ Ioo (-r) r, D.collar w ∈ O₁ := fun w hw =>
    hAB ⟨hNA hw.1, hrB (by simpa [Real.ball_eq_Ioo] using hw.2)⟩
  refine ⟨D.collar '' (N ×ˢ Ioo (-r) r), image_subset_iff.2 fun w hw => (hO₁ _ (hin w hw)).2,
    ?_, ?_⟩
  · exact hcy ▸ D.isOpenEmbedding.image_mem_nhds.2
      (prod_mem_nhds hN (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
  rw [show D.collar '' (N ×ˢ Ioo (-r) r) ∩ U =
    D.collar '' (N ×ˢ (Ioo (-r) r ∩ {t | 0 < c * t})) from ?_]
  · exact (hNc.isConnected.isPreconnected.prod ((convex_Ioo _ _).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ c))).isPreconnected).image _
        D.isOpenEmbedding.continuous.continuousOn
  have hcc : ∀ w, ∀ h : D.collar w ∈ range D.collar, D.coord ⟨_, h⟩ = w := fun w h =>
    D.isOpenEmbedding.injective (D.collar_coord ⟨_, h⟩)
  ext x
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hxU⟩
    obtain ⟨hR, hpos⟩ := ((hO₁ _ (hin w hw)).1).1 hxU
    rw [hcc] at hpos
    exact ⟨w, ⟨hw.1, hw.2, hpos⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨w, ⟨hw.1, hw.2.1⟩, rfl⟩, ((hO₁ _ (hin w ⟨hw.1, hw.2.1⟩)).1).2 ⟨mem_range_self _, ?_⟩⟩
    rw [hcc]
    exact hw.2.2

/-- The enclosed set of a one-sided piece, off the first surface, near it on one side only and
missing a point over some point of each component of the complement, projects to the interior of
such a region. -/
theorem PieceEnclosure.exists_region {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {D D' : TwoSidedCut M} {S : Set M}
    (hDS : D.surface = S) (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ S) {y₀ : M} (hy₀ : y₀ ∈ D'.surface \ S)
    (hP : C.IsOneSided (pathComponentIn (D'.surface \ S) y₀)) {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ S) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (D'.surface \ S) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    (V : PieceEnclosure D (pathComponentIn (D'.surface \ S) y₀))
    (hΞS : ∀ x ∈ V.region, V.proj x ∉ S)
    (hfar : ∀ q, V.proj q ∈ S → ∀ᶠ x in 𝓝 q, x ∈ V.region →
      ∀ h : V.proj x ∈ range D.collar, 0 < a * (D.coord ⟨V.proj x, h⟩).2)
    (hzero : ∀ u ∉ S, ∃ b, JoinedIn Sᶜ u b ∧ b ∉ V.proj '' V.region) :
    let P := pathComponentIn (D'.surface \ S) y₀
    ∃ W : Set M, IsCompact W ∧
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
  subst hDS
  obtain ⟨hΞo, hinjΞ, hΞoff, hΞcl, hclP, hPsides, hnear⟩ :=
    V.injOn_and_sides hM hT hTE (a := a) hy₀ hΞS hfar hzero
  revert hΞS hfar hzero hΞo hinjΞ hΞoff hΞcl hclP hPsides hnear
  obtain ⟨X, π, G, A, Ξ, hπ, _, _, hG, hπG, hsurj, -, -, -, -, -, hΞc, -, -, -, -⟩ := V
  intro hΞS hfar hzero hΞo hinjΞ hΞoff hΞcl hclP hPsides hnear
  dsimp only at hΞS hfar hzero hΞo hinjΞ hΞoff hΞcl hclP hPsides hnear
  let S := D.surface
  let T := D'.surface
  let E := manifoldBoundary 3 M
  let K := closure P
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
  have hPpc : IsPathConnected P := isPathConnected_pathComponentIn hy₀
  have hKT : K ⊆ T := hTc.closure_subset_iff.2 fun y hy => (hPTS hy).1
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hS ⟨hy, hyS⟩
  have hπl := hπ.isLocalHomeomorph
  set U := π '' Ξ with hUdef
  set W := π '' closure Ξ with hWdef
  have hW : IsCompact W := hΞc.image hπ.continuous
  have hUo : IsOpen U := hπl.isOpenMap _ hΞo
  have hUoff : ∀ {u}, u ∈ U → u ∉ S ∧ u ∉ K ∧ u ∉ E := by
    rintro _ ⟨x, hx, rfl⟩
    exact hΞoff x hx
  have hWU : W \ (S ∪ K) = U := Set.ext fun u =>
    ⟨fun ⟨⟨x, hx, hxu⟩, hu⟩ => ⟨x, by_contra fun h => hu (hxu ▸ hΞcl x hx h), hxu⟩, fun hu =>
      ⟨image_mono subset_closure hu, fun h => h.elim (hUoff hu).1 (hUoff hu).2.1⟩⟩
  have hclU : closure U = W := Subset.antisymm
    (hW.isClosed.closure_subset_iff.2 (image_mono subset_closure))
    (image_closure_subset_closure_image hπ.continuous)
  have hrel : ∀ {Z : Set M}, IsPreconnected Z → (∀ u ∈ Z, u ∉ S ∪ K) → (Z ∩ U).Nonempty → Z ⊆ U :=
    fun {Z} hZ hZs hne => by
    refine hZ.subset_left_of_subset_union hUo (v := Wᶜ) hW.isClosed.isOpen_compl
      (disjoint_left.2 fun u hu h => h (image_mono subset_closure hu)) (fun u hu => ?_) hne
    by_cases h : u ∈ W
    · exact .inl (hWU ▸ ⟨h, hZs u hu⟩)
    · exact .inr h
  have hPW : P ⊆ W := fun y hy => by
    obtain ⟨c, hc, hev⟩ := hPsides y hy
    obtain ⟨h, hmem⟩ : ∃ h : y ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨y, h⟩).2 :=
      ⟨D'.surface_subset_range (hPTS hy).1, by
        rw [show D'.coord ⟨y, _⟩ = (⟨y, (hPTS hy).1⟩, 0) from D'.isOpenEmbedding.injective
          ((D'.collar_coord ⟨y, _⟩).trans (D'.collar_zero ⟨y, (hPTS hy).1⟩).symm)]
        simp⟩
    exact hclU ▸ (D'.eventually_mem_closure_iff h hc hev).self_of_nhds.2 ⟨h, hmem⟩
  have hKW : K ⊆ W := hW.isClosed.closure_subset_iff.2 hPW
  -- the side along the first surface
  have hneg : ∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ U → ∀ h : u ∈ range D.collar,
      0 < a * (D.coord ⟨u, h⟩).2 := fun s hs => by
    filter_upwards [eventually_forall_fiber hπ.continuous hΞc (y := s) (p := fun x => x ∈ Ξ →
      ∀ h : π x ∈ range D.collar, 0 < a * (D.coord ⟨π x, h⟩).2)
      fun q _ hqs => hfar q (hqs ▸ hs)] with u hu
    rintro ⟨x, hx, rfl⟩ h
    exact hu x (subset_closure hx) rfl hx h
  have hSside : ∀ s ∈ W ∩ S, s ∉ K → ∀ᶠ u in 𝓝 s,
      (u ∈ U ↔ ∃ h : u ∈ range D.collar, 0 < a * (D.coord ⟨u, h⟩).2) := by
    rintro _ ⟨⟨q, hq, rfl⟩, hqS⟩ hqK
    have hev := hnear q hq hqS fun ⟨z, hz, hzq⟩ => hqK (by rwa [← hzq, hπG z hz])
    filter_upwards [hneg _ hqS,
      D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range hqS),
      hπl.isOpenMap.image_mem_nhds hev] with u hu hR ⟨x, hx, hxu⟩
    refine ⟨fun h => ⟨hR, hu h hR⟩, fun ⟨_, hpos⟩ => ?_⟩
    subst hxu
    exact ⟨x, hx hR hpos, rfl⟩
  have hWE : W ∩ E ⊆ K ∩ S := fun u ⟨huW, huE⟩ => by
    have hKE : u ∈ K → u ∈ K ∩ S := fun h => ⟨h, hTE ⟨hKT h, huE⟩⟩
    by_cases huK : u ∈ K
    · exact hKE huK
    by_cases huS : u ∈ S
    · exfalso
      obtain ⟨O, hOiff, hO, huO⟩ := eventually_nhds_iff.1 (hSside u ⟨huW, huS⟩ huK)
      have hlim : Tendsto (fun ρ : ℝ => D.collar (⟨u, huS⟩, ρ * a)) (𝓝[>] 0) (𝓝 u) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
          (D.isOpenEmbedding.continuous.comp (by fun_prop)) 0 _
          (by simpa using D.collar_zero ⟨u, huS⟩))
      obtain ⟨ρ, hρO, (hρ : 0 < ρ)⟩ :=
        ((hlim.eventually (hO.eventually_mem huO)).and self_mem_nhdsWithin).exists
      refine (hUoff ((hOiff _ hρO).2 ⟨mem_range_self _, ?_⟩)).2.2
        ((D.collar_mem_boundary_iff ⟨u, huS⟩ _).2 huE)
      rw [show D.coord ⟨_, _⟩ = (⟨u, huS⟩, ρ * a) from
        D.isOpenEmbedding.injective (D.collar_coord ⟨_, _⟩)]
      nlinarith [mul_pos hρ (mul_self_pos.2 ha)]
    · exact absurd huE (hUoff (hWU ▸ ⟨huW, fun h => h.elim huS huK⟩)).2.2
  -- the side of the piece that lies in the region
  have hPne : ∀ y ∈ P, ∀ O ∈ 𝓝 y, (O ∩ U).Nonempty := fun y hy O hO =>
    mem_closure_iff_nhds.1 (hclU.symm ▸ hPW hy) O hO
  have hUconn : IsPreconnected U := by
    -- each component of the set has the piece in its closure
    rw [isPreconnected_iff_subset_of_disjoint]
    intro O O' hO hO' hsub hdis
    by_contra! hboth
    obtain ⟨⟨u, huU, hu⟩, v, hvU, hv⟩ := not_subset.1 hboth.1, not_subset.1 hboth.2
    have key : ∀ O O' : Set M, IsOpen O → IsOpen O' → U ⊆ O ∪ O' → U ∩ (O ∩ O') = ∅ →
        ∀ w ∈ U, w ∈ O → ∃ y ∈ P, y ∈ closure (U ∩ O) := by
      intro O O' hO hO' hsub hdis w hwU hwO
      by_contra! hno
      have hV := pathComponentIn_subset (F := Sᶜ) (x := w)
      have hVo : IsOpen (pathComponentIn Sᶜ w) := hS.isOpen_compl.pathComponentIn w
      have hwS : w ∈ Sᶜ := (hUoff hwU).1
      have hVU : pathComponentIn Sᶜ w ⊆ U ∩ O := by
        refine (isPathConnected_pathComponentIn hwS).isConnected.isPreconnected
          |>.subset_left_of_subset_union (hUo.inter hO) (v := (closure (U ∩ O))ᶜ)
            isClosed_closure.isOpen_compl (disjoint_left.2 fun x hx h => h (subset_closure hx))
            (fun x hx => ?_) ⟨w, mem_pathComponentIn_self hwS, hwU, hwO⟩
        by_cases hxc : x ∈ closure (U ∩ O)
        · refine .inl ?_
          have hxW : x ∈ W := hclU ▸ closure_mono inter_subset_left hxc
          have hxK : x ∉ K := fun h => hno x (hKS h (hV hx)) hxc
          have hxU : x ∈ U := hWU ▸ ⟨hxW, fun h => h.elim (hV hx) hxK⟩
          refine ⟨hxU, (hsub hxU).resolve_right fun hx' => ?_⟩
          obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 hxc O' hO' hx'
          exact Set.eq_empty_iff_forall_notMem.1 hdis z ⟨hz'.1, hz'.2, hz⟩
        · exact .inr hxc
      obtain ⟨b, hj, hb⟩ := hzero w hwS
      exact hb (hVU hj).1
    obtain ⟨y₁, hy₁, hy₁cl⟩ := key O O' hO hO' hsub hdis v hvU
      ((hsub hvU).resolve_right hv)
    obtain ⟨y₂, hy₂, hy₂cl⟩ := key O' O hO' hO (union_comm O O' ▸ hsub)
      (inter_comm O O' ▸ hdis) u huU ((hsub huU).resolve_left hu)
    -- along the piece the set is on one side, which is connected
    have hloc : ∀ y ∈ P, ∃ N ∈ 𝓝 y, IsPreconnected (N ∩ U) := fun y hy => by
      obtain ⟨c, -, hev⟩ := hPsides y hy
      obtain ⟨N, -, hN, hNc⟩ := D'.exists_preconnected_side (hPTS hy).1 hev univ_mem
      exact ⟨N, hN, hNc⟩
    -- so the part of the piece in the closure of either open part is open in it
    have hopen : ∀ O O' : Set M, IsOpen O → IsOpen O' → U ⊆ O ∪ O' → U ∩ (O ∩ O') = ∅ →
        ∀ y ∈ P, y ∈ closure (U ∩ O) → ∃ N ∈ 𝓝 y, N ∩ U ⊆ O := by
      intro O O' hO hO' hsub hdis y hy hycl
      obtain ⟨N, hN, hNc⟩ := hloc y hy
      refine ⟨N, hN, hNc.subset_left_of_subset_union (u := U ∩ O) (v := U ∩ O') (hUo.inter hO)
        (hUo.inter hO') (disjoint_left.2 fun x hx hx' => ?_)
        (fun x hx => (hsub hx.2).imp (fun h => ⟨hx.2, h⟩) fun h => ⟨hx.2, h⟩) ?_ |>.trans
          inter_subset_right⟩
      · exact Set.eq_empty_iff_forall_notMem.1 hdis x ⟨hx.1, hx.2, hx'.2⟩
      · obtain ⟨z, hzN, hz⟩ := mem_closure_iff_nhds.1 hycl N hN
        exact ⟨z, ⟨hzN, hz.1⟩, hz⟩
    have hexcl : ∀ y ∈ P, y ∈ closure (U ∩ O) → y ∉ closure (U ∩ O') := fun y hy h h' => by
      obtain ⟨N, hN, hNO⟩ := hopen O O' hO hO' hsub hdis y hy h
      obtain ⟨z, hz, hzU⟩ := mem_closure_iff_nhds.1 h' N hN
      exact Set.eq_empty_iff_forall_notMem.1 hdis z ⟨hzU.1, hNO ⟨hz, hzU.1⟩, hzU.2⟩
    have hPsub : P ⊆ closure (U ∩ O) ∪ closure (U ∩ O') := fun y hy => by
      have h : y ∈ closure U := hclU.symm ▸ hPW hy
      rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.2 hsub]
      exact h
    obtain ⟨w, hw⟩ := isPreconnected_closed_iff.1 hPpc.isConnected.isPreconnected
      (closure (U ∩ O)) (closure (U ∩ O')) isClosed_closure isClosed_closure hPsub
      ⟨y₁, hy₁, hy₁cl⟩ ⟨y₂, hy₂, hy₂cl⟩
    exact absurd hw.2.2 (hexcl w hw.1 hw.2.1)
  -- the quadrant at the rim
  have hrim : ∀ p ∈ C.rim P, ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧
      ((p : M) ∈ E → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain S T E, q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
        (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
        (C.tube q ∈ K ↔ q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
        (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2) := fun p hp => by
    obtain ⟨G₁, hG₁, -, hpG₁, ε₁, hε₁, -, sg, hsg, hsgE, hB, hhalf⟩ := C.exists_half hTc hP hp
    obtain ⟨sg₀, hsg₀, hsign⟩ := C.exists_sign D rfl p
    obtain ⟨G, hG, hGc, hpG, ε, hε, hε1, hnhds, hsub⟩ := C.exists_box p
      (Filter.inter_mem (Filter.inter_mem hB (hneg _ p.2.1))
        (Filter.inter_mem hsign (hside p hp)))
    set J := Ioo (-ε) ε ×ˢ Ioo (-ε) ε
    have hmem : ∀ q, C.tube q ∈ C.box G J ↔ q.1.1 ∈ G ∧ q.1.2 ∈ J := fun q => C.tube_mem_box
    have hSK : ∀ q, C.tube q ∈ C.box G J → q.1.2.1 ≠ 0 → q.1.2.2 ≠ 0 → C.tube q ∉ S ∪ K :=
      fun q hq h1 h2 h => h.elim (fun h => h1 ((C.mem_left q).1 h))
        fun h => h2 ((hhalf q (hsub hq).1.1).2.1 h).1
    have hsgn : ∀ q, C.tube q ∈ C.box G J → C.tube q ∉ S →
        ∃ h, 0 < sg₀ * q.1.2.1 * (D.coord ⟨C.tube q, h⟩).2 := fun q hq hqS => by
      obtain ⟨q', h, he, hpos⟩ := (hsub hq).2.1 hqS
      rw [C.isOpenEmbedding_tube.injective he] at hpos
      exact ⟨h, hpos⟩
    -- a point of the piece gives the sign
    obtain ⟨w, hwB, hwP⟩ := mem_closure_iff_nhds.1 hp _ hnhds
    obtain ⟨qw, hqw, rfl⟩ := hwB
    have hqwB : C.tube qw ∈ C.box G J := (hmem qw).2 hqw
    have hwh := (hhalf qw (hsub hqwB).1.1).1.1 hwP
    have hsgsg₀ : 0 < sg * (sg₀ * a) := by
      obtain ⟨hR, h1⟩ := hsgn qw hqwB (hPTS hwP).2
      have h2 := (hsub hqwB).2.2 hwP hR
      have h3 := mul_pos h1 h2
      by_contra! hle
      nlinarith [mul_pos h3 hwh.2,
        mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg (qw.1.2.1 * (D.coord ⟨_, hR⟩).2))]
    have hUin : ∀ q, C.tube q ∈ C.box G J → C.tube q ∈ U →
        0 < sg * q.1.2.1 ∧ q.1.2.2 ≠ 0 := fun q hq hqU => by
      obtain ⟨hR, h1⟩ := hsgn q hq (hUoff hqU).1
      have h2 := (hsub hq).1.2 hqU hR
      have h3 : 0 < sg * q.1.2.1 := by
        by_contra! hle
        nlinarith [mul_pos hsgsg₀ (mul_pos h1 h2),
          mul_nonpos_of_nonpos_of_nonneg hle (mul_self_nonneg (sg₀ * a * (D.coord ⟨_, hR⟩).2))]
      exact ⟨h3, fun hb => (hUoff hqU).2.1
        ((hhalf q (hsub hq).1.1).2.2 ⟨hb, h3.le⟩)⟩
    -- the two quadrants on the side of the piece
    let Q : ℝ → Set M := fun τ =>
      C.box G ((Ioo (-ε) ε ∩ {x | 0 < sg * x}) ×ˢ (Ioo (-ε) ε ∩ {y | 0 < τ * y}))
    have hQ : ∀ τ, (Q τ ∩ U).Nonempty → Q τ ⊆ U := fun τ hne => by
      refine hrel (C.isPreconnected_box hGc
        (((convex_Ioo _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ
          sg))).prod
          ((convex_Ioo _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ τ)))))
        ?_ hne
      rintro _ ⟨q, hq, rfl⟩
      exact hSK q ((hmem q).2 ⟨hq.1, hq.2.1.1, hq.2.2.1⟩)
        (fun h => by have := hq.2.1.2; simp [h] at this)
        fun h => by have := hq.2.2.2; simp [h] at this
    have hQmem : ∀ q, C.tube q ∈ C.box G J → 0 < sg * q.1.2.1 → ∀ τ, 0 < τ * q.1.2.2 →
        C.tube q ∈ Q τ := fun q hq h1 τ h2 => by
      obtain ⟨hqG, hq1, hq2⟩ := (hmem q).1 hq
      exact C.tube_mem_box.2 ⟨hqG, ⟨hq1, h1⟩, hq2, h2⟩
    obtain ⟨τ, hτ, hτU, hτnot⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ Q τ ⊆ U ∧ ¬ Q (-τ) ⊆ U := by
      have hor : Q 1 ⊆ U ∨ Q (-1) ⊆ U := by
        obtain ⟨z, hz, hzU⟩ := hPne _ hwP _ ((C.isOpenEmbedding_tube.image_mem_nhds).2
          ((((hG.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val)).mem_nhds hqw))
        obtain ⟨q, hq, rfl⟩ := hz
        have hqB : C.tube q ∈ C.box G J := (hmem q).2 hq
        obtain ⟨h1, h2⟩ := hUin q hqB hzU
        rcases h2.lt_or_gt with h | h
        · exact .inr (hQ _ ⟨_, hQmem q hqB h1 _ (by linarith), hzU⟩)
        · exact .inl (hQ _ ⟨_, hQmem q hqB h1 _ (by linarith), hzU⟩)
      have hnot : ¬ (Q 1 ⊆ U ∧ Q (-1) ⊆ U) := fun ⟨h1, h2⟩ => by
        -- then both sides of the piece at the point would be in the set
        obtain ⟨c, hc, hev⟩ := hPsides _ hwP
        have hwR : C.tube qw ∈ range D'.collar := D'.surface_subset_range (hPTS hwP).1
        have hnear' : ∀ᶠ z in 𝓝 (C.tube qw), (z ∈ U ↔ ∃ h : z ∈ range D'.collar,
            0 < c * (D'.coord ⟨z, h⟩).2) ∧ z ∈ C.tube '' {q | q.1.1 ∈ G ∧ q.1.2 ∈ J ∧
              0 < sg * q.1.2.1} := hev.and <| (C.isOpenEmbedding_tube.image_mem_nhds).2 <|
          Filter.mem_of_superset (IsOpen.mem_nhds (((hG.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage
            continuous_subtype_val).inter (isOpen_lt
              (g := fun q : SideCrossingDomain S T E => sg * q.1.2.1)
              (continuous_const (y := (0 : ℝ))) (by fun_prop)))
            ⟨hqw, hwh.2⟩) fun q h => ⟨h.1.1, h.1.2, h.2⟩
        obtain ⟨sT, hsT⟩ : ∃ sT : T, (sT : M) = C.tube qw := ⟨⟨_, (hPTS hwP).1⟩, rfl⟩
        have hlim : Tendsto (fun ρ : ℝ => D'.collar (sT, -(ρ * c))) (𝓝[>] 0) (𝓝 (C.tube qw)) :=
          tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto'
            (D'.isOpenEmbedding.continuous.comp (by fun_prop)) 0 _
            (by simpa [← hsT] using D'.collar_zero sT))
        obtain ⟨ρ, ⟨hiff, q, ⟨hqG, hqJ, hq1⟩, hqe⟩, (hρ : 0 < ρ)⟩ :=
          ((hlim.eventually hnear').and self_mem_nhdsWithin).exists
        have hcc : ∀ h, (D'.coord ⟨D'.collar (sT, -(ρ * c)), h⟩).2 = -(ρ * c) := fun h =>
          congrArg Prod.snd (D'.isOpenEmbedding.injective (D'.collar_coord ⟨_, h⟩))
        have hb : q.1.2.2 ≠ 0 := fun hb => by
          have h := (C.mem_right q).2 hb
          rw [hqe, D'.collar_mem_surface_iff] at h
          exact mul_ne_zero hρ.ne' hc (neg_eq_zero.1 h)
        have hqU : C.tube q ∈ U := by
          rcases hb.lt_or_gt with h | h
          · exact h2 (hQmem q ((hmem q).2 ⟨hqG, hqJ⟩) hq1 _ (by linarith))
          · exact h1 (hQmem q ((hmem q).2 ⟨hqG, hqJ⟩) hq1 _ (by linarith))
        obtain ⟨hR, hpos⟩ := hiff.1 (hqe ▸ hqU)
        rw [hcc] at hpos
        nlinarith [mul_pos hρ (mul_self_pos.2 hc)]
      rcases hor with h | h
      · exact ⟨1, .inl rfl, h, fun h' => hnot ⟨h, h'⟩⟩
      · exact ⟨-1, .inr rfl, h, by rw [neg_neg]; exact fun h' => hnot ⟨h', h⟩⟩
    have hτ0 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    have hGE : ∀ p' ∈ G, (p' : M) ∈ E → (p : M) ∈ E := fun p' hp' h =>
      hGc.subset_isClopen C.isClopen_edge ⟨p', hp', h⟩ hpG
    have hτE : (p : M) ∈ E → 0 < τ := fun hpE => by
      rcases hτ with rfl | rfl
      · norm_num
      exfalso
      have hsgp := hsgE hpE
      let q : SideCrossingDomain S T E := ⟨(p, ε / 2, -(ε / 2)),
        by rw [abs_of_pos (half_pos hε)]; linarith,
        by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith, fun _ => by simp⟩
      have hqB : C.tube q ∈ C.box G J :=
        (hmem q).2 ⟨hpG, show ((ε / 2, -(ε / 2)) : ℝ × ℝ) ∈ J from
          ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩
      refine (hUoff (hτU (hQmem q hqB (mul_pos hsgp (half_pos hε)) _ ?_))).2.2
        ((C.mem_edge q).2 ⟨hpE, by simp [q]⟩)
      show (0 : ℝ) < -1 * -(ε / 2)
      linarith
    have hUiff : ∀ q, C.tube q ∈ C.box G J →
        (C.tube q ∈ U ↔ 0 < sg * q.1.2.1 ∧ 0 < τ * q.1.2.2) := fun q hq => by
      refine ⟨fun h => ?_, fun h => hτU (hQmem q hq h.1 τ h.2)⟩
      obtain ⟨h1, h2⟩ := hUin q hq h
      refine ⟨h1, by_contra fun h3 => hτnot (hQ _ ⟨_, hQmem q hq h1 (-τ) ?_, h⟩)⟩
      rw [neg_mul, neg_pos]
      exact (not_lt.1 h3).lt_of_ne (mul_ne_zero hτ0 h2)
    refine ⟨G, hG.mem_nhds hpG, ε, hε, sg, τ, hsg, hτ0, fun h => ⟨hsgE h, hτE h⟩,
      fun q hqG h1 h2 => ?_⟩
    have hqB : C.tube q ∈ C.box G J := (hmem q).2 ⟨hqG, abs_lt.1 h1, abs_lt.1 h2⟩
    have hWiff : C.tube q ∈ W ↔ 0 ≤ sg * q.1.2.1 ∧ 0 ≤ τ * q.1.2.2 := by
      rw [← hclU]
      constructor
      · intro h
        by_contra hneg'
        obtain ⟨_, ⟨q', hq', rfl⟩, hq'U⟩ := mem_closure_iff_nhds.1 h _
          ((C.isOpenEmbedding_tube.image_mem_nhds).2 (IsOpen.mem_nhds
            (((hG.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val).inter
              ((isOpen_lt (f := fun q : SideCrossingDomain S T E => sg * q.1.2.1) (by fun_prop)
                (continuous_const (y := (0 : ℝ)))).union
              (isOpen_lt (f := fun q : SideCrossingDomain S T E => τ * q.1.2.2) (by fun_prop)
                (continuous_const (y := (0 : ℝ))))))
            ⟨(hmem q).1 hqB, by
              by_contra hc
              exact hneg' ⟨not_lt.1 fun h => hc (.inl h), not_lt.1 fun h => hc (.inr h)⟩⟩))
        obtain ⟨h3, h4⟩ := (hUiff q' ((hmem q').2 hq'.1)).1 hq'U
        exact hq'.2.elim (fun h => h.not_gt h3) fun h => h.not_gt h4
      · rintro ⟨h3, h4⟩
        classical
        let γ : ℝ → SideCrossingDomain S T E := fun ρ =>
          if hρ : |q.1.2.1 + ρ * sg| < 1 ∧ |q.1.2.2 + ρ * τ| < 1 ∧
              ((q.1.1 : M) ∈ E → 0 ≤ (q.1.2.1 + ρ * sg) + (q.1.2.2 + ρ * τ)) then
            ⟨(q.1.1, q.1.2.1 + ρ * sg, q.1.2.2 + ρ * τ), hρ⟩
          else q
        have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ |q.1.2.1 + ρ * sg| < ε ∧ |q.1.2.2 + ρ * τ| < ε ∧
            (γ ρ).1 = (q.1.1, q.1.2.1 + ρ * sg, q.1.2.2 + ρ * τ) := by
          have e1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), |q.1.2.1 + ρ * sg| < ε ∧ |q.1.2.2 + ρ * τ| < ε :=
            ((isOpen_lt (f := fun ρ : ℝ => |q.1.2.1 + ρ * sg|) (by fun_prop) continuous_const).inter
              (isOpen_lt (f := fun ρ : ℝ => |q.1.2.2 + ρ * τ|) (by fun_prop)
                continuous_const)).mem_nhds ⟨by simpa using h1, by simpa using h2⟩
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds e1] with ρ (hρ : 0 < ρ) he
          refine ⟨hρ, he.1, he.2, ?_⟩
          have hd : |q.1.2.1 + ρ * sg| < 1 ∧ |q.1.2.2 + ρ * τ| < 1 ∧
              ((q.1.1 : M) ∈ E → 0 ≤ (q.1.2.1 + ρ * sg) + (q.1.2.2 + ρ * τ)) :=
            ⟨he.1.trans hε1, he.2.trans hε1, fun hE => by
              have := q.2.2.2 hE
              have hp' := hGE _ hqG hE
              have := mul_pos hρ (hsgE hp')
              have := mul_pos hρ (hτE hp')
              linarith⟩
          simp only [γ, dif_pos hd]
        refine mem_closure_of_tendsto (f := fun ρ => C.tube (γ ρ)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_
        · refine (C.isOpenEmbedding_tube.continuous.tendsto q).comp (tendsto_subtype_rng.2 ?_)
          refine Tendsto.congr' (hev.mono fun ρ hρ => hρ.2.2.2.symm) ?_
          exact tendsto_nhdsWithin_of_tendsto_nhds
            (Continuous.tendsto' (by fun_prop) 0 q.1 (by simp))
        · filter_upwards [hev] with ρ ⟨hρ, ha1, ha2, he⟩
          refine (hUiff (γ ρ) ((hmem _).2 ?_)).2 ?_ <;> rw [he]
          · exact ⟨hqG, abs_lt.1 ha1, abs_lt.1 ha2⟩
          · exact ⟨by nlinarith [mul_pos hρ (mul_self_pos.2 hsg)],
              by nlinarith [mul_pos hρ (mul_self_pos.2 hτ0)]⟩
    refine ⟨hWiff, (hhalf q (hsub hqB).1.1).2, ?_⟩
    rw [mem_inter_iff, hWiff, C.mem_left]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨by rw [h.1, mul_zero], h.2⟩, h.1⟩⟩
  -- one lift over each point
  have hinj : InjOn π (closure Ξ) := fun x hx x' hx' he => by
    by_cases hu : π x ∈ S
    · by_cases hboth : x ∈ G '' K ∧ x' ∈ G '' K
      · obtain ⟨⟨z, hz, rfl⟩, z', hz', rfl⟩ := hboth
        rw [hπG z hz, hπG z' hz'] at he
        rw [he]
      wlog hxK : x ∉ G '' K generalizing x x'
      · exact (this x' hx' x hx he.symm (he ▸ hu) (fun h => hboth h.symm)
          fun h => hboth ⟨not_not.1 hxK, h⟩).symm
      by_contra hne
      obtain ⟨O, O', hO, hO', hxO, hxO', hdis⟩ := t2_separation hne
      have himg : π '' (O ∩ {z | ∀ h : π z ∈ range D.collar,
          0 < a * (D.coord ⟨π z, h⟩).2 → z ∈ Ξ}) ∈ 𝓝 (π x') :=
        he ▸ hπl.isOpenMap.image_mem_nhds (Filter.inter_mem (hO.mem_nhds hxO) (hnear x hx hu hxK))
      obtain ⟨z', hz', hz'Ξ⟩ := mem_closure_iff_nhds.1 hx' _ (Filter.inter_mem (Filter.inter_mem
        (hO'.mem_nhds hxO') (hfar x' (he ▸ hu))) (hπ.continuous.continuousAt.preimage_mem_nhds
          (Filter.inter_mem himg (D.isOpenEmbedding.isOpen_range.mem_nhds
            (D.surface_subset_range (he ▸ hu))))))
      obtain ⟨⟨hz'O, hz'far⟩, ⟨z, ⟨hzO, hzΞ⟩, hzz⟩, hR⟩ := hz'
      have hzin : z ∈ Ξ := hzΞ (hzz.symm ▸ hR) (by
        have := hz'far hz'Ξ hR
        simp only [hzz]
        exact this)
      exact disjoint_left.1 hdis hzO (hinjΞ hzin hz'Ξ hzz ▸ hz'O)
    · by_cases huK : π x ∈ K
      · have hP' := hKS huK hu
        rw [hclP x hx hP', hclP x' hx' (he ▸ hP'), he]
      · refine hinjΞ ?_ ?_ he
        · exact by_contra fun h => (hΞcl x hx h).elim hu huK
        · exact by_contra fun h => (hΞcl x' hx' h).elim (he ▸ hu) (he ▸ huK)
  have hGP : ∀ y ∈ P, G y ∈ closure Ξ := fun y hy => by
    obtain ⟨x, hx, hxy⟩ := hPW hy
    have h := hclP x hx (hxy.symm ▸ hy)
    rw [hxy] at h
    exact h ▸ hx
  have hGK : ∀ z ∈ K, G z ∈ closure Ξ := fun z hz => isClosed_closure.closure_subset_iff.2
    (show G '' P ⊆ closure Ξ by rintro _ ⟨y, hy, rfl⟩; exact hGP y hy)
    (hG.image_closure (mem_image_of_mem G hz))
  refine ⟨W, hW, hWU.symm ▸ hUo, hWU.symm ▸ hUconn, ?_, hWU.symm ▸ hclU, ?_, hKW,
    hWE, fun y hy => ?_, fun s hs hsK => ?_, fun s hs => ?_, hrim, ?_⟩
  · rw [hWU]
    obtain ⟨x, -, hx⟩ := hPne y₀ (mem_pathComponentIn_self hy₀) univ univ_mem
    exact ⟨x, hx⟩
  · rw [hWU]
    exact fun u hu => not_not.1 (hUoff hu).2.2
  · obtain ⟨c, hc, hev⟩ := hPsides y hy
    refine ⟨c, hc, ?_⟩
    rw [← hclU]
    exact D'.eventually_mem_closure_iff (D'.surface_subset_range (hPTS hy).1) hc hev
  · rw [← hclU]
    exact D.eventually_mem_closure_iff (D.surface_subset_range hs.2) ha (hSside s hs hsK)
  · -- nothing of it is on the other side
    obtain ⟨O, hO, hOo, hsO⟩ := eventually_nhds_iff.1 (hneg s hs)
    filter_upwards [hOo.mem_nhds hsO] with u hu huW hR
    by_contra! hlt
    have hw : D.collar (D.coord ⟨u, hR⟩) = u := D.collar_coord _
    obtain ⟨_, ⟨hvO, w, hwneg, rfl⟩, hvU⟩ := mem_closure_iff_nhds.1 (hclU.symm ▸ huW) _
      (Filter.inter_mem (hOo.mem_nhds hu) (hw ▸ D.isOpenEmbedding.image_mem_nhds.2
        ((isOpen_lt (f := fun w : S × ℝ => a * w.2) (by fun_prop)
          (continuous_const (y := (0 : ℝ)))).mem_nhds hlt)))
    have h := hO _ hvO hvU (mem_range_self w)
    rw [show D.coord ⟨_, _⟩ = w from D.isOpenEmbedding.injective (D.collar_coord ⟨_, _⟩)] at h
    exact h.not_gt hwneg
  -- a path in the region lifts and moves into the piece
  intro z hz z' hz' η hη
  have : CompactSpace (closure Ξ) := isCompact_iff_compactSpace.1 hΞc
  have hb : Bijective fun x : closure Ξ => (⟨π x, mem_image_of_mem π x.2⟩ : W) :=
    ⟨fun x x' h => Subtype.ext (hinj x.2 x'.2 (congrArg Subtype.val h)),
      fun ⟨_, x, hx, hxu⟩ => ⟨⟨x, hx⟩, Subtype.ext hxu⟩⟩
  let e : closure Ξ ≃ₜ W := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)
    ((hπ.continuous.comp continuous_subtype_val).subtype_mk _)
  have hed : ∀ u : W, π (e.symm u) = u := fun u => congrArg Subtype.val (e.apply_symm_apply u)
  have hend : ∀ w (hw : w ∈ K), (e.symm ⟨w, hKW hw⟩ : X) = G w := fun w hw =>
    hinj (e.symm _).2 (hGK w hw) ((hed _).trans (hπG w hw).symm)
  obtain ⟨Φ, hΦ, hΦ0, hΦP, hΦpos⟩ := C.exists_push hTc hS hP
  have htrack : ∀ w ∈ K, ∃ θ : Path w (Φ (1, w)), ∀ u, θ u ∈ K := fun w hw =>
    ⟨⟨⟨fun u => Φ (u, w), hΦ.comp_continuous (by fun_prop) fun _ => ⟨trivial, hw⟩⟩, hΦ0 w, rfl⟩,
      fun u => by
        rcases u.2.1.eq_or_lt with h | h
        · show Φ (u, w) ∈ K
          rw [show u = 0 from Subtype.ext h.symm, hΦ0]
          exact hw
        · exact subset_closure (hΦpos u h w hw)⟩
  obtain ⟨θ₁, hθ₁⟩ := htrack z hz
  obtain ⟨θ₂, hθ₂⟩ := htrack z' hz'
  let ζ : Path (Φ (1, z)) (Φ (1, z')) := (θ₁.symm.trans η).trans θ₂
  have hζ : ∀ u, ζ u ∈ W := fun u => by
    simp only [ζ, Path.trans_apply, Path.symm_apply]
    split_ifs
    exacts [hKW (hθ₁ _), hη _, hKW (hθ₂ _)]
  have h1 : Φ (1, z) ∈ P := hΦpos 1 (by simp) z hz
  have h2 : Φ (1, z') ∈ P := hΦpos 1 (by simp) z' hz'
  let Γ : Path (G (Φ (1, z))) (G (Φ (1, z'))) :=
    ⟨⟨fun u => (e.symm ⟨ζ u, hζ u⟩ : X), continuous_subtype_val.comp
      (e.symm.continuous.comp (ζ.continuous.subtype_mk _))⟩,
      by simp only [ζ.source]; exact hend _ (subset_closure h1),
      by simp only [ζ.target]; exact hend _ (subset_closure h2)⟩
  obtain ⟨Γ', hΓ', hhom⟩ := hsurj _ (mem_image_of_mem G h1) _ (mem_image_of_mem G h2) Γ
  let ζ' : Path (Φ (1, z)) (Φ (1, z')) := (Γ'.map hπ.continuous).cast
    (hπG _ (subset_closure h1)).symm (hπG _ (subset_closure h2)).symm
  have hζζ' : ζ.Homotopic ζ' := by
    have h := (hhom.map (⟨π, hπ.continuous⟩ : C(X, M))).pathCast
      (hπG _ (subset_closure h1)).symm (hπG _ (subset_closure h2)).symm
    rwa [show (Γ.map hπ.continuous).cast (hπG _ (subset_closure h1)).symm
      (hπG _ (subset_closure h2)).symm = ζ from Path.ext (funext fun u => hed ⟨ζ u, hζ u⟩)] at h
  refine ⟨(θ₁.trans ζ').trans θ₂.symm, fun u => ?_, ?_⟩
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hθ₁ _
    · obtain ⟨y, hy, hye⟩ := hΓ' _
      show π (Γ' _) ∈ K
      rw [← hye, hπG y (subset_closure hy)]
      exact subset_closure hy
    · exact hθ₂ _
  · refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.eq.2 hζζ', ζ]
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]

/-- A one-sided piece whose paths between rim points are homotopic into the first surface cuts
off a compact region: the closure of a connected open set off both, one side of the piece and of
the first surface, one quadrant along the rim, in which paths between points of the closed piece
are homotopic into it. -/
theorem exists_pieceRegion {M : Type} [TopologicalSpace M] [T2Space M] [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    {S : Set M} {D' : TwoSidedCut M} (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hSinj : IsPi1Injective S)
    (hSb : ∀ s ∈ S, ∃ b ∈ manifoldBoundary 3 M, JoinedIn S s b)
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ S) {y₀ : M} (hy₀ : y₀ ∈ D'.surface \ S)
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
  obtain ⟨V⟩ := exists_pieceEnclosure hM hπ₂ C hSinj hT hTE hy₀ ha hside hpaths hz₁
  have hTc : IsClosed D'.surface := D'.isCompact.isClosed
  have hS : IsClosed D.surface := D.isCompact.isClosed
  have := hM.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := D.locallyPathConnectedSpace_surface
  have := hT.locallyPathConnectedSpace
  have hTSemb : IsOpenEmbedding
      (inclusion (sdiff_subset : D'.surface \ D.surface ⊆ D'.surface)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hS.isOpen_compl.preimage
      (continuous_subtype_val : Continuous (Subtype.val : D'.surface → M)) using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have : LocallyPathConnectedSpace ↥(D'.surface \ D.surface) := hTSemb.locallyPathConnectedSpace
  have hKS : ∀ {y}, y ∈ closure P → y ∉ D.surface → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hS ⟨hy, hyS⟩
  obtain ⟨hΞS, hfar⟩ := V.off_and_far hSb (a := a) (fun s hs => by
    by_cases hsK : s ∈ closure P
    · filter_upwards [hside ⟨s, hs, hTc.closure_subset_iff.2
        (fun y hy => (pathComponentIn_subset hy).1) hsK⟩ hsK] with u hu huK h
      by_cases huS : u ∈ D.surface
      · rw [D.collar_mem_surface_iff.1 (show D.collar ((D.coord ⟨u, h⟩).1, (D.coord ⟨u, h⟩).2) ∈
          D.surface by rw [Prod.mk.eta, D.collar_coord ⟨u, h⟩]; exact huS), mul_zero]
      · exact (hu (hKS huK huS) h).le
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hsK] with u hu huK
      exact absurd huK hu) ha
  obtain ⟨W, hW⟩ := V.exists_region hM rfl C hT hTE hy₀ hP ha hside hΞS hfar fun u hu => by
    obtain ⟨b, hb, hj⟩ := D.exists_joinedIn_boundary (n := 3) ⟨z₁, hz₁.2⟩ hSb hu
    exact ⟨b, hj, by rintro ⟨x, hx, rfl⟩; exact V.notMem_boundary x hx hb⟩
  exact ⟨W, D, a, rfl, ha, hW⟩

end Canon

end

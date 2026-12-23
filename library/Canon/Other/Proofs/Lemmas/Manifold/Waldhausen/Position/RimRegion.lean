import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Region
import Canon.Other.Proofs.Lemmas.Topology.SmallLoopsInherit

/-!
# The part of the first surface in the region of a piece

The region that a one-sided piece cuts off meets the first surface in a connected part, and every
path in the closed piece between rim points is homotopic into that part. In the covering with the
group of a component of the part, the component and the sheet over the piece enclose, mod two, the
lift of the region; so no other lift of the part lies at the sheet.

## Main results

* `Canon.locallyPathConnectedSpace_of_retraction_subset`
* `Canon.exists_path_homotopic_into_rimRegion_of_far`
* `Canon.exists_path_homotopic_into_rimRegion`
-/

noncomputable section

open Set Topology Filter Function
open scoped unitInterval Topology.Homotopy

namespace Canon

/-- A part onto which an open set of a locally path-connected set retracts is locally path
connected. -/
theorem locallyPathConnectedSpace_of_retraction_subset {M : Type*} [TopologicalSpace M]
    {T K : Set M} [LocallyPathConnectedSpace T] (hKT : K ⊆ T) {V : Set T} (hV : IsOpen V)
    (r : C(V, T)) (hKV : Subtype.val ⁻¹' K ⊆ V) (hrK : ∀ z, (r z : M) ∈ K)
    (hr : ∀ z : V, ((z : T) : M) ∈ K → r z = z) : LocallyPathConnectedSpace K :=
  have := hV.locallyPathConnectedSpace
  locallyPathConnectedSpace_of_retraction
    ⟨fun w => ⟨⟨w, hKT w.2⟩, hKV w.2⟩, by fun_prop⟩ ⟨fun z => ⟨r z, hrK z⟩, by fun_prop⟩
    fun w => Subtype.ext (by simp [hr ⟨⟨w, hKT w.2⟩, hKV w.2⟩ w.2])

/-- A covering in which a set changes only across a closed set over a region, each point of which
is joined to the start over the surface or over the piece, and whose loops at the start go into the
surface. -/
structure SheetEnclosure {M : Type} [TopologicalSpace M] (S K W : Set M) (z₁ : M) where
  /-- The space of the covering. -/
  space : Type
  /-- Its topology. -/
  [topology : TopologicalSpace space]
  /-- The covering map. -/
  proj : space → M
  /-- The start. -/
  start : space
  /-- The closed set across which the enclosed set changes. -/
  wall : Set space
  /-- The enclosed set. -/
  region : Set space
  isCoveringMap : IsCoveringMap proj
  pathConnectedSpace : PathConnectedSpace space
  proj_start : proj start = z₁
  loops : ∀ Γ : Path start start,
    ∃ Γ' : Path start start, (∀ t, proj (Γ' t) ∈ S) ∧ Γ.Homotopic Γ'
  isClosed_wall : IsClosed wall
  wall_subset : ∀ x ∈ wall, proj x ∈ W ∧
    (JoinedIn (proj ⁻¹' S) start x ∨ JoinedIn (proj ⁻¹' K) start x)
  isCompact_closure : IsCompact (closure region)
  disjoint : Disjoint region wall
  eventually_iff : ∀ x ∉ wall, ∀ᶠ w in 𝓝 x, w ∈ region ↔ x ∈ region
  notMem_boundary : ∀ x ∈ region, proj x ∉ manifoldBoundary 3 M

instance {M : Type} [TopologicalSpace M] {S K W : Set M} {z₁ : M} (V : SheetEnclosure S K W z₁) :
    TopologicalSpace V.space :=
  V.topology

/-- In the region cut off by a one-sided piece with π₁-injective closure, when each component of
the first surface has a point that is in the region only in the closed piece and enclosed sets stay
off the far side, the part of the first surface is connected and each path in the closed piece
between its rim points is homotopic into it. -/
theorem exists_path_homotopic_into_rimRegion_of_far {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) {D D' : TwoSidedCut M} {S : Set M}
    (hDS : D.surface = S) (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface)
    {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ S)
    (hP : C.IsOneSided (pathComponentIn (D'.surface \ S) y₀))
    (hKinj : IsPi1Injective (closure (pathComponentIn (D'.surface \ S) y₀)))
    {W : Set M} (hW : IsCompact W) {a : ℝ} (ha : a ≠ 0)
    (hclU : closure (W \ (S ∪ closure (pathComponentIn (D'.surface \ S) y₀))) = W)
    (hKW : closure (pathComponentIn (D'.surface \ S) y₀) ⊆ W)
    (hWE : W ∩ manifoldBoundary 3 M ⊆ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S)
    (hPside : ∀ y ∈ pathComponentIn (D'.surface \ S) y₀, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
      (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2))
    (hQside : ∀ s ∈ W ∩ S, s ∉ closure (pathComponentIn (D'.surface \ S) y₀) → ∀ᶠ u in 𝓝 s,
      (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2))
    (hrim : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ S) y₀), ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧
      ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ ((p : M) ∈ manifoldBoundary 3 M → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain S D'.surface (manifoldBoundary 3 M),
        q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
          (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
          (C.tube q ∈ closure (pathComponentIn (D'.surface \ S) y₀) ↔
            q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
          (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2))
    (hWpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ S) y₀),
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ S) y₀), ∀ η : Path z z', (∀ u, η u ∈ W) →
        ∃ θ : Path z z', (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ S) y₀)) ∧
          η.Homotopic θ)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S)
    (hmeet : ∀ s ∈ S, ∃ b, JoinedIn S s b ∧
      (b ∈ W → b ∈ closure (pathComponentIn (D'.surface \ S) y₀)))
    (hfar : ∀ V : SheetEnclosure S (closure (pathComponentIn (D'.surface \ S) y₀)) W z₁,
      ∀ q, V.proj q ∈ S → ∀ᶠ x in 𝓝 q, ∀ h : V.proj x ∈ range D.collar,
        a * (D.coord ⟨V.proj x, h⟩).2 < 0 → x ∉ V.region) :
    IsPathConnected (W ∩ S) ∧
      ∀ z ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S, ∀ θ : Path z z',
        (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ S) y₀)) →
        ∃ η : Path z z', (∀ u, η u ∈ W ∩ S) ∧ θ.Homotopic η := by
  subst hDS
  let S := D.surface
  let T := D'.surface
  let E := manifoldBoundary 3 M
  let P := pathComponentIn (T \ S) y₀
  let K := closure P
  let U := W \ (S ∪ K)
  let Q := W ∩ S
  have := hM.locallyPathConnectedSpace
  have := D.locallyPathConnectedSpace_surface
  have hlpT := hTm.locallyPathConnectedSpace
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
  have hKT : K ⊆ T := hTc.closure_subset_iff.2 fun y hy => (hPTS hy).1
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hS ⟨hy, hyS⟩
  have hKQ : ∀ {y}, y ∈ K → y ∈ S → y ∈ Q := fun {y} hy hyS => ⟨hKW hy, hyS⟩
  have hcoord : ∀ w (h : D.collar w ∈ range D.collar), D.coord ⟨_, h⟩ = w := fun w h =>
    D.isOpenEmbedding.injective (D.collar_coord ⟨_, h⟩)
  have hcoordS : ∀ {u}, u ∈ S → ∀ h : u ∈ range D.collar, (D.coord ⟨u, h⟩).2 = 0 := fun {u} hu h =>
    D.collar_mem_surface_iff.1 (by rw [Prod.mk.eta, D.collar_coord ⟨u, h⟩]; exact hu)
  -- off the rim the part is open in the first surface
  have hQopen : IsOpen (Subtype.val ⁻¹' (Q \ K) : Set S) := isOpen_iff_mem_nhds.2 fun s hs => by
    filter_upwards [continuous_subtype_val.continuousAt.eventually ((hQside s hs.1 hs.2).and
      (Filter.eventually_mem_set.2 (isClosed_closure.isOpen_compl.mem_nhds hs.2)))] with u hu
    refine ⟨⟨hu.1.2 ⟨D.surface_subset_range u.2, ?_⟩, u.2⟩, hu.2⟩
    rw [hcoordS u.2, mul_zero]
  -- the part retracts from a neighbourhood
  let R₀ : Set ↥(T ∩ S) := {p | (p : M) ∈ K}
  have hQR₀ : Q \ Subtype.val '' R₀ = Q \ K := Set.ext fun y =>
    ⟨fun h => ⟨h.1, fun hK => h.2 ⟨⟨y, hKT hK, h.1.2⟩, hK, rfl⟩⟩,
      fun h => ⟨h.1, fun ⟨p, hp, he⟩ => h.2 (he ▸ hp)⟩⟩
  obtain ⟨V, r, hV, hQV, hrQ, hr, hrR₀⟩ := C.swap.exists_retraction_of_half (K := Q)
    (fun y hy => hy.2) (R := R₀) (fun p hp => hKQ hp p.2.2) (by rw [hQR₀]; exact hQopen)
    fun p hp => by
      let p' : ↥(S ∩ T) := ⟨p, p.2.2, p.2.1⟩
      obtain ⟨G, hG, ε, hε, sg, t, -, ht, htE, hbox⟩ := hrim p' hp
      obtain ⟨G₀, hG₀G, hG₀, hpG₀⟩ := mem_nhds_iff.1 hG
      have hO : C.box G₀ (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∈ 𝓝 (p : M) := by
        rw [show (p : M) = C.tube ⟨(p', 0, 0), by simp⟩ from (C.tube_zero p').symm]
        exact C.isOpenEmbedding_tube.image_mem_nhds.2 (IsOpen.mem_nhds
          ((hG₀.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val)
          ⟨hpG₀, ⟨neg_neg_of_pos hε, hε⟩, neg_neg_of_pos hε, hε⟩)
      obtain ⟨G₁, -, hG₁c, hpG₁, ε₁, hε₁, hε₁1, hnhds, hsub⟩ := C.swap.exists_box p hO
      have hin : ∀ q, C.swap.tube q ∈ C.swap.box G₁ (Ioo (-ε₁) ε₁ ×ˢ Ioo (-ε₁) ε₁) →
          (SideCrossing.swapDomain q).1.1 ∈ G ∧ |q.1.2.2| < ε ∧ |q.1.2.1| < ε := fun q hq => by
        obtain ⟨h1, h2, h3⟩ := C.tube_mem_box.1 (hsub hq)
        exact ⟨hG₀G h1, abs_lt.2 h2, abs_lt.2 h3⟩
      refine ⟨G₁, hG₁c, hpG₁, fun p₁ hp₁ => ?_, ε₁, t, hε₁, ht, fun he => (htE he).2, hnhds,
        fun q hq => ?_⟩
      · have h0 := C.swap.tube_mem_box (q := ⟨(p₁, 0, 0), by simp⟩) (G := G₁)
          (J := Ioo (-ε₁) ε₁ ×ˢ Ioo (-ε₁) ε₁) |>.2
          ⟨hp₁, ⟨neg_neg_of_pos hε₁, hε₁⟩, neg_neg_of_pos hε₁, hε₁⟩
        obtain ⟨h1, h2, h3⟩ := hin _ h0
        have h := (hbox (SideCrossing.swapDomain _) h1 h2 h3).2.1.2
          ⟨rfl, le_of_eq (mul_zero sg).symm⟩
        show (p₁ : M) ∈ K
        rw [← C.swap.tube_zero p₁]
        exact h
      · obtain ⟨h1, h2, h3⟩ := hin q hq
        exact (hbox (SideCrossing.swapDomain q) h1 h2 h3).2.2
  have hQlp : LocallyPathConnectedSpace Q :=
    locallyPathConnectedSpace_of_retraction_subset (fun y hy => hy.2) hV r hQV hrQ hr
  -- a component of the part
  let R := pathComponentIn Q z₁
  have hz₁Q : z₁ ∈ Q := hKQ hz₁.1 hz₁.2
  have hz₁R : z₁ ∈ R := mem_pathComponentIn_self hz₁Q
  have hRQ : R ⊆ Q := pathComponentIn_subset
  have hcomp : ∀ x, IsClopen (Subtype.val ⁻¹' pathComponentIn Q x : Set Q) := fun x => by
    by_cases hx : x ∈ Q
    · convert IsClopen.pathComponent (⟨x, hx⟩ : Q) using 1
      exact Set.ext fun w => (joinedIn_iff_joined (F := Q) (x := x) (y := w) hx w.2).trans Iff.rfl
    · convert isClopen_empty using 1
      exact Set.eq_empty_iff_forall_notMem.2 fun w hw => hx hw.source_mem
  have hQc : IsCompact Q := hW.inter_right hS
  have hRc : IsCompact R := by
    have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
    have h := (hcomp z₁).1.isCompact.image (continuous_subtype_val (p := (· ∈ Q)))
    rwa [Subtype.image_preimage_coe, inter_eq_right.2 hRQ] at h
  have hRpc : IsPathConnected R := isPathConnected_pathComponentIn hz₁Q
  -- it retracts from a neighbourhood
  let V' : Set S := Subtype.val '' {z : V | (⟨r z, hrQ z⟩ : Q) ∈ (Subtype.val ⁻¹' R : Set Q)}
  have hV' : IsOpen V' := hV.isOpenEmbedding_subtypeVal.isOpenMap _
    ((hcomp z₁).2.preimage ((continuous_subtype_val.comp r.continuous).subtype_mk _))
  have hV'V : V' ⊆ V := fun z ⟨w, _, hw⟩ => hw ▸ w.2
  have hV'R : ∀ z : V', (r ⟨z, hV'V z.2⟩ : M) ∈ R := fun z => by
    obtain ⟨w, hw, hwz⟩ := z.2
    rw [show (⟨z, hV'V z.2⟩ : V) = w from Subtype.ext hwz.symm]
    exact hw
  let r' : C(V', S) := r.comp ⟨fun z => ⟨z, hV'V z.2⟩, by fun_prop⟩
  have hRV' : Subtype.val ⁻¹' R ⊆ V' := fun z hz =>
    ⟨⟨z, hQV (hRQ hz)⟩, show ((r ⟨z, hQV (hRQ hz)⟩ : S) : M) ∈ R from
      (hr ⟨z, hQV (hRQ hz)⟩ (hRQ hz)).symm ▸ hz, rfl⟩
  have hr'id : ∀ z : V', ((z : S) : M) ∈ R → r' z = z := fun z hz =>
    hr ⟨z, hV'V z.2⟩ (hRQ hz)
  have hr'F : ∀ z : V', ((z : S) : M) ∉ R \ (R ∩ K) → (r' z : M) ∈ R ∩ K := fun z hz => by
    refine ⟨hV'R z, ?_⟩
    by_cases hzQ : ((z : S) : M) ∈ Q \ K
    · have h := hV'R z
      rw [show r ⟨z, hV'V z.2⟩ = z from hr ⟨z, hV'V z.2⟩ hzQ.1] at h
      exact absurd ⟨h, fun hh => hzQ.2 hh.2⟩ hz
    · obtain ⟨p, hp, hpe⟩ := hrR₀ ⟨z, hV'V z.2⟩ (hQR₀.symm ▸ hzQ)
      show (r ⟨z, hV'V z.2⟩ : M) ∈ K
      rw [← hpe]
      exact hp
  have hRlp : LocallyPathConnectedSpace R :=
    locallyPathConnectedSpace_of_retraction_subset (fun y hy => (hRQ hy).2) hV' r' hRV' hV'R hr'id
  -- the covering of the component
  obtain ⟨X, _, π, G, hπ, _, _, hXm, hXπ₂, hXbd, hG, hπG, hsurj⟩ :=
    hM.exists_pieceCover hπ₂ hRpc (K := R) subset_rfl (Φ := fun w => w.2) continuousOn_snd
      (fun x => rfl) (fun _ x hx => hx) fun x hx => hx
  obtain ⟨VK, rK, hVK, hKVK, hrKK, hrK, -⟩ := C.exists_retraction hTc hS hP
  have hKlp : LocallyPathConnectedSpace K :=
    locallyPathConnectedSpace_of_retraction_subset hKT hVK rK hKVK hrKK hrK
  have hqK : G z₁ ∈ π ⁻¹' K := show π (G z₁) ∈ K by rw [hπG z₁ hz₁R]; exact hz₁.1
  set A := pathComponentIn (π ⁻¹' K) (G z₁)
  have hAc : IsClosed A := isClosed_pathComponentIn_preimage hπ isClosed_closure hqK
  have hApc : IsPathConnected A := isPathConnected_pathComponentIn hqK
  have hAK : A ⊆ π ⁻¹' K := pathComponentIn_subset
  have hlift : ∀ z (hz : z ∈ R ∩ K) (Γ : Path (G z₁) (G z)), (∀ u, Γ u ∈ G '' R) →
      ∃ Γ' : Path (G z₁) (G z), (∀ u, Γ' u ∈ π ⁻¹' K) ∧ Γ.Homotopic Γ' := fun z hz Γ hΓ => by
    let η : Path z₁ z := (Γ.map hπ.continuous).cast (hπG z₁ hz₁R).symm (hπG z hz.1).symm
    obtain ⟨θ, hθ, hh⟩ := hWpaths z₁ hz₁.1 z hz.2 η fun u => by
      obtain ⟨y, hy, hye⟩ := hΓ u
      show π (Γ u) ∈ W
      rw [← hye, hπG y hy]
      exact (hRQ hy).1
    exact hπ.exists_path_homotopic_preimage Γ (θ.cast (hπG z₁ hz₁R) (hπG z hz.1)) hθ
      (by convert hh.pathCast (hπG z₁ hz₁R) (hπG z hz.1) using 1; exact Path.ext rfl)
  have hFA : ∀ z ∈ R ∩ K, G z ∈ A := fun z hz => by
    obtain ⟨η, hη⟩ := hRpc.joinedIn z₁ hz₁R z hz.1
    obtain ⟨Γ', hΓ', -⟩ := hlift z hz
      ⟨⟨fun u => G (η u), hG.comp_continuous η.continuous hη⟩, by simp, by simp⟩
      fun u => mem_image_of_mem G (hη u)
    exact ⟨Γ', hΓ'⟩
  have hsurjA : Surjective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) ⟨G z₁, mem_pathComponentIn_self hqK⟩) :=
    fun γ => by
    obtain ⟨Γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective γ
    obtain ⟨Γ₀, hΓ₀, hh₀⟩ :=
      hsurj _ (mem_image_of_mem G hz₁R) _ (mem_image_of_mem G hz₁R) Γ
    obtain ⟨Γ', hΓ', hh'⟩ := hlift z₁ ⟨hz₁R, hz₁.1⟩ Γ₀ hΓ₀
    have hΓA : ∀ u, Γ' u ∈ A := fun u => by
      refine ⟨(Γ'.subpath 0 u).cast Γ'.source.symm rfl, fun v => ?_⟩
      obtain ⟨w, -, hw⟩ := (Path.range_subpath Γ' 0 u) ▸ mem_range_self (f := Γ'.subpath 0 u) v
      exact (hw ▸ hΓ' w :)
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      ⟨⟨fun u => ⟨Γ' u, hΓA u⟩, Γ'.continuous.subtype_mk _⟩, Subtype.ext Γ'.source,
        Subtype.ext Γ'.target⟩),
      Path.Homotopic.Quotient.eq.2 ((hh₀.trans hh').symm)⟩
  have hbd : ∀ y : S, y ∈ manifoldBoundary 2 S → (y : M) ∈ R → (y : M) ∈ R ∩ K := fun y hy hyR => by
    refine ⟨hyR, (hWE ⟨(hRQ hyR).1, ?_⟩).1⟩
    have h := (mem_manifoldBoundary_iff_of_isOpenEmbedding (n := 3) D.isOpenEmbedding (y, 0)).2
    rw [D.collar_zero] at h
    exact h ((hSm.mem_manifoldBoundary_prod_real_iff (p := (y, 0))).2 hy)
  have hRK : R \ (R ∩ K) = R \ K := sdiff_self_inter
  have hRopen : IsOpen (Subtype.val ⁻¹' (R \ K) : Set S) := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨Z, hZ, hZR⟩ := (mem_nhds_subtype Q ⟨(s : M), hRQ hs.1⟩ _).1
      ((hcomp z₁).2.mem_nhds hs.1)
    filter_upwards [hQopen.mem_nhds (show s ∈ Subtype.val ⁻¹' (Q \ K) from ⟨hRQ hs.1, hs.2⟩),
      continuous_subtype_val.continuousAt.preimage_mem_nhds hZ] with u hu huZ
    exact ⟨hZR (show (⟨(u : M), hu.1⟩ : Q) ∈ Subtype.val ⁻¹' Z from huZ), hu.2⟩
  obtain ⟨Δ, Cc, hCc, hΔC, hΔdis, hΔloc, hflip⟩ := exists_pieceParity hXm hXπ₂ (K := R) (F := R ∩ K)
    hSm hRc (fun y hy => (hRQ hy).2) (by rw [hRK]; exact hRopen) hbd hV' hRV' hV'R hr'id hr'F
    hG hπG hAc hApc hFA (fun z hz h => hz.2 ⟨hz.1, by
      have h' := hAK h
      rwa [mem_preimage, hπG z hz.1] at h'⟩)
    ⟨injective_map_pathComponentIn hπ hKinj hqK, hsurjA⟩
  set Sig := G '' R ∪ A
  have hSig : IsClosed Sig := ((hRc.image_of_continuousOn hG).isClosed).union hAc
  have hSigπ : ∀ {x}, x ∈ Sig → π x ∈ (R ∪ K) ∧ π x ∈ W := fun {x} hx => by
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · rw [hπG y hy]; exact ⟨.inl hy, (hRQ hy).1⟩
    · exact ⟨.inr (hAK hx), hKW (hAK hx)⟩
  have hΔo : IsOpen Δ := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hΔloc x (disjoint_left.1 hΔdis hx)] with w hw using hw.2 hx
  have hconst : ∀ {Z : Set X}, IsPreconnected Z → (∀ x ∈ Z, x ∉ Sig) → (Z ∩ Δ).Nonempty → Z ⊆ Δ :=
    fun {Z} hZ hZs hne => hZ.subset_left_of_subset_union hΔo (v := {x | x ∉ Sig ∧ x ∉ Δ})
      (isOpen_iff_mem_nhds.2 fun x hx => by
        filter_upwards [hΔloc x hx.1, hSig.isOpen_compl.mem_nhds hx.1] with w hw hws
        exact ⟨hws, fun h => hx.2 (hw.1 h)⟩)
      (disjoint_left.2 fun x hx h => h.2 hx)
      (fun x hx => (em (x ∈ Δ)).imp id fun h => ⟨hZs x hx, h⟩) hne
  -- the far side has no point of the enclosed set
  have hfar := hfar
    { space := X, proj := π, start := G z₁, wall := Sig, region := Δ, isCoveringMap := hπ,
      pathConnectedSpace := inferInstance, proj_start := hπG z₁ hz₁R,
      loops := fun Γ => by
        obtain ⟨Γ', hΓ', hh⟩ := hsurj _ (mem_image_of_mem G hz₁R) _ (mem_image_of_mem G hz₁R) Γ
        refine ⟨Γ', fun t => ?_, hh⟩
        obtain ⟨w, hw, hwe⟩ : ∃ w ∈ R, G w = Γ' t := hΓ' t
        rw [← hwe, hπG w hw]
        exact (hRQ hw).2
      isClosed_wall := hSig,
      wall_subset := fun x hx => ⟨(hSigπ hx).2, by
        rcases hx with ⟨w, hw, rfl⟩ | hx
        · obtain ⟨η, hη⟩ := hRpc.joinedIn z₁ hz₁R w hw
          exact .inl ⟨⟨⟨fun u => G (η u), hG.comp_continuous η.continuous hη⟩, by simp, by simp⟩,
            fun u => show π (G (η u)) ∈ S by rw [hπG _ (hη u)]; exact (hRQ (hη u)).2⟩
        · exact .inr hx⟩,
      isCompact_closure := hCc.of_isClosed_subset isClosed_closure
        (hCc.isClosed.closure_subset_iff.2 fun x hx => (hΔC hx).1),
      disjoint := hΔdis, eventually_iff := hΔloc,
      notMem_boundary := fun x hx h => (hΔC hx).2 ((hXbd x).2 h) }
  dsimp only at hfar
  -- small parts of the region at the piece are connected
  have hbasis : ∀ k ∈ K, ∀ O ∈ 𝓝 k, ∃ N ⊆ O, N ∈ 𝓝 k ∧ IsPreconnected (N ∩ U) := by
    intro k hk O hO
    by_cases hkS : k ∈ S
    · let p : ↥(S ∩ T) := ⟨k, hkS, hKT hk⟩
      obtain ⟨G', hG', ε, hε, sg, t, hsg, ht, -, hbox⟩ := hrim p hk
      obtain ⟨G₀, hG₀G, hG₀, hpG₀⟩ := mem_nhds_iff.1 hG'
      have hO' : C.box G₀ (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∈ 𝓝 k := by
        rw [show k = C.tube ⟨(p, 0, 0), by simp⟩ from (C.tube_zero p).symm]
        exact C.isOpenEmbedding_tube.image_mem_nhds.2 (IsOpen.mem_nhds
          ((hG₀.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val)
          ⟨hpG₀, ⟨neg_neg_of_pos hε, hε⟩, neg_neg_of_pos hε, hε⟩)
      obtain ⟨G₁, -, hG₁c, -, ε₁, -, -, hnhds, hsub⟩ := C.exists_box p (Filter.inter_mem hO hO')
      refine ⟨_, fun y hy => (hsub hy).1, hnhds, ?_⟩
      rw [show C.box G₁ (Ioo (-ε₁) ε₁ ×ˢ Ioo (-ε₁) ε₁) ∩ U = C.box G₁
        ((Ioo (-ε₁) ε₁ ∩ {x | 0 < sg * x}) ×ˢ (Ioo (-ε₁) ε₁ ∩ {y | 0 < t * y})) from ?_]
      · exact C.isPreconnected_box hG₁c
          (((convex_Ioo _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
            (LinearMap.mulLeft ℝ sg))).prod
          ((convex_Ioo _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ t))))
      have hiff : ∀ q, C.tube q ∈ C.box G₁ (Ioo (-ε₁) ε₁ ×ˢ Ioo (-ε₁) ε₁) →
          (C.tube q ∈ U ↔ 0 < sg * q.1.2.1 ∧ 0 < t * q.1.2.2) := fun q hq => by
        obtain ⟨h1, h2, h3⟩ := C.tube_mem_box.1 (hsub hq).2
        obtain ⟨hqW, hqK, -⟩ := hbox q (hG₀G h1) (abs_lt.2 h2) (abs_lt.2 h3)
        constructor
        · rintro ⟨hw, hn⟩
          have ha' : q.1.2.1 ≠ 0 := fun h => hn (.inl ((C.mem_left q).2 h))
          obtain ⟨h4, h5⟩ := hqW.1 hw
          exact ⟨h4.lt_of_ne (mul_ne_zero hsg ha').symm,
            h5.lt_of_ne (mul_ne_zero ht fun h => hn (.inr (hqK.2 ⟨h, h4⟩))).symm⟩
        · rintro ⟨h4, h5⟩
          refine ⟨hqW.2 ⟨h4.le, h5.le⟩, fun h => h.elim (fun h => ?_) fun h => ?_⟩
          · rw [(C.mem_left q).1 h, mul_zero] at h4
            exact h4.false
          · rw [(hqK.1 h).1, mul_zero] at h5
            exact h5.false
      ext y
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hqU⟩
        obtain ⟨h4, h5⟩ := (hiff q (C.tube_mem_box.2 hq)).1 hqU
        exact C.tube_mem_box.2 ⟨hq.1, ⟨hq.2.1, h4⟩, hq.2.2, h5⟩
      · rintro ⟨q, ⟨hqG, ⟨hq1, h4⟩, hq2, h5⟩, rfl⟩
        exact ⟨C.tube_mem_box.2 ⟨hqG, hq1, hq2⟩,
          (hiff q (C.tube_mem_box.2 ⟨hqG, hq1, hq2⟩)).2 ⟨h4, h5⟩⟩
    · have hkP : k ∈ P := hKS hk hkS
      obtain ⟨c, hc, hev⟩ := hPside k hkP
      obtain ⟨Z, hZ, hZP⟩ := (mem_nhds_subtype T ⟨k, (hPTS hkP).1⟩ _).1
        ((SideCrossing.isOpen_piece (y₀ := y₀) hS).mem_nhds
          (show (⟨k, (hPTS hkP).1⟩ : T) ∈ _ from hkP))
      have hcc : ∀ w (h : D'.collar w ∈ range D'.collar), D'.coord ⟨_, h⟩ = w := fun w h =>
        D'.isOpenEmbedding.injective (D'.collar_coord ⟨_, h⟩)
      have hev' : ∀ᶠ u in 𝓝 k,
          (u ∈ U ↔ ∃ h : u ∈ range D'.collar, 0 < c * (D'.coord ⟨u, h⟩).2) := by
        filter_upwards [hev, hS.isOpen_compl.mem_nhds hkS, hZ,
          D'.isOpenEmbedding.isOpen_range.mem_nhds (D'.surface_subset_range (hPTS hkP).1)]
          with u hu huS huZ huR
        obtain ⟨w, rfl⟩ := huR
        constructor
        · rintro ⟨hw, hn⟩
          obtain ⟨hR, h⟩ := hu.1 hw
          rw [hcc] at h
          refine ⟨hR, ?_⟩
          rw [hcc]
          refine h.lt_of_ne (mul_ne_zero hc fun h0 => hn (.inr ?_)).symm
          exact subset_closure (hZP (show (⟨D'.collar w, (D'.collar_mem_surface_iff
            (s := w.1) (t := w.2)).2 h0⟩ : T) ∈ Subtype.val ⁻¹' Z from huZ))
        · rintro ⟨hR, h⟩
          rw [hcc] at h
          refine ⟨hu.2 ⟨hR, by rw [hcc]; exact h.le⟩, fun h' => h'.elim (fun h' => huS h') fun h' =>
            ?_⟩
          rw [show w.2 = 0 from (D'.collar_mem_surface_iff (s := w.1)).1 (hKT h'), mul_zero] at h
          exact h.false
      exact D'.exists_preconnected_side (hPTS hkP).1 hev' hO
  have hUclK : ∀ k ∈ K, ∀ O ∈ 𝓝 k, (O ∩ U).Nonempty := fun k hk O hO =>
    mem_closure_iff_nhds.1 (show k ∈ closure U from hclU.symm ▸ hKW hk) O hO
  have hUSig : ∀ {x}, π x ∈ U → x ∉ Sig := fun {x} hx h =>
    (hSigπ h).1.elim (fun h => hx.2 (.inl (hRQ h).2)) fun h => hx.2 (.inr h)
  -- the side of the region at the sheet over the piece is the same all along
  let Good : X → Prop := fun x => ∀ᶠ x' in 𝓝 x, π x' ∈ U → x' ∈ Δ
  have hgood : ∀ x, π x ∈ K → ∀ O ∈ 𝓝 x, ∃ N ⊆ O, N ∈ 𝓝 x ∧
      IsPreconnected (N ∩ π ⁻¹' U) := fun x hx O hO => by
    obtain ⟨e, hxe, he⟩ := hπ.isLocalHomeomorph x
    have hO' : e '' (e.source ∩ interior O) ∈ 𝓝 (π x) := by
      rw [he]
      exact (e.isOpen_image_of_subset_source (e.open_source.inter isOpen_interior)
        inter_subset_left).mem_nhds ⟨x, ⟨hxe, mem_interior_iff_mem_nhds.2 hO⟩, rfl⟩
    obtain ⟨N, hNO, hN, hNc⟩ := hbasis _ hx _ hO'
    have hNt : N ⊆ e.target := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := hNO hy
      exact e.map_source hw.1
    refine ⟨e.symm '' N, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hNO hy
      rw [e.left_inv hw.1]
      exact interior_subset hw.2
    · refine mem_of_superset (inter_mem (e.open_source.mem_nhds hxe)
        (hπ.continuous.continuousAt.preimage_mem_nhds hN)) fun x' hx' => ⟨π x', hx'.2, ?_⟩
      rw [he]
      exact e.left_inv hx'.1
    · have : e.symm '' N ∩ π ⁻¹' U = e.symm '' (N ∩ U) := by
        ext y
        constructor
        · rintro ⟨⟨u, hu, rfl⟩, hyU⟩
          rw [mem_preimage, he, e.right_inv (hNt hu)] at hyU
          exact ⟨u, ⟨hu, hyU⟩, rfl⟩
        · rintro ⟨u, hu, rfl⟩
          refine ⟨⟨u, hu.1, rfl⟩, ?_⟩
          rw [mem_preimage, he, e.right_inv (hNt hu.1)]
          exact hu.2
      rw [this]
      exact hNc.image _ (e.continuousOn_symm.mono fun u hu => hNt hu.1)
  have hUnear : ∀ x, π x ∈ K → ∀ O ∈ 𝓝 x, (O ∩ π ⁻¹' U).Nonempty := fun x hx O hO => by
    obtain ⟨_, ⟨x', hx', rfl⟩, hu⟩ :=
      hUclK _ hx _ (hπ.isLocalHomeomorph.isOpenMap.image_mem_nhds hO)
    exact ⟨x', hx', hu⟩
  have hGoodA : ∀ x ∈ A, Good (G z₁) → Good x := by
    classical
    intro x hx hbase
    have hc : ContinuousOn (fun x => decide (Good x)) A := fun x₀ hx₀ => by
      obtain ⟨N, -, hN, hNc⟩ := hgood x₀ (hAK hx₀) univ univ_mem
      refine (continuousWithinAt_const (b := decide (Good x₀))).congr_of_eventuallyEq ?_ rfl
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_mem_nhds_iff.2 hN)] with x' hx' hx'N
      refine decide_eq_decide.2 ?_
      by_cases hmeet : (N ∩ π ⁻¹' U ∩ Δ).Nonempty
      · have hsub := hconst hNc (fun y hy => hUSig hy.2) hmeet
        exact iff_of_true (mem_of_superset hx'N fun y hy hyU => hsub ⟨hy, hyU⟩)
          (mem_of_superset hN fun y hy hyU => hsub ⟨hy, hyU⟩)
      · refine iff_of_false (fun h => hmeet ?_) fun h => hmeet ?_
        · obtain ⟨y, hy, hyU⟩ := hUnear x' (hAK hx') _ (Filter.inter_mem hx'N h)
          exact ⟨y, ⟨hy.1, hyU⟩, hy.2 hyU⟩
        · obtain ⟨y, hy, hyU⟩ := hUnear x₀ (hAK hx₀) _ (Filter.inter_mem hN h)
          exact ⟨y, ⟨hy.1, hyU⟩, hy.2 hyU⟩
    have h := hApc.isConnected.isPreconnected.constant hc hx (mem_pathComponentIn_self hqK)
    exact decide_eq_decide.1 h |>.2 hbase
  -- at a point of the part off the rim both sides come near
  have hnearQ : ∀ z ∈ K ∩ S, ∀ O ∈ 𝓝 z, ∃ s ∈ O, s ∈ Q ∧ s ∉ K := fun z hz O hO => by
    let p : ↥(S ∩ T) := ⟨z, hz.2, hKT hz.1⟩
    obtain ⟨G', hG', ε, hε, sg, t, -, ht, htE, hbox⟩ := hrim p hz.1
    classical
    let γ : ℝ → SideCrossingDomain S T E := fun ρ =>
      if hρ : |(0 : ℝ)| < 1 ∧ |ρ * t| < 1 ∧ ((p : M) ∈ E → 0 ≤ 0 + ρ * t) then
        ⟨(p, 0, ρ * t), hρ⟩ else ⟨(p, 0, 0), by simp⟩
    have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
        (γ ρ).1 = (p, 0, ρ * t) ∧ |ρ * t| < ε ∧ 0 < ρ * t * t := by
      have e1 : ∀ᶠ ρ in 𝓝 (0 : ℝ), |ρ * t| < min ε 1 :=
        (isOpen_lt (f := fun ρ : ℝ => |ρ * t|) (by fun_prop) continuous_const).mem_nhds
          (by simp [hε])
      filter_upwards [self_mem_nhdsWithin, e1.filter_mono nhdsWithin_le_nhds]
        with ρ (hρ : 0 < ρ) h1
      have hd : |(0 : ℝ)| < 1 ∧ |ρ * t| < 1 ∧ ((p : M) ∈ E → 0 ≤ 0 + ρ * t) :=
        ⟨by simp, h1.trans_le (min_le_right _ _),
          fun he => by linarith [mul_pos hρ (htE he).2]⟩
      refine ⟨by simp only [γ, dif_pos hd], h1.trans_le (min_le_left _ _), ?_⟩
      rw [mul_assoc]
      exact mul_pos hρ (mul_self_pos.2 ht)
    have hlim : Tendsto (fun ρ => C.tube (γ ρ)) (𝓝[>] 0) (𝓝 z) := by
      rw [show z = C.tube ⟨(p, 0, 0), by simp⟩ from (C.tube_zero p).symm]
      refine (C.isOpenEmbedding_tube.continuous.tendsto _).comp (tendsto_subtype_rng.2 ?_)
      refine Tendsto.congr' (hev.mono fun ρ hρ => hρ.1.symm) ?_
      exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) 0 _ (by simp))
    obtain ⟨ρ, hρO, hρ, h1, h2⟩ := ((hlim.eventually_mem hO).and hev).exists
    have h := hbox (γ ρ) (by rw [hρ]; exact mem_of_mem_nhds hG')
      (by rw [hρ]; simpa using hε) (by rw [hρ]; exact h1)
    refine ⟨_, hρO, h.2.2.2 ⟨by rw [hρ], by rw [hρ]; linarith⟩, fun hK => ?_⟩
    obtain ⟨h3, -⟩ := h.2.1.1 hK
    rw [hρ] at h3
    rw [show ρ * t = 0 from h3, zero_mul] at h2
    exact h2.false
  have hboth : ∀ s ∈ Q, s ∉ K → ∀ O ∈ 𝓝 s, ∃ v ∈ O, ∃ w ∈ O, v ∈ U ∧
      (∃ h : v ∈ range D.collar, 0 < a * (D.coord ⟨v, h⟩).2) ∧
      ∃ h : w ∈ range D.collar, a * (D.coord ⟨w, h⟩).2 < 0 := fun s hs hsK O hO => by
    have hlim : Tendsto (fun ρ : ℝ => D.collar (⟨s, hs.2⟩, ρ * a)) (𝓝 0) (𝓝 s) :=
      Continuous.tendsto' (D.isOpenEmbedding.continuous.comp (by fun_prop)) 0 _
        (by simpa using D.collar_zero ⟨s, hs.2⟩)
    obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually
      ((Filter.eventually_mem_set.2 hO).and
      ((hQside s hs hsK).and (isClosed_closure.isOpen_compl.eventually_mem hsK))))
    obtain ⟨hvO, hvW, hvK⟩ := hδO (y := δ / 2) (by simp [abs_of_pos hδ, hδ])
    obtain ⟨hwO, -, -⟩ := hδO (y := -(δ / 2)) (by simp [abs_of_pos hδ, hδ])
    have hpos : 0 < a * (δ / 2 * a) := by nlinarith [mul_self_pos.2 ha]
    refine ⟨_, hvO, _, hwO, ⟨hvW.2 ⟨mem_range_self _, by rw [hcoord]; exact hpos.le⟩,
      fun h => h.elim (fun h => ?_) hvK⟩, ⟨mem_range_self _, by rw [hcoord]; exact hpos⟩,
      mem_range_self _, by rw [hcoord]; nlinarith⟩
    rw [show δ / 2 * a = 0 from D.collar_mem_surface_iff.1 h, mul_zero] at hpos
    exact hpos.false
  -- at the start the region is in the enclosed set
  have hstart : Good (G z₁) := by
    obtain ⟨N, -, hN, hNc⟩ := hgood _ hqK univ univ_mem
    have hGN : ∀ᶠ s in 𝓝[R] z₁, G s ∈ interior N :=
      (hG z₁ hz₁R).tendsto.eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hN))
    rw [eventually_nhdsWithin_iff] at hGN
    obtain ⟨ZR, hZR, hZRR⟩ := (mem_nhds_subtype Q ⟨z₁, hz₁Q⟩ _).1
      ((hcomp z₁).2.mem_nhds (show (⟨z₁, hz₁Q⟩ : Q) ∈ Subtype.val ⁻¹' R from hz₁R))
    obtain ⟨s, ⟨hsN, hsZ⟩, hsQ, hsK⟩ := hnearQ z₁ hz₁ _ (Filter.inter_mem hGN hZR)
    have hsR : s ∈ R := hZRR (show (⟨s, hsQ⟩ : Q) ∈ Subtype.val ⁻¹' ZR from hsZ)
    have hsi : (⟨s, hsQ.2⟩ : S) ∈ manifoldInterior 2 S :=
      not_not.1 fun h => hsK ((hbd ⟨s, hsQ.2⟩ h hsR).2)
    obtain ⟨e, hqe, he⟩ := hπ.isLocalHomeomorph (G s)
    have hGe : ∀ᶠ v in 𝓝[R] s, G v ∈ e.source :=
      (hG s hsR).tendsto.eventually (e.open_source.mem_nhds hqe)
    rw [eventually_nhdsWithin_iff] at hGe
    obtain ⟨Z₀, hZ₀, hZ₀R⟩ := (mem_nhds_subtype S ⟨s, hsQ.2⟩ _).1
      (hRopen.mem_nhds (show (⟨s, hsQ.2⟩ : S) ∈ Subtype.val ⁻¹' (R \ K) from ⟨hsR, hsK⟩))
    obtain ⟨φ, hsφ, hφO, hφ⟩ := D.exists_flatChart ⟨s, hsQ.2⟩ hsi
      (O := (e.target ∩ Kᶜ ∩ Z₀) ∩ {v | v ∈ R → G v ∈ e.source})
      (Filter.inter_mem (Filter.inter_mem (Filter.inter_mem
        (e.open_target.mem_nhds (show s ∈ e.target by
          have := e.map_source hqe
          rwa [← he, hπG s hsR] at this))
        (isClosed_closure.isOpen_compl.mem_nhds hsK)) hZ₀) hGe)
    have hψs : ∀ x, x ∈ (e.trans φ).source ↔ x ∈ e.source ∧ π x ∈ φ.source := fun x => by
      rw [he]; rfl
    have hψa : ∀ x, (e.trans φ) x = φ (π x) := fun x => by rw [he]; rfl
    have hqψ : G s ∈ (e.trans φ).source := (hψs _).2 ⟨hqe, by rw [hπG s hsR]; exact hsφ⟩
    have hRφ : ∀ v ∈ φ.source, v ∈ S → v ∈ R := fun v hv hvS =>
      (hZ₀R (show (⟨v, hvS⟩ : S) ∈ Subtype.val ⁻¹' Z₀ from (hφO hv).1.2)).1
    obtain ⟨Uf, hUf, hUflip⟩ := hflip s (by rw [hRK]; exact ⟨hsR, hsK⟩) (e.trans φ) hqψ
      fun x hx => by
        rw [hψa]
        obtain ⟨hxe, hxφ⟩ := (hψs x).1 hx
        rw [← (hφ _ hxφ).1]
        refine ⟨fun h => ?_, fun h => .inl ⟨π x, hRφ _ hxφ h, ?_⟩⟩
        · exact (hSigπ h).1.elim (fun h => (hRQ h).2) fun h => absurd h (hφO hxφ).1.1.2
        · have hR' := hRφ _ hxφ h
          exact e.injOn ((hφO hxφ).2 hR') hxe (by rw [← he, hπG _ hR'])
    have himg : π '' (interior Uf ∩ interior N ∩ (e.trans φ).source ∩
        {x | ∀ h : π x ∈ range D.collar, a * (D.coord ⟨π x, h⟩).2 < 0 → x ∉ Δ}) ∈ 𝓝 s := by
      have := hπ.isLocalHomeomorph.isOpenMap.image_mem_nhds (Filter.inter_mem
        (Filter.inter_mem (Filter.inter_mem (interior_mem_nhds.2 hUf)
          (isOpen_interior.mem_nhds (hsN hsR))) ((e.trans φ).open_source.mem_nhds hqψ))
        (hfar (G s) (by rw [hπG s hsR]; exact hsQ.2)))
      rwa [hπG s hsR] at this
    obtain ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, hvU, ⟨hvR, hvpos⟩, hwR, hwneg⟩ :=
      hboth s hsQ hsK _ himg
    obtain ⟨⟨⟨hvUf, hvN⟩, hvφ⟩, -⟩ := hv
    obtain ⟨⟨⟨hwUf, -⟩, hwφ⟩, hwfar⟩ := hw
    obtain ⟨h', hh⟩ := (hφ _ ((hψs v).1 hvφ).2).2
    have hv0 : (e.trans φ) v 0 = (D.coord ⟨π v, hvR⟩).2 := by rw [hψa, hh]
    obtain ⟨h'', hh'⟩ := (hφ _ ((hψs w).1 hwφ).2).2
    have hw0 : (e.trans φ) w 0 = (D.coord ⟨π w, hwR⟩).2 := by rw [hψa, hh']
    have hwΔ : w ∉ Δ := hwfar hwR hwneg
    have hvΔ : v ∈ Δ := by
      rcases ha.lt_or_gt with han | hap
      · have h := hUflip w (interior_subset hwUf) v (interior_subset hvUf)
          (by rw [hw0]; nlinarith) (by rw [hv0]; nlinarith)
        exact not_not.1 fun hv => hwΔ (h.2 hv)
      · have h := hUflip v (interior_subset hvUf) w (interior_subset hwUf)
          (by rw [hv0]; nlinarith) (by rw [hw0]; nlinarith)
        exact h.2 hwΔ
    have hsub := hconst hNc (fun y hy => hUSig hy.2) ⟨v, ⟨interior_subset hvN, hvU⟩, hvΔ⟩
    exact mem_of_superset hN fun y hy hyU => hsub ⟨hy, hyU⟩
  -- so at the sheet over the piece no other lift of the part
  have hclaim : ∀ q ∈ A, π q ∈ S → q ∈ G '' R := fun q hqA hqS => by
    by_contra hq
    have hO := Filter.inter_mem (Filter.inter_mem (hGoodA q hqA hstart)
      (eventually_eventually_nhds.2 (hfar q hqS)))
      ((hRc.image_of_continuousOn hG).isClosed.isOpen_compl.mem_nhds hq)
    obtain ⟨_, ⟨x, hx, rfl⟩, hxQ, hxK⟩ := hnearQ (π q) ⟨hAK hqA, hqS⟩ _
      (hπ.isLocalHomeomorph.isOpenMap.image_mem_nhds (interior_mem_nhds.2 hO))
    have hxS : x ∉ Sig := fun h => h.elim (interior_subset hx).2 fun h => hxK (hAK h)
    obtain ⟨_, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, hvU, -, hwR, hwneg⟩ := hboth (π x) hxQ hxK _
      (hπ.isLocalHomeomorph.isOpenMap.image_mem_nhds (Filter.inter_mem
        (isOpen_interior.mem_nhds hx) (hΔloc x hxS)))
    have hvΔ : v ∈ Δ := (interior_subset hv.1).1.1 hvU
    have hwΔ : w ∉ Δ := (interior_subset hw.1).1.2.self_of_nhds hwR hwneg
    exact hwΔ (hw.2.2 (hv.2.1 hvΔ))
  -- the closed piece is path connected
  obtain ⟨Φ, hΦ, hΦ0, hΦP, hΦpos⟩ := C.exists_push hTc hS hP
  have hKjoin : ∀ k ∈ K, JoinedIn K k (Φ (1, k)) ∧ Φ (1, k) ∈ P := fun k hk =>
    ⟨⟨⟨⟨fun u => Φ (u, k), hΦ.comp_continuous (by fun_prop) fun _ => ⟨trivial, hk⟩⟩, hΦ0 k, rfl⟩,
      fun u => by
        rcases u.2.1.eq_or_lt with h | h
        · show Φ (u, k) ∈ K
          rw [show u = 0 from Subtype.ext h.symm, hΦ0]
          exact hk
        · exact subset_closure (hΦpos u h k hk)⟩, hΦpos 1 (by simp) k hk⟩
  have hKpc : ∀ k ∈ K, ∀ k' ∈ K, JoinedIn K k k' := fun k hk k' hk' =>
    ((hKjoin k hk).1.trans (((isPathConnected_pathComponentIn hy₀).joinedIn _ (hKjoin k hk).2 _
      (hKjoin k' hk').2).mono subset_closure)).trans (hKjoin k' hk').1.symm
  have hrimR : ∀ z ∈ K ∩ S, z ∈ R := fun z hz => by
    obtain ⟨q, hq, hj⟩ := hπ.exists_joinedIn_preimage (x := G z₁)
      ((hπG z₁ hz₁R).symm ▸ hKpc z₁ hz₁.1 z hz.1)
    obtain ⟨y, hy, hye⟩ := hclaim q hj (hq.symm ▸ hz.2)
    rw [← hq, ← hye, hπG y hy]
    exact hy
  refine ⟨⟨z₁, hz₁Q, fun {s} hs => ?_⟩, fun z hz z' hz' θ hθ => ?_⟩
  · -- each component of the part meets the piece
    by_contra hsR
    have hno : ∀ y ∈ pathComponentIn Q s, y ∉ K := fun y hy hyK =>
      hsR ((hrimR y ⟨hyK, (pathComponentIn_subset hy).2⟩).trans hy.symm)
    obtain ⟨b, ⟨γ, hγ⟩, hb⟩ := hmeet s hs.2
    let γ' : I → S := fun u => ⟨γ u, hγ u⟩
    have hγc : Continuous γ' := γ.continuous.subtype_mk _
    have hcl : IsClopen (Subtype.val ⁻¹' pathComponentIn Q s : Set S) := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
      · have : CompactSpace Q := isCompact_iff_compactSpace.1 hQc
        have h := ((hcomp s).1.isCompact.image (continuous_subtype_val (p := (· ∈ Q)))).isClosed
        rw [Subtype.image_preimage_coe, inter_eq_right.2 pathComponentIn_subset] at h
        exact h.preimage continuous_subtype_val
      · obtain ⟨Z, hZ, hZc⟩ := (mem_nhds_subtype Q ⟨(u : M), pathComponentIn_subset hu⟩ _).1
          ((hcomp s).2.mem_nhds hu)
        filter_upwards [hQopen.mem_nhds (show u ∈ Subtype.val ⁻¹' (Q \ K) from
          ⟨pathComponentIn_subset hu, hno _ hu⟩),
          continuous_subtype_val.continuousAt.preimage_mem_nhds hZ] with v hv hvZ
        exact hZc (show (⟨(v : M), hv.1⟩ : Q) ∈ Subtype.val ⁻¹' Z from hvZ)
    have hall := (isPreconnected_univ (α := I)).subset_isClopen (hcl.preimage hγc)
      ⟨0, trivial, show (γ 0 : M) ∈ _ by rw [γ.source]; exact mem_pathComponentIn_self hs⟩
    have hb' : b ∈ pathComponentIn Q s := γ.target ▸ hall (mem_univ 1)
    exact hno b hb' (hb (pathComponentIn_subset hb').1)
  · have hzR := hrimR z hz
    have hz'R := hrimR z' hz'
    obtain ⟨Γ, hΓ, hΓ0⟩ := hπ.exists_path_lifts θ (G z)
      (θ.source.trans (hπG z hzR).symm)
    have hΓπ : ∀ u, π (Γ u) = θ u := fun u => congrFun hΓ u
    have hend : Γ 1 = G z' := by
      have hA : Γ 1 ∈ A := (hFA z ⟨hzR, hz.1⟩).trans
        ⟨⟨Γ, hΓ0, rfl⟩, fun u => show π (Γ u) ∈ K from (hΓπ u).symm ▸ hθ u⟩
      obtain ⟨y, hy, hye⟩ := hclaim _ hA (by rw [hΓπ, θ.target]; exact hz'.2)
      have hyz : y = z' := by rw [← hπG y hy, hye, hΓπ, θ.target]
      rw [← hye, hyz]
    let Λ : Path (G z) (G z') := ⟨Γ, hΓ0, hend⟩
    obtain ⟨Λ', hΛ', hh⟩ := hsurj _ (mem_image_of_mem G hzR) _ (mem_image_of_mem G hz'R) Λ
    refine ⟨(Λ'.map hπ.continuous).cast (hπG z hzR).symm (hπG z' hz'R).symm, fun u => ?_, ?_⟩
    · obtain ⟨y, hy, hye⟩ := hΛ' u
      show π (Λ' u) ∈ Q
      rw [← hye, hπG y hy]
      exact hRQ hy
    · have h := (hh.map (⟨π, hπ.continuous⟩ : C(X, M))).pathCast (hπG z hzR).symm (hπG z' hz'R).symm
      rwa [show (Λ.map hπ.continuous).cast (hπG z hzR).symm (hπG z' hz'R).symm = θ from
        Path.ext (funext hΓπ)] at h

/-- In the region cut off by a one-sided piece with π₁-injective closure, the part of the first
surface is connected and each path in the closed piece between its rim points is homotopic into
it. -/
theorem exists_path_homotopic_into_rimRegion {M : Type} [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) {D D' : TwoSidedCut M} {S : Set M}
    (hDS : D.surface = S) (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hSm : IsTopologicalManifoldWithBoundary 2 S)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hSb : ∀ s ∈ S, ∃ b ∈ manifoldBoundary 3 M, JoinedIn S s b) {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ S)
    (hP : C.IsOneSided (pathComponentIn (D'.surface \ S) y₀))
    (hKinj : IsPi1Injective (closure (pathComponentIn (D'.surface \ S) y₀)))
    {W : Set M} (hW : IsCompact W) {a : ℝ} (ha : a ≠ 0)
    (hclU : closure (W \ (S ∪ closure (pathComponentIn (D'.surface \ S) y₀))) = W)
    (hKW : closure (pathComponentIn (D'.surface \ S) y₀) ⊆ W)
    (hWE : W ∩ manifoldBoundary 3 M ⊆ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S)
    (hPside : ∀ y ∈ pathComponentIn (D'.surface \ S) y₀, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
      (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2))
    (hQside : ∀ s ∈ W ∩ S, s ∉ closure (pathComponentIn (D'.surface \ S) y₀) → ∀ᶠ u in 𝓝 s,
      (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2))
    (hWside : ∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ W → ∀ h : u ∈ range D.collar,
      0 ≤ a * (D.coord ⟨u, h⟩).2)
    (hrim : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ S) y₀), ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧
      ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ ((p : M) ∈ manifoldBoundary 3 M → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain S D'.surface (manifoldBoundary 3 M),
        q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
          (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
          (C.tube q ∈ closure (pathComponentIn (D'.surface \ S) y₀) ↔
            q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
          (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2))
    (hWpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ S) y₀),
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ S) y₀), ∀ η : Path z z', (∀ u, η u ∈ W) →
        ∃ θ : Path z z', (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ S) y₀)) ∧
          η.Homotopic θ)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S) :
    IsPathConnected (W ∩ S) ∧
      ∀ z ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S, ∀ θ : Path z z',
        (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ S) y₀)) →
        ∃ η : Path z z', (∀ u, η u ∈ W ∩ S) ∧ θ.Homotopic η := by
  subst hDS
  refine exists_path_homotopic_into_rimRegion_of_far hM hπ₂ rfl C hSm hTm hy₀ hP hKinj hW ha hclU
    hKW hWE hPside hQside hrim hWpaths hz₁ (fun s hs => ?_) fun V q hqS => ?_
  · obtain ⟨b, hb, hj⟩ := hSb s hs
    exact ⟨b, hj, fun hbW => (hWE ⟨hbW, hb⟩).1⟩
  revert q hqS
  obtain ⟨X, π, x₁, Sig, Δ, hπ, _, -, -, hSig, hwall, -, hdis, hΔloc, hΔE⟩ := V
  intro q hqS
  dsimp only at hqS ⊢
  have hΔo : IsOpen Δ := isOpen_iff_mem_nhds.2 fun x hx => by
    filter_upwards [hΔloc x (disjoint_left.1 hdis hx)] with w hw using hw.2 hx
  filter_upwards [hπ.continuous.continuousAt.eventually
    (D.exists_joinedIn_boundary_of_side hSb hWside hqS)] with x hx hR hneg hxΔ
  obtain ⟨b, hb, hj⟩ := hx hR hneg
  obtain ⟨y, hy, δ, hδ⟩ := hπ.exists_joinedIn_preimage hj
  have hsub : range δ ⊆ Δ := (isPreconnected_range δ.continuous).subset_left_of_subset_union hΔo
    (v := {x | x ∉ Sig ∧ x ∉ Δ}) (isOpen_iff_mem_nhds.2 fun x hx => by
      filter_upwards [hΔloc x hx.1, hSig.isOpen_compl.mem_nhds hx.1] with w hw hws
      exact ⟨hws, fun h => hx.2 (hw.1 h)⟩)
    (disjoint_left.2 fun x hx h => h.2 hx) (by
      rintro _ ⟨u, rfl⟩
      exact (em (δ u ∈ Δ)).imp id fun h => ⟨fun h' => hδ u (.inr (hwall _ h').1), h⟩)
    ⟨_, ⟨0, δ.source⟩, hxΔ⟩
  exact hΔE y (hsub ⟨1, δ.target⟩) (hy.symm ▸ hb)

end Canon

end

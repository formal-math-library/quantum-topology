import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.EnclosedSet
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RimRegion
import Canon.Other.Proofs.Lemmas.Topology.UniversalCover

/-!
# The part of the first surface in the region of a piece, in a closed manifold

In a closed manifold the loops of the covering of the part fix the edge of the surface, and the
sheet over the piece lies at that edge or at its end on the side of the region. So the enclosed set
stays off the far side, and the part is connected and receives the paths of the closed piece.

## Main results

* `Canon.exists_path_homotopic_into_rimRegion_closed`
-/

noncomputable section

open Set Topology Filter Function MulAction
open scoped unitInterval Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

/-- In a closed manifold, in the region cut off from a connected π₁-injective surface that is no
sphere by a one-sided piece whose paths between rim points are homotopic into it, the part of the
surface is connected and each such path is homotopic into it. -/
theorem exists_path_homotopic_into_rimRegion_closed {M : Type} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    (hM : manifoldInterior 3 M = univ)
    (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) {D D' : TwoSidedCut M} {S : Set M}
    (hDS : D.surface = S) (C : SideCrossing S D'.surface (manifoldBoundary 3 M))
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface)
    [ConnectedSpace S] (hS : manifoldInterior 2 S = univ) (hSinj : IsPi1Injective S)
    (hsph : IsEmpty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ S)
    (hP : C.IsOneSided (pathComponentIn (D'.surface \ S) y₀))
    (hKinj : IsPi1Injective (closure (pathComponentIn (D'.surface \ S) y₀)))
    {W : Set M} (hW : IsCompact W) {a : ℝ} (ha : a ≠ 0)
    (hclU : closure (W \ (S ∪ closure (pathComponentIn (D'.surface \ S) y₀))) = W)
    (hKW : closure (pathComponentIn (D'.surface \ S) y₀) ⊆ W)
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ S) y₀) ∩ S, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ S) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ S) ∧ θ.Homotopic η)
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
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have hSm := isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hS
  have := hMm.locallyPathConnectedSpace
  have := hSm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have : PathConnectedSpace D.surface := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hWE : W ∩ manifoldBoundary 3 M ⊆
      closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface :=
    fun x hx => absurd hx.2 (not_not.2 (hM ▸ mem_univ x))
  refine exists_path_homotopic_into_rimRegion_of_far hMm hπ₂ rfl C hSm hTm hy₀ hP hKinj hW ha hclU
    hKW hWE hPside hQside hrim hWpaths hz₁ (fun s hs => ⟨z₁, ?_, fun _ => hz₁.1⟩) fun V => ?_
  · exact ((isPathConnected_iff_pathConnectedSpace.2 inferInstance).joinedIn s hs z₁ hz₁.2)
  obtain ⟨X, π, x₁, Sig, Δ, hπ, _, hx₁, hloop, hSig, hwall, hΔc, hdis, hΔloc, -⟩ := V
  subst hx₁
  dsimp only
  set S := D.surface
  set T := D'.surface
  set P := pathComponentIn (T \ S) y₀
  set K := closure P
  have : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isLocalHomeomorph
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  have hSc : IsClosed S := D.isCompact.isClosed
  have hTc : IsClosed T := D'.isCompact.isClosed
  have hlpT := hTm.locallyPathConnectedSpace
  have hTSemb : IsOpenEmbedding (inclusion (sdiff_subset : T \ S ⊆ T)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hSc.isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M))
      using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  have : LocallyPathConnectedSpace ↥(T \ S) := hTSemb.locallyPathConnectedSpace
  have hPTS : P ⊆ T \ S := pathComponentIn_subset
  have hPS : ∀ {y}, y ∈ P → y ∈ Sᶜ := fun hy => (hPTS hy).2
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hSc ⟨hy, hyS⟩
  have hπc := hπ.continuous
  set e₀ : Piece (π x₁) S := Piece.of hz₁.2 (qmk (Path.refl _))
  -- loops of the covering are loops of the surface
  have hsplit : ∀ {x} (Γ ω : Path x₁ x), ∃ η : Path (π x₁) (π x₁), (∀ t, η t ∈ S) ∧
      qmk (Γ.map hπc) = (qmk η).trans (qmk (ω.map hπc)) := fun {x} Γ ω => by
    obtain ⟨Γ', hΓ', hh⟩ := hloop (Γ.trans ω.symm)
    refine ⟨Γ'.map hπc, hΓ', ?_⟩
    rw [← Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)]
    show _ = (qmk ((Γ.trans ω.symm).map hπc)).trans _
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have hofS : ∀ {u} (hu : u ∈ S) (η : Path (π x₁) u), (∀ t, η t ∈ S) →
      Piece.of hu (qmk η) = e₀ := fun hu η hη => by
    refine Eq.trans ?_ (Piece.of_trans hz₁.2 hu (qmk (Path.refl _)) η hη)
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  have hedge : ∀ x ∈ Sig, ∀ (h : π x ∈ S) (Γ : Path x₁ x),
      Piece.of h (qmk (Γ.map hπc)) = e₀ := fun x hx h Γ => by
    obtain ⟨ω, η', hη', hωη⟩ : ∃ (ω : Path x₁ x) (η' : Path (π x₁) (π x)), (∀ t, η' t ∈ S) ∧
        qmk (ω.map hπc) = qmk η' := by
      rcases (hwall x hx).2 with ⟨ω, hω⟩ | ⟨ω, hω⟩
      · exact ⟨ω, ω.map hπc, hω, rfl⟩
      · obtain ⟨η, hη, hh⟩ :=
          hpaths _ hz₁ _ ⟨by simpa using hω 1, h⟩ (ω.map hπc) hω
        exact ⟨ω, η, hη, Path.Homotopic.Quotient.eq.2 hh⟩
    obtain ⟨η, hη, hΓ⟩ := hsplit Γ ω
    rw [hΓ, hωη, Piece.of_trans hz₁.2 h _ η' hη']
    exact hofS hz₁.2 η hη
  have hloops : ∀ Γ : Path x₁ x₁,
      (FundamentalGroup.fromPath (qmk (Γ.map hπc))) • e₀ = e₀ := fun Γ => by
    refine (inv_smul_eq_iff.1 ?_).symm
    rw [Piece.smul_of, inv_inv, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    obtain ⟨Γ', hΓ', hh⟩ := hloop Γ
    show Piece.of hz₁.2 (qmk (Γ.map hπc)) = e₀
    rw [Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)]
    exact hofS hz₁.2 (Γ'.map hπc) hΓ'
  -- a short path from the start into the piece along the region
  obtain ⟨Φ, hΦ, hΦ0, -, hΦpos⟩ := C.exists_push hTc hSc hP
  let χ : C(I, M) := ⟨fun s => Φ (s, π x₁), hΦ.comp_continuous (by fun_prop)
    fun _ => ⟨trivial, hz₁.1⟩⟩
  have hχK : ∀ s, χ s ∈ K := fun s => by
    rcases s.2.1.eq_or_lt with h | h
    · show Φ (s, π x₁) ∈ K
      rw [show s = 0 from Subtype.ext h.symm, hΦ0]
      exact hz₁.1
    · exact subset_closure (hΦpos s h _ hz₁.1)
  have hχ0 : χ 0 = π x₁ := hΦ0 _
  obtain ⟨t₁, ht₁, hnear⟩ : ∃ t₁ : I, 0 < (t₁ : ℝ) ∧ ∀ s ≤ t₁, χ s ∈ range D.collar ∧
      (χ s ∈ W → ∀ h : χ s ∈ range D.collar, 0 ≤ a * (D.coord ⟨χ s, h⟩).2) := by
    have hev : ∀ᶠ s in 𝓝 (0 : I), χ s ∈ range D.collar ∧
        (χ s ∈ W → ∀ h : χ s ∈ range D.collar, 0 ≤ a * (D.coord ⟨χ s, h⟩).2) :=
      (χ.continuous.tendsto' 0 _ hχ0).eventually ((Filter.eventually_mem_set.2
        (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range hz₁.2))).and
        (hWside _ hz₁.2))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨⟨min (r / 2) 1, le_min (half_pos hr).le zero_le_one, min_le_right _ _⟩,
      lt_min (half_pos hr) one_pos, fun s hs => hr' ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [Set.Icc.coe_zero, sub_zero, abs_of_nonneg s.2.1]
    exact ((Subtype.coe_le_coe.2 hs).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  set y := χ t₁
  have hy : y ∈ P := hΦpos t₁ ht₁ _ hz₁.1
  have hyR : y ∈ range D.collar := (hnear t₁ le_rfl).1
  have hpos : 0 < a * (D.coord ⟨y, hyR⟩).2 :=
    ((hnear t₁ le_rfl).2 (hKW (subset_closure hy)) hyR).lt_of_ne (Ne.symm (mul_ne_zero ha fun h =>
      hPS hy (by rw [← show _ = y from D.collar_coord ⟨y, hyR⟩, ← Prod.mk.eta (p := D.coord _)]
                 exact D.collar_mem_surface_iff.2 h)))
  let δ : Path (π x₁) y :=
    ⟨χ.comp ⟨fun u => t₁ * u, by fun_prop⟩, by simpa using hχ0, by simp [y]⟩
  have hδR : ∀ u, δ u ∈ range D.collar := fun u =>
    (hnear (t₁ * u) (Subtype.coe_le_coe.1 (mul_le_of_le_one_right t₁.2.1 u.2.2))).1
  have hδv : ∀ q : Quotient (π x₁) (π x₁),
      Piece.of (W := Sᶜ) (hPS hy) (q.trans (qmk δ)) = D.side ha (Piece.of hz₁.2 q) := fun q => by
    have key : ∀ {u : M} (hu : u ∈ Sᶜ) (he : u = D.collar ((D.coord ⟨y, hyR⟩).1,
        (D.coord ⟨y, hyR⟩).2)) (η : Path (π x₁) u), (∀ t, η t ∈ range D.collar) →
        Piece.of hu (q.trans (qmk η)) = D.side ha (Piece.of hz₁.2 q) := by
      rintro _ hu rfl η hη
      exact D.of_trans_collar hz₁.2 ha
        (fun h => by rw [h, mul_zero] at hpos; exact hpos.false) hpos η hη q
    exact key _ (D.collar_coord ⟨y, hyR⟩).symm _ hδR
  have hvertex : ∀ x ∈ Sig, ∀ (h : π x ∉ S) (Γ : Path x₁ x),
      Piece.of (W := Sᶜ) h (qmk (Γ.map hπc)) = D.side ha e₀ := fun x hx h Γ => by
    rcases (hwall x hx).2 with ⟨ω, hω⟩ | ⟨ω, hω⟩
    · exact absurd (by simpa using hω 1) h
    obtain ⟨η, hη, hΓ⟩ := hsplit Γ ω
    obtain ⟨ρ, hρ⟩ := (isPathConnected_pathComponentIn hy₀).joinedIn y hy (π x)
      (hKS (by simpa using hω 1) h)
    obtain ⟨η', hη', hh⟩ := hpaths _ hz₁ _ hz₁ ((ω.map hπc).trans (δ.trans ρ).symm) fun t => by
      simp only [Path.trans_apply, Path.symm_apply, comp_apply]
      split_ifs
      exacts [hω _, hχK _, subset_closure (hρ _)]
    have hωe : qmk (ω.map hπc) = ((qmk η').trans (qmk δ)).trans (qmk ρ) := by
      rw [← Path.Homotopic.Quotient.eq.2 hh]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rw [hΓ, hωe, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      Piece.of_trans (W := Sᶜ) (hPS hy) h _ ρ fun t => hPS (hρ t), hδv,
      Piece.of_trans hz₁.2 hz₁.2 (qmk η) η' hη', hofS hz₁.2 η hη]
  obtain ⟨-, hfar⟩ := D.enclosed_at_vertex hloc hπ ha (D.exists_adj_ne hM hS hSinj hsph) hloops hΔc
    hdis hSig hΔloc hedge hvertex
  intro q hq
  filter_upwards [hfar q hq] with x hx hR hneg hxΔ
  exact (hx hxΔ hR).not_gt hneg

end Canon

end

import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Planar

/-!
# Regions of a surface with connected edge and liftable circle maps are discs

A region is covered by finitely many patch discs. Cut along the chords of a circle transverse to
its edge, it falls into pieces with fewer meeting points; a piece inside the circle lies in one
patch, a piece outside is covered by fewer discs, and two discs along a chord lie in one patch.

## Main results

* `IsRegion.isClosedDisc`: in a surface without compact pieces every region is a closed disc.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {S Ω C : Set V} {φ₁ : SurfacePatch S} {r : ℝ}

omit [FiniteDimensional ℝ V] in
/-- A connected set off the circle of a patch is inside it or off the closed disc. -/
lemma subset_image_ball_or_disjoint {T : Set V} (hT : IsPreconnected T) (hTS : T ⊆ S)
    (hTΓ : Disjoint T (φ₁ '' sphere 0 r)) :
    T ⊆ φ₁ '' ball 0 r ∨ Disjoint T (φ₁ '' closedBall 0 r) := by
  obtain ⟨O, hO, hOeq⟩ := φ₁.exists_open_image (ball 0 r) isOpen_ball
  by_cases hne : (T ∩ φ₁ '' ball 0 r).Nonempty
  · refine .inl fun x hx => by_contra fun hxI => ?_
    have hcov : T ⊆ O ∪ (φ₁ '' closedBall 0 r)ᶜ := fun y hy => by
      by_cases hyD : y ∈ φ₁ '' closedBall 0 r
      · obtain ⟨z, hz, rfl⟩ := hyD
        rw [← ball_union_sphere] at hz
        rcases hz with hz | hz
        · exact .inl (hOeq.subset (mem_image_of_mem _ hz)).2
        · exact absurd (mem_image_of_mem φ₁ hz) (disjoint_left.1 hTΓ hy)
      · exact .inr hyD
    have hxD : x ∉ φ₁ '' closedBall 0 r := fun hxD => (hcov hx).elim
      (fun hxO => hxI (hOeq.symm.subset ⟨hTS hx, hxO⟩)) fun h => h hxD
    obtain ⟨y, hy, hyO, hyD⟩ := hT O (φ₁ '' closedBall 0 r)ᶜ hO
      ((isCompact_closedBall _ _).image φ₁.continuous).isClosed.isOpen_compl hcov
      (hne.mono fun y hy => ⟨hy.1, (hOeq.subset hy.2).2⟩) ⟨x, hx, hxD⟩
    exact hyD (image_mono ball_subset_closedBall (hOeq.symm.subset ⟨hTS hy, hyO⟩))
  · refine .inr (disjoint_left.2 fun x hx hxD => ?_)
    obtain ⟨z, hz, rfl⟩ := hxD
    rw [← ball_union_sphere] at hz
    rcases hz with hz | hz
    · exact hne ⟨_, hx, mem_image_of_mem _ hz⟩
    · exact disjoint_left.1 hTΓ hx (mem_image_of_mem _ hz)

namespace IsSplit

variable {A B : Set V} {σ : SurfacePatch S}

/-- A capped side has fewer meeting points with a transverse circle that crosses the chord. -/
lemma ncard_lt_and_transversal (hs : IsSplit Ω A B σ) (hσ : IsChordPatch Ω C σ)
    (h : IsRegion S Ω C) (hΓ : ∀ z, σ z ∈ φ₁ '' sphere 0 r ↔ z.re = 0)
    (ht : IsTransversal C φ₁ r) :
    (capEdge σ C A ∩ φ₁ '' sphere 0 r).ncard < (C ∩ φ₁ '' sphere 0 r).ncard ∧
      IsTransversal (capEdge σ C A) φ₁ r := by
  have hsub := capEdge_inter_subset (C := C) (A := A) hΓ
  refine ⟨ncard_lt_ncard ?_ (h.finite_inter_of_transversal ht),
    ht.of_eventually (fun x hx => (hsub hx).1.1) fun x hx => ?_⟩
  · refine ssubset_iff_of_subset (hsub.trans Set.sdiff_subset) |>.2
      ⟨σ 0, ⟨(hσ.mem_boundary_iff 0).2 (by simp), (hΓ 0).2 (by simp)⟩,
        fun hmem => (hsub hmem).2 (mem_range_self 0)⟩
  · rcases hx.1 with hxA | ⟨z, hz, rfl⟩
    · exact (hs.eventually_capSide_iff hσ h hxA.1.2 hxA.2).mono fun y hy => hy.2
    · exact absurd (mem_range_self z) (hsub hx).2

end IsSplit

/-- The induction over the meeting points with one circle. -/
lemma isClosedDisc_of_crossings (hS : IsSmoothSurface S)
    (hplanar : ∀ {Ω C : Set V}, IsRegion S Ω C → ∀ φ : SurfacePatch S, C ⊆ range φ →
      IsClosedDisc S Ω C)
    (φ₁ : SurfacePatch S) (hr : 0 < r) {P : Set V}
    (hout : ∀ {Ω C : Set V}, IsRegion S Ω C → Ω ⊆ P → Disjoint Ω (φ₁ '' closedBall 0 r) →
      IsClosedDisc S Ω C) :
    ∀ (k : ℕ) (Ω C : Set V), IsRegion S Ω C → Ω ⊆ P → IsTransversal C φ₁ r →
      (C ∩ φ₁ '' sphere 0 r).ncard = k →
      ((C ∩ φ₁ '' sphere 0 r).Nonempty ∨ C ⊆ φ₁ '' ball 0 r ∨
        Disjoint Ω (φ₁ '' closedBall 0 r)) → IsClosedDisc S Ω C := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Ω C h hP ht hk hinv
    rcases hinv with hne | hin | hdis
    rotate_left
    · exact hplanar h φ₁ (hin.trans (image_subset_range _ _))
    · exact hout h hP hdis
    obtain ⟨σ, hσ, hΓ, hleft, hright⟩ := h.exists_chord hS hr ht hne
    obtain ⟨A, B, hs⟩ := h.exists_split hσ
    set τ := σ.comp isPlaneEmbedding_stripFlip
    have h₁ := hs.isRegion_capSide hσ h
    have h₂ := hs.flip.isRegion_capSide hσ.flip h
    have hΓτ : ∀ z, τ z ∈ φ₁ '' sphere 0 r ↔ z.re = 0 := fun z => by
      rw [SurfacePatch.comp_apply, hΓ, stripFlip_re, neg_eq_zero]
    obtain ⟨hlt₁, ht₁⟩ := hs.ncard_lt_and_transversal hσ h hΓ ht
    obtain ⟨hlt₂, ht₂⟩ := hs.flip.ncard_lt_and_transversal hσ.flip h hΓτ ht
    have htip : capFun ⟨capTip, 1 / 2⟩ = 0 := capFun_tip
    have hd₁ : IsClosedDisc S (capSide σ A) (capEdge σ C A) := by
      refine ih _ (hk ▸ hlt₁) _ _ h₁ ((Set.sdiff_subset (s := A)).trans
        (hs.left_subset.trans hP)) ht₁ rfl ((em _).imp_right fun hempty => .inl ?_)
      refine (subset_image_ball_or_disjoint h₁.isConnected_boundary.isPreconnected
        (h₁.boundary_subset.trans h₁.subset) (disjoint_iff_inter_eq_empty.2
          (not_nonempty_iff_eq_empty.1 hempty))).resolve_right fun hdis => ?_
      exact disjoint_left.1 hdis (IsSplit.mem_capEdge_iff.2 htip)
        (image_mono ball_subset_closedBall (hleft _ (by linarith [capTip_mem.2] : capTip < 0)))
    have hd₂ : IsClosedDisc S (capSide τ B) (capEdge τ C B) := by
      refine ih _ (hk ▸ hlt₂) _ _ h₂ ((Set.sdiff_subset (s := B)).trans
        (hs.flip.left_subset.trans hP)) ht₂ rfl ((em _).imp_right fun hempty => .inr ?_)
      have hCD : Disjoint (capEdge τ C B) (φ₁ '' closedBall 0 r) := by
        refine (subset_image_ball_or_disjoint h₂.isConnected_boundary.isPreconnected
          (h₂.boundary_subset.trans h₂.subset) (disjoint_iff_inter_eq_empty.2
            (not_nonempty_iff_eq_empty.1 hempty))).resolve_left fun hsub => ?_
        refine hright (stripFlip ⟨capTip, 1 / 2⟩) ?_ (image_mono ball_subset_closedBall
          (hsub (IsSplit.mem_capEdge_iff.2 htip)))
        rw [stripFlip_re]
        show (0 : ℝ) < -capTip
        linarith [capTip_mem.2]
      refine ((h₂.subset_or_disjoint ((convex_closedBall (0 : ℂ) r).isPreconnected.image _
        φ₁.continuous.continuousOn) (image_subset_iff.2 fun z _ => φ₁.mem z)
        hCD.symm).resolve_left fun hsub => ?_).symm
      have hp := (hsub (image_mono ball_subset_closedBall
        (hleft ⟨-1 / 4, 1 / 2⟩ (by norm_num)))).1
      have := ((hs.mem_right_iff _).1 hp).1
      norm_num at this
    obtain ⟨θ, hθ⟩ := hs.exists_patch_of_discs hS h rfl hd₁ hd₂
    exact hplanar h θ (h.boundary_subset.trans hθ)

/-- A region covered by finitely many discs of patches is a disc, if every region with edge in one
patch is one. -/
lemma isClosedDisc_of_cover (hS : IsSmoothSurface S)
    (hplanar : ∀ {Ω C : Set V}, IsRegion S Ω C → ∀ φ : SurfacePatch S, C ⊆ range φ →
      IsClosedDisc S Ω C) :
    ∀ (n : ℕ) (ψ : Fin n → SurfacePatch S) (Ω C : Set V), IsRegion S Ω C →
      Ω ⊆ ⋃ i, ψ i '' closedBall 0 1 → IsClosedDisc S Ω C := by
  intro n
  induction n with
  | zero =>
    intro ψ Ω C h hcov
    obtain ⟨x, hx⟩ := h.isConnected.nonempty
    exact Fin.elim0 (mem_iUnion.1 (hcov hx)).choose
  | succ n ih =>
    intro ψ Ω C h hcov
    obtain ⟨x, hxC⟩ := h.isConnected_boundary.nonempty
    obtain ⟨i, hxi⟩ := mem_iUnion.1 (hcov (h.boundary_subset hxC))
    obtain ⟨r, hr, ht⟩ := h.exists_transversal (ψ i)
    have hle : ψ i '' closedBall 0 1 ⊆ ψ i '' closedBall 0 r :=
      image_mono (closedBall_subset_closedBall hr.1.le)
    refine isClosedDisc_of_crossings hS hplanar (ψ i) (by linarith [hr.1])
      (P := ⋃ j, ψ j '' closedBall 0 1) (fun {Ω' C'} h' hP hdis => ?_) _ Ω C h hcov ht rfl
      ((em _).imp_right fun hempty => .inl ?_)
    · refine ih (fun j => ψ (i.succAbove j)) Ω' C' h' fun y hy => ?_
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hP hy)
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq fun hji : j = i =>
        disjoint_left.1 hdis hy (hle (hji ▸ hj))
      exact mem_iUnion.2 ⟨j', hj⟩
    · exact (subset_image_ball_or_disjoint h.isConnected_boundary.isPreconnected
        (h.boundary_subset.trans h.subset) (disjoint_iff_inter_eq_empty.2
          (not_nonempty_iff_eq_empty.1 hempty))).resolve_right fun hdis =>
        disjoint_left.1 hdis hxC (hle hxi)

omit [FiniteDimensional ℝ V] in
/-- Every compact subset of a smooth surface is covered by finitely many patch discs. -/
lemma exists_cover (hS : IsSmoothSurface S) {K : Set V} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ (n : ℕ) (ψ : Fin n → SurfacePatch S), K ⊆ ⋃ i, ψ i '' closedBall 0 1 := by
  have key : ∀ x : K, ∃ (φ : SurfacePatch S) (O : Set V), IsOpen O ∧ (x : V) ∈ O ∧
      S ∩ O ⊆ φ '' closedBall 0 1 := fun x => by
    obtain ⟨φ, z₀, hz₀⟩ := hS x (hKS x.2)
    have hemb : IsPlaneEmbedding fun z : ℂ => z + z₀ := .of_leftInverse
      (contDiff_id.add contDiff_const) (g := fun z => z - z₀)
      (fun _ => differentiableAt_id.sub_const z₀) fun z => add_sub_cancel_right z z₀
    obtain ⟨O, hO, hOeq⟩ := (φ.comp hemb).exists_open_image (ball 0 1) isOpen_ball
    refine ⟨φ.comp hemb, O, hO, (hOeq.subset ⟨0, mem_ball_self one_pos, ?_⟩).2,
      hOeq.symm.subset.trans (image_mono ball_subset_closedBall)⟩
    rw [← hz₀]
    exact congrArg φ (zero_add z₀)
  choose φ O hO hxO hOsub using key
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover O hO fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  refine ⟨T.card, fun i => φ (T.equivFin.symm i), fun x hx => ?_⟩
  obtain ⟨y, hyT, hxy⟩ := mem_iUnion₂.1 (hT hx)
  exact mem_iUnion.2 ⟨T.equivFin ⟨y, hyT⟩, by simpa using hOsub y ⟨hKS hx, hxy⟩⟩

/-- In a surface without compact pieces, a compact connected piece with connected smooth edge on
which every map to the circle lifts to the line is a smooth closed disc. -/
theorem IsRegion.isClosedDisc (h : IsRegion S Ω C) (hS : IsSmoothSurface S)
    (hopen : ∀ K ⊆ S, IsCompact K → K.Nonempty → ∃ x ∈ K, K ∉ 𝓝[S] x) :
    IsClosedDisc S Ω C := by
  obtain ⟨n, ψ, hcov⟩ := exists_cover hS h.isCompact h.subset
  exact isClosedDisc_of_cover hS (fun h' φ hC => h'.isClosedDisc_of_range φ hC hopen)
    n ψ Ω C h hcov

end Canon

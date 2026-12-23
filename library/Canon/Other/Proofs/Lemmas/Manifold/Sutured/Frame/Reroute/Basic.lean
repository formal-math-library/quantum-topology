import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Crossings.Local

/-!
# Rerouting a disc of a frame

A part `D \ B` of a disc `D` of a frame may be exchanged for patches `G` in a level `b = 0` that
start at the arcs `G ∩ B`, if together they bound a part `X` of the piece off the sutures. The
discs that result are the components of `B ∪ G`.

## Main definitions

* `Canon.Sutured.Frame.IsReroute`

## Main results

* `Canon.Sutured.Frame.IsReroute.isClosed_moved`
* `Canon.Sutured.Frame.IsReroute.arcs_nonempty`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- The disc `D` can be rerouted: its part `D \ B` can be exchanged for the patches `G` in the
level `b = 0`, and `X` is swept in between. -/
structure Frame.IsReroute (F : Frame O P) (b : N → ℝ) (s : ℝ) (D B G X : Set N) : Prop where
  mem_discs : D ∈ F.discs
  sign_eq : s = 1 ∨ s = -1
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b
  subset_disc : B ⊆ D
  isClosed_kept : IsClosed B
  core_neg : ∀ x ∈ D \ B ∪ G, ∀ i, F.core i x < 0
  isCompact_patches : IsCompact G
  patches_subset : G ⊆ P.side
  inter_discSet : G ∩ discSet P F.core F.disc ⊆ B
  /-- The part that stays ends on the patches. -/
  eventually_kept : ∀ x ∈ B \ G, ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ B
  /-- At the arcs the part that stays is where `b` is not negative. -/
  eventually_kept_arcs : ∀ x ∈ B ∩ G, ∀ᶠ y in 𝓝 x, y ∈ D → (y ∈ B ↔ 0 ≤ b y)
  /-- The patches fill the level off the discs. -/
  eventually_patches : ∀ x ∈ G \ B, ∀ᶠ y in 𝓝 x, y ∈ P.side → (y ∈ G ↔ b y = 0)
  /-- At the arcs they are one half of the level. -/
  eventually_patches_arcs : ∀ x ∈ B ∩ G, ∀ᶠ y in 𝓝 x,
    y ∈ P.side → (y ∈ G ↔ b y = 0 ∧ 0 ≤ s * (F.disc y).im)
  regular : ∀ x ∈ G, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x ≠ 0
  transverse : ∀ x ∈ G, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, b y)) x)
  transverse_disc : ∀ x ∈ B ∩ G,
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (b y, (F.disc y).im)) x)
  transverse_edge : ∀ x ∈ B ∩ G, P.height x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, b y, (F.disc y).im)) x)
  /-- The swept part. -/
  isClosed_swept : IsClosed X
  swept_subset : X ⊆ P.side
  subset_swept : D \ B ∪ G ⊆ X
  kept_inter_swept : B ∩ X ⊆ G
  swept_off_sutures : Disjoint X P.sutures
  eventually_swept : ∀ x ∈ P.side, x ∉ D \ B ∪ G → ∀ᶠ y in 𝓝 x, y ∈ P.side → (y ∈ X ↔ x ∈ X)
  eventually_swept_disc : ∀ x ∈ D \ B, ∀ᶠ y in 𝓝 x,
    y ∈ P.side → (y ∈ X ↔ 0 ≤ s * (F.disc y).im)
  eventually_swept_patches : ∀ x ∈ G \ B, ∀ᶠ y in 𝓝 x, y ∈ P.side → (y ∈ X ↔ b y ≤ 0)
  eventually_swept_arcs : ∀ x ∈ B ∩ G, ∀ᶠ y in 𝓝 x,
    y ∈ P.side → (y ∈ X ↔ b y ≤ 0 ∧ 0 ≤ s * (F.disc y).im)
  /-- The open part that goes is simply connected. -/
  simplyConnected_removed : SimplyConnectedSpace ↥((D \ B) ∩ {y | 0 < P.height y})
  /-- The open patches have no essential loops. -/
  subsingleton_patches : ∀ x : ↥((G \ B) ∩ {y | 0 < P.height y}),
    Subsingleton (FundamentalGroup ↥((G \ B) ∩ {y | 0 < P.height y}) x)
  simplyConnected : ∀ x ∈ B ∪ G, SimplyConnectedSpace (connectedComponentIn (B ∪ G) x)
  two_le_crossings : ∀ x ∈ B ∪ G,
    (∀ i, Disjoint (connectedComponentIn (B ∪ G) x) {y | F.core i y = 0}) →
      2 ≤ (connectedComponentIn (B ∪ G) x ∩ P.sutures).ncard

namespace Frame.IsReroute

variable {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N} (h : F.IsReroute b s D B G X)
include h

/-- The sign squares to one. -/
theorem mul_self_sign : s * s = 1 := by rcases h.sign_eq with rfl | rfl <;> norm_num

/-- The patches lie off the cores. -/
theorem patches_offCores : G ⊆ offCores P F.core := fun x hx =>
  ⟨h.patches_subset hx, fun i => (h.core_neg x (.inr hx) i).le⟩

/-- The patches lie in the level. -/
theorem eq_zero_of_mem_patches {x : N} (hx : x ∈ G) : b x = 0 := by
  by_cases hxB : x ∈ B
  · exact (((h.eventually_patches_arcs x ⟨hxB, hx⟩).self_of_nhds (h.patches_subset hx)).1 hx).1
  · exact ((h.eventually_patches x ⟨hx, hxB⟩).self_of_nhds (h.patches_subset hx)).1 hx

/-- What moves meets no suture. -/
theorem disjoint_moved_sutures : Disjoint (D \ B ∪ G) P.sutures :=
  h.swept_off_sutures.mono_left h.subset_swept

/-- The disc crosses the sutures in the part that stays. -/
theorem inter_sutures_subset : D ∩ P.sutures ⊆ B := fun _ hx =>
  by_contra fun hB => disjoint_left.1 h.disjoint_moved_sutures (.inl ⟨hx.1, hB⟩) hx.2

/-- The part that stays ends on the patches, so what moves is closed. -/
theorem isClosed_moved [T2Space N] [IsManifold (𝓡 3) ∞ N] : IsClosed (D \ B ∪ G) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  rw [closure_union, h.isCompact_patches.isClosed.closure_eq] at hx
  refine hx.elim (fun hx => ?_) .inr
  have hxD : x ∈ D :=
    closure_minimal sdiff_subset (F.isCompact_of_mem_discs h.mem_discs).isClosed hx
  by_cases hxB : x ∈ B
  · by_contra hxG
    obtain ⟨y, hy, hyD, hyB⟩ := mem_closure_iff_nhds.1 hx _
      (h.eventually_kept x ⟨hxB, fun hG => hxG (.inr hG)⟩)
    exact hyB (hy hyD)
  · exact .inl ⟨hxD, hxB⟩

/-- The part that stays is not empty. -/
theorem kept_nonempty : B.Nonempty := by
  obtain ⟨x, hx, rfl⟩ := h.mem_discs
  by_cases hd : ∀ i,
      Disjoint (connectedComponentIn (discSet P F.core F.disc) x) {y | F.core i y = 0}
  · obtain ⟨y, hy⟩ := nonempty_of_ncard_ne_zero
      (two_pos.trans_le (F.two_le_crossings x hx hd)).ne'
    exact ⟨y, h.inter_sutures_subset hy⟩
  · push Not at hd
    obtain ⟨i, hi⟩ := hd
    obtain ⟨y, hyD, hy⟩ := not_disjoint_iff.1 hi
    exact ⟨y, by_contra fun hB => (h.core_neg y (.inl ⟨hyD, hB⟩) i).ne hy⟩

/-- The patches start at arcs in the disc. -/
theorem arcs_nonempty [IsManifold (𝓡 3) ∞ N] : (B ∩ G).Nonempty := by
  by_contra hne
  have hB : ∀ x ∈ B, ∀ᶠ y in 𝓝 x, y ∈ D → y ∈ B := fun x hx =>
    h.eventually_kept x ⟨hx, fun hG => hne ⟨x, hx, hG⟩⟩
  obtain ⟨z, hz⟩ := h.kept_nonempty
  have := h.simplyConnected_removed
  obtain ⟨⟨y, hy⟩⟩ : Nonempty ↥((D \ B) ∩ {y | 0 < P.height y}) := inferInstance
  let U := interior {y | y ∈ D → y ∈ B}
  obtain ⟨w, hwD, hwU, hwB⟩ := F.isPreconnected_of_mem_discs h.mem_discs U Bᶜ isOpen_interior
    h.isClosed_kept.isOpen_compl
    (fun w hw => (em (w ∈ B)).imp (fun hwB => mem_interior_iff_mem_nhds.2 (hB w hwB)) id)
    ⟨z, h.subset_disc hz, mem_interior_iff_mem_nhds.2 (hB z hz)⟩ ⟨y, hy.1.1, hy.1.2⟩
  exact hwB (interior_subset hwU hwD)

/-- Each new disc holds some of the part that stays. -/
theorem component_inter_kept_nonempty {x : N} (hx : x ∈ B ∪ G) :
    (connectedComponentIn (B ∪ G) x ∩ B).Nonempty := by
  by_contra hne
  have hG : connectedComponentIn (B ∪ G) x ⊆ G := fun y hy =>
    (connectedComponentIn_subset _ _ hy).resolve_left fun hB => hne ⟨y, hy, hB⟩
  obtain ⟨y, hy, hys⟩ := nonempty_of_ncard_ne_zero (two_pos.trans_le (h.two_le_crossings x hx
    fun i => disjoint_left.2 fun y hy hy0 => (h.core_neg y (.inr (hG hy)) i).ne hy0)).ne'
  exact disjoint_left.1 h.disjoint_moved_sutures (.inr (hG hy)) hys

end Frame.IsReroute

end Canon.Sutured

end

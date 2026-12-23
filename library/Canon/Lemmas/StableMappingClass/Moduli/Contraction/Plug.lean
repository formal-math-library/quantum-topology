/-
A disc with a collar filled by a map of small dilatation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Filled
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Plane
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Proper

/-!
# Plugs

A surface has an embedded closed disc and a holomorphic collar `Φ` of it on `r < |v| < 1/2`.  For
small `r` the two have a coordinate nearly equal to that of the collar, so there is a map of the
disc `|v| < 1/4` of small dilatation, equal to `Φ` near the circle of radius `1/4` and carrying
`|v| < 3/16` onto the disc with the inner part of the collar.

## Main results

* `StableMappingClass.Moduli.eventually_exists_plug`
-/

open Set Function Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

/-- A connected open set containing a point inside the circle and missing it, with closure adding
the circle only, is the inside, also after a homeomorphism of the plane. -/
theorem eq_image_ball {G : ℂ ≃ₜ ℂ} {ρ : ℝ} (hρ : 0 < ρ) {P K : Set ℂ} (hP : IsOpen P)
    (hPc : IsPreconnected P) (h0 : G 0 ∈ P) (hmiss : Disjoint P (G '' sphere 0 ρ)) (hK : IsClosed K)
    (hPK : P ⊆ K) (hKP : K ⊆ P ∪ G '' sphere 0 ρ) : P = G '' ball 0 ρ := by
  refine Subset.antisymm ?_ ?_
  · refine hPc.subset_left_of_subset_union (G.isOpenMap _ isOpen_ball)
      (G.isOpenMap _ (isClosed_closedBall (x := (0 : ℂ)) (ε := ρ)).isOpen_compl) ?_ (fun x hx => ?_)
      ⟨G 0, h0, mem_image_of_mem G (mem_ball_self hρ)⟩
    · exact (disjoint_image_iff G.injective).2
        (disjoint_compl_right.mono_left ball_subset_closedBall)
    · obtain ⟨v, rfl⟩ := G.surjective x
      rcases lt_trichotomy ‖v‖ ρ with h | h | h
      · exact Or.inl (mem_image_of_mem G (mem_ball_zero_iff.2 h))
      · exact absurd (mem_image_of_mem G (mem_sphere_zero_iff_norm.2 h))
          (Set.disjoint_left.1 hmiss hx)
      · exact Or.inr (mem_image_of_mem G fun h' => h.not_ge (mem_closedBall_zero_iff.1 h'))
  · refine (((convex_ball _ _).isPreconnected).image _ G.continuous.continuousOn
      ).subset_of_closure_inter_subset hP ⟨G 0, mem_image_of_mem G (mem_ball_self hρ), h0⟩ ?_
    rintro x ⟨hx, hxb⟩
    refine (hKP (closure_minimal hPK hK hx)).resolve_right fun hxs => ?_
    obtain ⟨v, hv, rfl⟩ := hxs
    rw [G.injective.mem_set_image, mem_ball_zero_iff] at hxb
    exact hxb.ne (mem_sphere_zero_iff_norm.1 hv)

/-- A cut-off supported in `1/32 < |v| < 7/16`, equal to `1` for `1/8 ≤ |v| ≤ 1/4`, zero at `0`. -/
theorem exists_cutoff_ring :
    ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ ring (1 / 32) (7 / 16) ∧
      (∀ v : ℂ, 1 / 8 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → χ v = 1) ∧ χ 0 = 0 := by
  let B₁ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let B₂ : ContDiffBump (0 : ℂ) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  refine ⟨fun v => B₁ v - B₂ v, B₁.contDiff.sub B₂.contDiff,
    B₁.hasCompactSupport.sub B₂.hasCompactSupport, ?_, fun v h1 h2 => ?_, ?_⟩
  · refine Subset.trans (b := closedBall (0 : ℂ) (3 / 8) \ ball 0 (1 / 16))
      (closure_minimal ?_ (IsClosed.sdiff isClosed_closedBall isOpen_ball)) ?_
    · intro v hv
      rw [mem_support] at hv
      refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h => hv ?_), fun h => hv ?_⟩
      · rw [B₁.zero_of_le_dist (by rw [dist_zero_right]; exact h.le),
          B₂.zero_of_le_dist (by rw [dist_zero_right]; change (1 / 8 : ℝ) ≤ _; linarith), sub_zero]
      · rw [mem_ball_zero_iff] at h
        rw [B₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖v‖ ≤ 1 / 4 by linarith)),
          B₂.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h.le), sub_self]
    · rintro v ⟨h1, h2⟩
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball_zero_iff, not_lt] at h2
      exact ⟨by linarith, by linarith⟩
  · change B₁ v - B₂ v = 1
    rw [B₁.one_of_mem_closedBall (mem_closedBall_zero_iff.2 h2),
      B₂.zero_of_le_dist (by rw [dist_zero_right]; exact h1), sub_zero]
  · change B₁ 0 - B₂ 0 = 0
    rw [B₁.one_of_mem_closedBall (mem_closedBall_self B₁.rIn_pos.le),
      B₂.one_of_mem_closedBall (mem_closedBall_self B₂.rIn_pos.le), sub_self]

variable {M : Type} [TopologicalSpace M] {d : C(closedBall (0 : ℂ) 1, M)} {Φ : ℂ → M} {r : ℝ}

/-- The disc with the inner part of a collar is preconnected. -/
theorem isPreconnected_disc_collar (hr : 0 < r) (hr' : r < 3 / 16)
    (hΦc : ContinuousOn Φ (closedBall 0 (1 / 2) \ ball 0 r))
    (hrim : Φ '' sphere 0 r ⊆ range d) :
    IsPreconnected (range d ∪ Φ '' ring r (3 / 16)) := by
  have hsub : ring r (3 / 16) ⊆ closedBall (0 : ℂ) (1 / 2) \ ball 0 r := fun v hv =>
    ⟨mem_closedBall_zero_iff.2 (by linarith [hv.2]), fun h' =>
      (mem_ball_zero_iff.1 h').not_ge hv.1.le⟩
  have hn : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hpre : IsPreconnected (ring r (3 / 16)) := by
    have : ring r (3 / 16) = ball (0 : ℂ) (3 / 16) \ closedBall 0 r := by
      ext v
      simp [ring, and_comm]
    rw [this]
    exact Necks.isPreconnected_ring 0 hr.le _
  have hp : Φ (r : ℂ) ∈ closure (Φ '' ring r (3 / 16)) := by
    refine ((hΦc (r : ℂ) ⟨mem_closedBall_zero_iff.2 (by linarith), fun h' =>
      (mem_ball_zero_iff.1 h').not_ge hn.ge⟩).mono hsub).mem_closure_image ?_
    refine closure_mono (s := Complex.ofReal '' Ioo r (3 / 16)) ?_
      (image_closure_subset_closure_image Complex.continuous_ofReal ⟨r, ?_, rfl⟩)
    · rintro _ ⟨t, ht, rfl⟩
      change _ < ‖(t : ℂ)‖ ∧ ‖(t : ℂ)‖ < _
      rw [Complex.norm_real, Real.norm_of_nonneg (hr.trans ht.1).le]
      exact ht
    · rw [closure_Ioo (by linarith)]
      exact left_mem_Icc.2 (by linarith)
  have hpd : Φ (r : ℂ) ∈ range d := hrim ⟨_, mem_sphere_zero_iff_norm.2 hn, rfl⟩
  have hJ' : range d ∪ Φ '' ring r (3 / 16) =
      range d ∪ insert (Φ (r : ℂ)) (Φ '' ring r (3 / 16)) :=
    Subset.antisymm (union_subset_union_right _ (subset_insert _ _))
      (union_subset subset_union_left (insert_subset (.inl hpd) subset_union_right))
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
  rw [hJ']
  exact (isPreconnected_range d.continuous).union (Φ (r : ℂ)) hpd (mem_insert _ _)
    ((hpre.image Φ (hΦc.mono hsub)).subset_closure (subset_insert _ _)
      (insert_subset hp subset_closure))

variable {τ : OpenPartialHomeomorph M ℂ} {G : ℂ ≃ₜ ℂ}

/-- A homeomorphism of the plane equal to the coordinate `τ` of the collar near `|v| = 3/16` and
fixing zero carries `|v| < 3/16` onto the disc with the inner part of the collar. -/
theorem image_ball_plug [T2Space M] (hr : 0 < r) (hr' : r < 1 / 32)
    (hτs : τ.source = range d ∪ Φ '' ring r (1 / 2))
    (hΦc : ContinuousOn Φ (closedBall 0 (1 / 2) \ ball 0 r))
    (hΦi : InjOn Φ (closedBall 0 (1 / 2) \ ball 0 r)) (hrim : Φ '' sphere 0 r ⊆ range d)
    (hmeet : range d ∩ Φ '' (closedBall 0 (1 / 2) \ ball 0 r) ⊆ Φ '' sphere 0 r)
    (h0 : (0 : ℂ) ∈ τ '' range d) (hG0 : G 0 = 0)
    (hG : ∀ v : ℂ, 1 / 8 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → G v = τ (Φ v)) :
    G '' ball 0 (3 / 16) = τ '' (range d ∪ Φ '' ring r (3 / 16)) := by
  set J := range d ∪ Φ '' ring r (3 / 16) with hJ
  have hann : ∀ v : ℂ, r ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → v ∈ closedBall (0 : ℂ) (1 / 2) \ ball 0 r :=
    fun v h1 h2 => ⟨mem_closedBall_zero_iff.2 h2, fun h => (mem_ball_zero_iff.1 h).not_ge h1⟩
  have hΦY : ∀ v : ℂ, r ≤ ‖v‖ → ‖v‖ < 1 / 2 → Φ v ∈ τ.source := fun v h1 h2 => hτs.symm ▸ by
    rcases h1.eq_or_lt with h1 | h1
    exacts [.inl (hrim ⟨v, mem_sphere_zero_iff_norm.2 h1.symm, rfl⟩), .inr ⟨v, ⟨h1, h2⟩, rfl⟩]
  have hJY : J ⊆ τ.source := hτs.symm ▸ union_subset_union_right _
    (image_mono fun v hv => ⟨hv.1, by linarith [hv.2]⟩)
  have hnotJ : ∀ v : ℂ, 3 / 16 ≤ ‖v‖ → ‖v‖ ≤ 1 / 2 → Φ v ∉ J := by
    rintro v h1 h2 (h3 | ⟨u, hu, huv⟩)
    · obtain ⟨u, hu, huv⟩ := hmeet ⟨h3, v, hann v (by linarith) h2, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      rw [hΦi (hann u hu.ge (by linarith)) (hann v (by linarith) h2) huv] at hu
      linarith
    · rw [hΦi (hann u hu.1.le (by linarith [hu.2])) (hann v (by linarith) h2) huv] at hu
      linarith [hu.2]
  have hJo : IsOpen J := by
    have : J = τ.source \ Φ '' (closedBall 0 (1 / 2) \ ball 0 (3 / 16)) := by
      refine Subset.antisymm (fun y hy => ⟨hJY hy, ?_⟩) ?_
      · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩
        rw [mem_ball_zero_iff, not_lt] at hv'
        exact hnotJ v hv' (mem_closedBall_zero_iff.1 hv) hy
      · rintro y ⟨hy, hy'⟩
        rcases hτs.subset hy with hy | ⟨v, hv, rfl⟩
        · exact .inl hy
        · refine .inr ⟨v, ⟨hv.1, not_le.1 fun h' => hy' ?_⟩, rfl⟩
          exact ⟨v, ⟨mem_closedBall_zero_iff.2 hv.2.le, by
            rw [mem_ball_zero_iff, not_lt]; exact h'⟩, rfl⟩
    rw [this]
    exact τ.open_source.sdiff (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (hΦc.mono (sdiff_subset_sdiff_right (ball_subset_ball (by linarith))))).isClosed
  have hK : IsClosed (τ '' (range d ∪ Φ '' (closedBall 0 (3 / 16) \ ball 0 r))) := by
    have : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    refine (((isCompact_range d.continuous).union (((isCompact_closedBall _ _).diff
      isOpen_ball).image_of_continuousOn (hΦc.mono (sdiff_subset_sdiff_left
        (closedBall_subset_closedBall (by norm_num)))))).image_of_continuousOn
      (τ.continuousOn.mono (union_subset (fun y hy => hτs.symm ▸ Or.inl hy) ?_))).isClosed
    rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_ball_zero_iff, not_lt] at hv'
    exact hΦY v hv' (by linarith)
  symm
  refine eq_image_ball (by norm_num) (τ.isOpen_image_of_subset_source hJo hJY)
    ((isPreconnected_disc_collar hr (by linarith) hΦc hrim).image _ (τ.continuousOn.mono hJY))
    ?_ ?_ hK (image_mono (union_subset_union_right _ (image_mono fun v hv =>
      ⟨mem_closedBall_zero_iff.2 hv.2.le, fun h' => (mem_ball_zero_iff.1 h').not_ge hv.1.le⟩))) ?_
  · rw [hG0]
    obtain ⟨y, hy, hy0⟩ := h0
    exact ⟨y, .inl hy, hy0⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨v, hv, hvy⟩
    rw [mem_sphere_zero_iff_norm] at hv
    rw [hG v (by linarith) (by linarith)] at hvy
    exact hnotJ v hv.ge (by linarith)
      (τ.injOn (hΦY v (by linarith) (by linarith)) (hJY hy) hvy ▸ hy)
  · rintro _ ⟨y, hy | ⟨v, ⟨hv, hv'⟩, rfl⟩, rfl⟩
    · exact .inl ⟨y, .inl hy, rfl⟩
    rw [mem_closedBall_zero_iff] at hv
    rw [mem_ball_zero_iff, not_lt] at hv'
    rcases hv.eq_or_lt with hv | hv
    · exact .inr ⟨v, mem_sphere_zero_iff_norm.2 hv, hG v (by linarith) (by linarith)⟩
    rcases hv'.eq_or_lt with hv' | hv'
    · exact .inl ⟨_, .inl (hrim ⟨v, mem_sphere_zero_iff_norm.2 hv'.symm, rfl⟩), rfl⟩
    · exact .inl ⟨_, .inr ⟨v, ⟨hv', hv⟩, rfl⟩, rfl⟩

/-- The inverse of a holomorphic coordinate after a map of the plane has the dilatation of the
latter. -/
theorem hasDilatationLE_symm_comp [ChartedSpace ℂ M] [RiemannSurface M]
    (hτ : τ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω M) {S : Set ℂ} (hS : MapsTo G S τ.target)
    (hG : ContDiff ℝ 1 G) {ε : ℝ} (hGd : HasDilatationLE G S ε) :
    HasDilatationLE (τ.symm ∘ G) S ε := fun v hv L hL => by
  have hsymm := (contMDiffOn_symm_of_mem_maximalAtlas hτ).mdifferentiableOn (n := ω) (by simp)
  have hv' : G v ∈ τ.target := hS hv
  have hd : HasDilatationLE τ.symm {G v} 0 := by
    refine hasDilatationLE_of_leftInverse (g := τ) le_rfl ?_ ?_ ?_
    · rintro _ rfl
      exact hsymm.mdifferentiableAt (τ.open_target.mem_nhds hv')
    · rintro _ rfl
      exact ((contMDiffOn_of_mem_maximalAtlas hτ).mdifferentiableOn (n := ω)
        (by simp)).mdifferentiableAt (τ.open_source.mem_nhds (τ.map_target hv'))
    · rintro _ rfl
      exact eventually_of_mem (τ.open_target.mem_nhds hv') fun y hy => τ.right_inv hy
  have hall := HasDilatationLE.comp (k := τ.symm) (h := G) (K := {v}) (ε := ε) (δ := 0)
    (by rw [image_singleton]; exact hd) (hGd.mono (singleton_subset_iff.2 hv) le_rfl)
    (by rintro _ rfl; exact hG.contMDiff.contMDiffAt.mdifferentiableAt one_ne_zero)
    (by rintro _ rfl; exact ((contMDiffOn_real_of_mdifferentiableOn τ.open_target
      hsymm).contMDiffAt (τ.open_target.mem_nhds hv')).mdifferentiableAt (by simp)) (by simp)
  obtain ⟨h1, h2⟩ := hall v rfl L hL
  exact ⟨h1, by simpa using h2⟩

/-- **Plugs.**  For small `r` a disc with a holomorphic collar on `r < |v| < 1/2` is filled by a
map of `|v| < 1/4` of dilatation at most `ε`, equal to the collar for `3/16 ≤ |v| ≤ 1/4`. -/
theorem eventually_exists_plug {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace ℂ M] [RiemannSurface M]
      (d : C(closedBall (0 : ℂ) 1, M)) (Φ : ℂ → M), Injective d →
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (ring r (1 / 2)) →
      ContinuousOn Φ (closedBall 0 (1 / 2) \ ball 0 r) →
      InjOn Φ (closedBall 0 (1 / 2) \ ball 0 r) →
      d '' {w | ‖(w : ℂ)‖ = 1} = Φ '' sphere 0 r →
      range d ∩ Φ '' (closedBall 0 (1 / 2) \ ball 0 r) ⊆ Φ '' sphere 0 r →
      IsOpen (range d ∪ Φ '' ring r (1 / 2)) →
      ∃ H : ℂ → M, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H (ball 0 (1 / 4)) ∧
        HasDilatationLE H (ball 0 (1 / 4)) ε ∧ InjOn H (ball 0 (1 / 4)) ∧
        (∀ v : ℂ, 3 / 16 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → H v = Φ v) ∧
        H '' ball 0 (3 / 16) = range d ∪ Φ '' ring r (3 / 16) := by
  obtain ⟨C, hC, hfill⟩ := exists_chart_filled
  obtain ⟨χ, hχ, hχc, hχs, hχ1, hχ0⟩ := exists_cutoff_ring
  obtain ⟨δ, hδ, hinterp⟩ :=
    exists_interpolation (O := ring (1 / 32) (7 / 16)) (isOpen_ring _ _) hχ hχc hχs hε one_pos
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 32 by norm_num),
    Ioo_mem_nhdsGT (show (0 : ℝ) < δ / C by positivity),
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (32 * C) by positivity)]
    with r ⟨hr, hr32⟩ ⟨_, hrδ⟩ ⟨_, hrC⟩ M _ _ _ d Φ hd hΦd hΦc hΦi hd1 hmeet hopen
  rw [lt_div_iff₀ hC, mul_comm] at hrδ
  rw [lt_div_iff₀ (by positivity)] at hrC
  obtain ⟨τ, hτ, hτs, ⟨y₀, hy₀, hτy₀⟩, hτΦ⟩ :=
    hfill M d Φ r hd hr (by linarith) hΦd hΦc hΦi hd1 hmeet hopen
  have hrim : Φ '' sphere 0 r ⊆ range d := hd1 ▸ image_subset_range _ _
  have hΦY : ∀ v : ℂ, r < ‖v‖ → ‖v‖ < 1 / 2 → Φ v ∈ τ.source := fun v h1 h2 =>
    hτs.symm ▸ Or.inr ⟨v, ⟨h1, h2⟩, rfl⟩
  obtain ⟨G, hGs, hG1, hG0, -, hGd⟩ := hinterp (fun v => τ (Φ v))
    (mdifferentiableOn_iff_differentiableOn.1
      (((contMDiffOn_of_mem_maximalAtlas hτ).mdifferentiableOn (n := ω) (by simp)).comp
        (hΦd.mono fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩)
        fun v hv => hΦY v (by linarith [hv.1]) (by linarith [hv.2])))
    (fun v hv => (hτΦ v ⟨by linarith [hv.1], by linarith [hv.2]⟩ (by linarith [hv.1])).trans hrδ.le)
  have hGone : ∀ v : ℂ, 1 / 8 ≤ ‖v‖ → ‖v‖ ≤ 1 / 4 → G v = τ (Φ v) := fun v h1 h2 =>
    hG1 v (hχ1 v h1 h2)
  have hball := image_ball_plug hr hr32 hτs hΦc hΦi hrim hmeet ⟨y₀, hy₀, hτy₀⟩ (hG0 0 hχ0) hGone
  have hJY : range d ∪ Φ '' ring r (3 / 16) ⊆ τ.source := hτs.symm ▸ union_subset_union_right _
    (image_mono fun v hv => ⟨hv.1, by linarith [hv.2]⟩)
  have hmaps : MapsTo G (ball 0 (1 / 4)) τ.target := fun v hv => by
    rw [mem_ball_zero_iff] at hv
    rcases lt_or_ge ‖v‖ (3 / 16) with h1 | h1
    · obtain ⟨y, hy, hyv⟩ := hball.subset (mem_image_of_mem G (mem_ball_zero_iff.2 h1))
      exact hyv ▸ τ.map_source (hJY hy)
    · rw [hGone v (by linarith) hv.le]
      exact τ.map_source (hΦY v (by linarith) (by linarith))
  refine ⟨τ.symm ∘ G,
    ((contMDiffOn_real_of_mdifferentiableOn τ.open_target
      ((contMDiffOn_symm_of_mem_maximalAtlas hτ).mdifferentiableOn (n := ω) (by simp))).of_le
        (by exact_mod_cast le_top)).comp hGs.contMDiff.contMDiffOn hmaps,
    hasDilatationLE_symm_comp hτ hmaps hGs (hGd.mono (subset_univ _) le_rfl),
    τ.symm.injOn.comp G.injective.injOn hmaps, fun v h1 h2 => ?_, ?_⟩
  · change τ.symm (G v) = Φ v
    rw [hGone v (by linarith) h2, τ.left_inv (hΦY v (by linarith) (by linarith))]
  · rw [image_comp, hball]
    exact (τ.leftInvOn.mono hJY).image_image

end StableMappingClass.Moduli

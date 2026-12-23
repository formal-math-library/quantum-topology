import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChainLevels

/-!
# The switch along the levels of a window

Let discs at the levels lie in a zero set of a function that is positive on a segment to a tip
off the knot. A high one at the first middle level would be dropped to the bottom of the run on
the closed negative side, off the low disc of the segment, and a low one at the last would miss
the high disc of the segment dropped from the top. So with drops between the middle levels some
middle level has no disc.

## Main results

* `Canon.Sutured.IsLevelChain.exists_forall_not_mem_levelDiscs`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

variable {K : Knot} {W : Window K} {P : Piece SphereThree} {n : ℕ} {t : ℕ → ℝ}

/-- Middle levels are regular for the height of the knot. -/
theorem IsLevelChain.notMem_critical (h : IsLevelChain W P n t) {i : ℕ} (hi : i ≤ n) :
    t i ∉ ThinPosition.height K '' critical K :=
  W.noCritical _ ⟨(W.low_lt_bottom.trans (h.mem_Ioo hi).1).le,
    ((h.mem_Ioo hi).2.trans W.top_lt_high).le⟩

/-- A point of a segment to a tip is on the knot or on the positive side. -/
private theorem mem_or_pos {g : SphereThree → ℝ} {w : ℂ}
    (hseg : ∀ θ, ∀ s ∈ Ioc (0 : ℝ) 1, 0 < g (W.tube (θ, s • w))) {x : SphereThree}
    (hx : x ∈ W.tube '' (univ ×ˢ segment ℝ 0 w)) : x ∈ K.1.sphereImage ∨ 0 < g x := by
  obtain ⟨⟨θ, v⟩, ⟨-, hv⟩, rfl⟩ := hx
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (0 : ℝ) 1, s • w = v := by
    rw [segment_eq_image] at hv
    simpa using hv
  rcases hs.1.eq_or_lt with rfl | h0
  · exact Or.inl (W.seifert.1.range_core ▸ ⟨θ, by rw [zero_smul]⟩)
  · exact Or.inr (hseg θ s ⟨h0, hs.2⟩)

/-- **Some middle level has no disc.** -/
theorem IsLevelChain.exists_forall_not_mem_levelDiscs (h : IsLevelChain W P n t) (hK : IsThin K)
    (hunk : ¬ IsUnknotInSphere K.1.sphereImage) {T : Set SphereThree} (𝒟 : LevelDiscs K T)
    {g : SphereThree → ℝ} (hT : T ⊆ g ⁻¹' {0}) {w : ℂ} (hw : w ∈ W.tips)
    (hseg : ∀ θ, ∀ s ∈ Ioc (0 : ℝ) 1, 0 < g (W.tube (θ, s • w)))
    (hdrop : ∀ i < n, Nonempty (LevelDrop K T (t i) (t (i + 1))))
    (hfirst : ∃ d : LevelDrop K T W.low (t 0), ∀ x ∈ T, g (d.toDiffeomorph x) ≤ 0)
    (hlast : ∃ d : LevelDrop K T (t n) W.high,
      ∀ x ∉ K.1.sphereImage, 0 < g x → 0 < g (d.toDiffeomorph x)) :
    ∃ i ≤ n, ∀ D, D ∉ 𝒟.discs (t i) := by
  by_contra! hall
  -- no high disc at the first level
  have hlow : ∃ D ∈ 𝒟.discs (t 0), D.IsLow := by
    obtain ⟨D, hD⟩ := hall 0 (Nat.zero_le n)
    refine ⟨D, hD, (𝒟.isHigh_or_isLow _ D hD).resolve_left fun hhigh => ?_⟩
    obtain ⟨d, hd⟩ := hfirst
    obtain ⟨L, hL, hLseg⟩ := W.low_disc w hw
    obtain ⟨E, hE, hEdisc⟩ := D.exists_dropped d L.level_ne_one hhigh
    refine hK.not_subset_sphereImage hunk
      (W.noCritical _ ⟨le_rfl, (W.low_lt_bottom.trans
        (W.straight.lt.trans W.top_lt_high)).le⟩) hE hL ?_
    rintro y ⟨hy, hyL⟩
    rw [hEdisc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    refine (𝒟.disc_subset _ D hD hx).elim (fun hxT => ?_) (d.mem_knot_iff x).2
    exact (mem_or_pos hseg (hLseg hyL)).resolve_right (hd x hxT).not_gt
  -- no low disc at the last level
  have hnolow : ∀ D ∈ 𝒟.discs (t n), ¬ D.IsLow := fun D hD hlow' => by
    obtain ⟨d, hd⟩ := hlast
    obtain ⟨L, hL, hLseg⟩ := W.high_disc w hw
    obtain ⟨E, hE, hEdisc⟩ := L.exists_dropped d D.level_ne_one hL
    refine hK.not_subset_sphereImage hunk (h.notMem_critical le_rfl) hE hlow' ?_
    rintro y ⟨hy, hyD⟩
    rw [hEdisc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    by_cases hxK : x ∈ K.1.sphereImage
    · exact (d.mem_knot_iff x).2 hxK
    refine (𝒟.disc_subset _ D hD hyD).resolve_left fun hyT => ?_
    exact (hd x hxK ((mem_or_pos hseg (hLseg hx)).resolve_left hxK)).ne' (hT hyT)
  obtain ⟨i, hi, hnone⟩ := hK.exists_forall_not_mem_levelDiscs hunk 𝒟 t
    (fun i hi => h.notMem_critical hi) h.lt_succ hdrop hlow hnolow
  obtain ⟨D, hD⟩ := hall i hi
  exact hnone D hD

end Canon.Sutured

end

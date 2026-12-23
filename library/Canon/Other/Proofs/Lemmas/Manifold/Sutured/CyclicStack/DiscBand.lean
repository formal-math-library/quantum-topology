import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelFlow

/-!
# A band about a piece of a level

Let `D` be a compact set of points of the level `G = 0` in an open set `U`, namely those there
with `H` not negative, and let `H` be transversal to the level where it vanishes on `D`. Short
orbits of a flow that raises `G` make a band about `D`, on which `H` is constant along the orbits
where it is small and keeps its sign elsewhere.

## Main definitions

* `Canon.Sutured.DiscBand`

## Main results

* `Canon.Sutured.nonempty_discBand`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The foot on the level `G = 0` of the orbit through a point. -/
def levelFoot (Φ : ℝ → N → N) (G : N → ℝ) (z : N) : N := Φ (-G z) z

/-- A band of short orbits about the piece `D` of the level `G = 0` in `U`. -/
structure DiscBand (U : Set N) (G H : N → ℝ) (D : Set N) where
  /-- The flow. -/
  flow : ℝ → N → N
  /-- Its field. -/
  field : N → EuclideanSpace ℝ (Fin 3)
  /-- The band. -/
  band : Set N
  /-- A compact neighbourhood of the piece, whose points on the level are feet of the band. -/
  core : Set N
  /-- The radius of the band. -/
  radius : ℝ
  /-- Below this absolute value `H` is constant along the orbits. -/
  margin : ℝ
  isFlowOf : IsFlowOf flow field
  radius_pos : 0 < radius
  margin_pos : 0 < margin
  isOpen_band : IsOpen band
  band_subset : band ⊆ U
  isCompact_core : IsCompact core
  core_subset : core ⊆ U
  subset_interior_core : D ⊆ interior core
  mem_band : ∀ p ∈ core, G p = 0 → ∀ t, |t| < radius → flow t p ∈ band ∧ G (flow t p) = t
  abs_lt : ∀ z ∈ band, |G z| < radius
  foot_mem : ∀ z ∈ band, levelFoot flow G z ∈ U ∧ G (levelFoot flow G z) = 0
  eventually_linear : ∀ z ∈ band, ∀ᶠ s in 𝓝 (0 : ℝ), G (flow s z) = G z + s
  eq_of_small : ∀ z ∈ band, |H (levelFoot flow G z)| < margin → H z = H (levelFoot flow G z)
  same_sign : ∀ z ∈ band, margin ≤ |H (levelFoot flow G z)| → 0 < H z * H (levelFoot flow G z)
  transverse : ∀ p ∈ D, H p = 0 → ∀ t, |t| < radius →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) (flow t p))

variable [T2Space N] [SigmaCompactSpace N]

/-- The band exists. -/
theorem nonempty_discBand {U : Set N} {G H : N → ℝ} {D : Set N} (hU : IsOpen U)
    (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G) (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) (hD : IsCompact D)
    (hDU : D = {x | x ∈ U ∧ G x = 0 ∧ 0 ≤ H x})
    (hreg : ∀ x ∈ D, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0)
    (htr : ∀ x ∈ D, H x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) x)) :
    Nonempty (DiscBand U G H D) := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set Ω : Set N := interior
    {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (G y, H y)) x)}
  have hΩ : ∀ x ∈ D, H x = 0 → x ∈ Ω := fun x hx h0 => mem_interior_iff_mem_nhds.2
    (eventually_surjective_mfderiv (hG.prodMk_space hH) (htr x hx h0))
  set R : Set N := interior {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G x ≠ 0}
  have hDR : D ⊆ U ∩ R := fun x hx => ⟨(hDU.subset hx).1,
    mem_interior_iff_mem_nhds.2 (eventually_mfderiv_ne_zero hG (hreg x hx))⟩
  obtain ⟨L, hL, hDL, hLU⟩ := exists_compact_between hD (hU.inter isOpen_interior) hDR
  set K : Set N := L ∩ {x | G x = 0}
  have hK : IsCompact K := hL.inter_right (isClosed_eq hG.continuous continuous_const)
  obtain ⟨m, hm, hmΩ⟩ : ∃ m > 0, ∀ x ∈ K, |H x| ≤ 2 * m → x ∈ Ω := by
    rcases (K \ Ω).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx _ => by_contra fun h => he.subset ⟨hx, h⟩⟩
    obtain ⟨y, hy, hmin⟩ :=
      (hK.diff isOpen_interior).exists_isMinOn hne hH.continuous.abs.continuousOn
    have hy0 : 0 < |H y| := abs_pos.2 fun h0 =>
      hy.2 (hΩ y (hDU ▸ ⟨(hLU hy.1.1).1, hy.1.2, h0.ge⟩) h0)
    exact ⟨|H y| / 3, by positivity, fun x hx hle => by_contra fun h => by
      have := isMinOn_iff.1 hmin x ⟨hx, h⟩
      linarith⟩
  obtain ⟨Φ, X, V, hΦ, hV, hKV, hGX, hHX⟩ := exists_crossing_flow hG hH hK
    (C := {x | |H x| ≤ 2 * m}) (isClosed_le hH.continuous.abs continuous_const)
    (fun x hx => interior_subset (hLU hx.1).2) fun x hx => interior_subset (hmΩ x hx.1 hx.2)
  obtain ⟨V₁, ε₀, hV₁, hKV₁, hε₀, hlin⟩ := exists_radius_flow hΦ hG hK (hV.inter hU)
    (subset_inter hKV fun x hx => (hLU hx.1).1) fun y hy => hGX y hy.1
  set C : Set N := D ∩ {x | H x = 0}
  have hC : IsCompact C := hD.inter_right (isClosed_eq hH.continuous continuous_const)
  obtain ⟨ε₁, hε₁, hshort⟩ := exists_pos_forall_abs_le
    (((eventually_forall_mem_flow hΦ hK hV₁ hKV₁).and
      (eventually_forall_mem_flow hΦ hC isOpen_interior fun x hx => hΩ x hx.1 hx.2)).and
      (eventually_forall_abs_sub_lt hΦ hK hH.continuous (half_pos hm)))
  set ε := min ε₀ ε₁
  have hε : 0 < ε := lt_min hε₀ hε₁
  set r := levelFoot Φ G
  have hr : Continuous r :=
    hΦ.contMDiff.continuous.comp (hG.continuous.neg.prodMk continuous_id)
  -- constancy along the orbits from the level
  have hconst : ∀ p ∈ K, ∀ t, |t| ≤ ε →
      (|H p| < m → H (Φ t p) = H p) ∧ (m ≤ |H p| → 0 < H (Φ t p) * H p) := by
    intro p hp t ht
    have hnear : ∀ s, |s| ≤ |t| → Φ s p ∈ V ∧ |H (Φ s p) - H p| < m / 2 := fun s hs =>
      ⟨(hlin p (hKV₁ hp) s ((hs.trans ht).trans (min_le_left _ _))).1.1,
        (hshort s ((hs.trans ht).trans (min_le_right _ _))).2 p hp⟩
    refine ⟨fun hsmall => ?_, fun hbig => ?_⟩
    · simpa using hΦ.apply_eq_add_mul hH (c := 0) fun s hs => by
        obtain ⟨hs1, hs2⟩ := hnear s (abs_le_abs_of_mem_uIcc_zero hs)
        refine hHX _ hs1 (show |H (Φ s p)| ≤ 2 * m from ?_)
        linarith [abs_sub_abs_le_abs_sub (H (Φ s p)) (H p)]
    · have h2 := abs_lt.1 (hnear t le_rfl).2
      rcases le_abs'.1 hbig with h | h
      · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
      · exact mul_pos (by linarith) (by linarith)
  set B : Set N := V₁ ∩ {z | |G z| < ε} ∩ r ⁻¹' interior L
  have hB : IsOpen B := (hV₁.inter (isOpen_lt hG.continuous.abs continuous_const)).inter
    (isOpen_interior.preimage hr)
  obtain ⟨L', hL', hDL', hL'L⟩ := exists_compact_between hD isOpen_interior hDL
  have hfoot : ∀ z ∈ B, G (r z) = 0 ∧ r z ∈ K ∧ Φ (G z) (r z) = z := fun z hz => by
    have h0 : G (r z) = 0 := by
      rw [show r z = Φ (-G z) z from rfl, (hlin z hz.1.1 (-G z) (by
        rw [abs_neg]; exact hz.1.2.le.trans (min_le_left _ _))).2, add_neg_cancel]
    exact ⟨h0, ⟨interior_subset hz.2, h0⟩, by
      show Φ (G z) (Φ (-G z) z) = z
      rw [← hΦ.map_add, add_neg_cancel, hΦ.map_zero]⟩
  refine ⟨⟨Φ, X, B, L', ε, m, hΦ, hε, hm, hB, fun z hz => ?_, hL',
    hL'L.trans (interior_subset.trans fun x hx => (hLU hx).1), hDL', fun p hp h0 t ht => ?_,
    fun z hz => hz.1.2, fun z hz => ⟨(hLU (interior_subset hz.2)).1, (hfoot z hz).1⟩,
    fun z hz => ?_, fun z hz hs => ?_, fun z hz hs => ?_, fun p hp h0 t ht => ?_⟩⟩
  · have := (hlin z hz.1.1 0 (by simp [hε₀.le])).1.2
    rwa [hΦ.map_zero] at this
  · have hpK : p ∈ K := ⟨interior_subset (hL'L hp), h0⟩
    have hGt : G (Φ t p) = t := by
      rw [(hlin p (hKV₁ hpK) t (ht.le.trans (min_le_left _ _))).2, h0, zero_add]
    refine ⟨⟨⟨(hshort t (ht.le.trans (min_le_right _ _))).1.1 p hpK,
      show |G (Φ t p)| < ε by rwa [hGt]⟩, ?_⟩, hGt⟩
    show Φ (-G (Φ t p)) (Φ t p) ∈ interior L
    rw [hGt, ← hΦ.map_add, neg_add_cancel, hΦ.map_zero]
    exact hL'L hp
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₀] with s hs
    exact (hlin z hz.1.1 s (by simpa [Real.dist_eq] using (Metric.mem_ball.1 hs).le)).2
  · obtain ⟨-, hK', he⟩ := hfoot z hz
    conv_lhs => rw [← he]
    exact (hconst _ hK' _ hz.1.2.le).1 hs
  · obtain ⟨-, hK', he⟩ := hfoot z hz
    have := (hconst _ hK' _ hz.1.2.le).2 hs
    rwa [he] at this
  · exact interior_subset ((hshort t (ht.le.trans (min_le_right _ _))).1.2 p ⟨hp, h0⟩)

end Canon.Sutured

end

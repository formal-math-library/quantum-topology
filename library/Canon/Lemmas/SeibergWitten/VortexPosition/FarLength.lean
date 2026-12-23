/-
The length of solutions of the Seiberg-Witten equations far from their zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.Box
import Canon.Lemmas.SeibergWitten.VortexPosition.NearZero
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickBox
import Canon.Lemmas.SeibergWitten.VortexPosition.TimeMove

/-!
# Solutions far from their zeros

Where the first part of a solution with bounded mass and a large perturbation `r` is short, there is
a zero at a distance of at most `C / √r`. So at larger distances from all zeros it has nearly length
one.

## Main result

* `SeibergWitten.VortexPosition.exists_abs_norm_sub_one_le`
-/

open Complex EmbeddedContact Filter Manifold Metric Set
open SeibergWitten.LargeField FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

open VortexSurface (leftMul)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ) (E : ℝ) {ε : ℝ} (hε : 0 < ε)

include hdir hn hv hv1 hb hκ hε

/-- At the time zero, near a point. -/
private theorem exists_nhds_abs_norm_sub_one_le (y₀ : Y) : ∃ V ∈ 𝓝 y₀, ∃ C, 0 < C ∧ ∀ r, C ≤ r →
    ∀ z, IsThickPath he u v b E r z → ∀ y ∈ V,
      (∀ s x, alphaPath he u v z s x = 0 → C / √r < dist ((0 : ℝ), κ y) (s, κ x)) →
        |‖alphaPath he u v z 0 y‖ - 1| ≤ ε := by
  obtain ⟨s, hs, hs1⟩ := exists_unit_section (he := he) (u := u) hdir hn hv hv1 y₀
  have hX := Flat.isInvariantStructure_leftMul_of_dotProduct (he := he) hv hv1
  obtain ⟨-, Φ, J, hΦ, hΦW, hΦ0, -, hJ, -⟩ := hX.exists_isBox_volume_le he (0, y₀)
    (prod_mem_nhds univ_mem hs1)
  have hq : ContDiffOn ℝ ∞ (fun p => s (Φ p).2) (ball 0 3) :=
    contDiffOn_family (f := fun _ => s) (LargeField.isSmoothFunctionFamily_const hs) hΦ.contMDiffOn
  have hcl : closure (ball (0 : ℂ × ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have h13 : closedBall (0 : ℂ × ℂ) 1 ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨K₀, hK₀⟩ := hΦ.exists_isNearlyStandard_of_lt hX (s := 1) (by norm_num) fun q hq v =>
    (hJ q hq v).trans (by gcongr; norm_num)
  obtain ⟨K₁, h1⟩ := exists_isVortexSection_of_box hdir hn hv hv1 hb (U := ball 0 1)
    (hcl ▸ isCompact_closedBall _ _) (hcl ▸ h13) isOpen_ball isOpen_ball hΦ hq
    (fun p hp => (hΦW hp).2) hK₀ E
  obtain ⟨K₂, h2⟩ := exists_isVortexSection_of_isThickPath hdir hn hv hv1 hb (U := ball 0 1)
    (hcl ▸ isCompact_closedBall _ _) (hcl ▸ h13) isOpen_ball hΦ hq (fun p hp => (hΦW hp).2) hK₀ E
  obtain ⟨C₀, h3⟩ := exists_eq_zero_of_norm_sq_lt (max K₀ (2 * |K₁|))
  obtain ⟨L, hL⟩ := ((contDiffOn_family (f := fun t y => (t, κ y)) (contMDiff_fst.prodMk_space
    (hκ.comp contMDiff_snd)) hΦ.contMDiffOn).mono h13).exists_lipschitzOnWith (by simp)
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨R, hR, h4⟩ : ∃ R, 0 ≤ R ∧ K₂ * Real.exp (-(R / K₂)) ≤ ε / 2 := by
    rcases le_or_gt K₂ 0 with h | h
    · exact ⟨0, le_rfl, (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le).trans
        (half_pos hε).le⟩
    · have h5 : Tendsto (fun R => K₂ * Real.exp (-(R / K₂))) atTop (𝓝 (K₂ * 0)) :=
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const h)).const_mul K₂
      rw [mul_zero] at h5
      exact ((eventually_ge_atTop 0).and (h5.eventually_le_const (half_pos hε))).exists
  refine ⟨{y | (0, y) ∈ Φ '' ball 0 (1 / 4)}, ?_, 1 + |K₀| + |K₁| + |K₂| + |C₀| + |K₂| / ε * 2 +
    (4 * R) ^ 2 + (4 * |C₀|) ^ 2 + L * (R + |C₀|), by positivity, ?_⟩
  · have h5 : Φ '' ball 0 (1 / 4) ∈ 𝓝 ((0 : ℝ), y₀) := by
      rw [← hΦ0, ← hΦ.map_nhds isOpen_ball (mem_ball_self (by norm_num))]
      exact image_mem_map (ball_mem_nhds _ (by norm_num))
    exact (Continuous.prodMk_right (0 : ℝ)).continuousAt h5
  rintro r hr z hz y ⟨p, hp, hpy⟩ h0
  have a₀ := abs_nonneg K₀
  have a₁ := abs_nonneg K₁
  have a₂ := abs_nonneg K₂
  have a₃ := abs_nonneg C₀
  have a₄ : 0 ≤ L * (R + |C₀|) := by positivity
  have a₅ : 0 ≤ |K₂| / ε * 2 := by positivity
  have a₆ := sq_nonneg (4 * R)
  have a₇ := sq_nonneg (4 * |C₀|)
  have hr0 : 0 < r := by linarith
  have hr' : 0 < √r := Real.sqrt_pos.2 hr0
  have hr1 : 4 * R ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hr2 : 4 * |C₀| ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hr3 : |K₂| / r ≤ ε / 2 := by
    rw [div_le_iff₀ hr0, ← div_le_iff₀' (half_pos hε)]
    exact (by ring : |K₂| / (ε / 2) = |K₂| / ε * 2).trans_le (by linarith)
  have hs0 : 0 ≤ R / √r := by positivity
  have hs1 : R / √r ≤ 1 / 4 := by
    rw [div_le_iff₀ hr']
    linarith
  have hs2 : |C₀| / √r ≤ 1 / 4 := by
    rw [div_le_iff₀ hr']
    linarith
  have hs3 : C₀ / √r ≤ |C₀| / √r := by
    gcongr
    exact le_abs_self C₀
  obtain ⟨hw, hm⟩ := h1 r (by linarith [le_abs_self K₁]) z hz
  obtain ⟨-, ht, -⟩ := h2 r (by linarith [le_abs_self K₂]) z hz
  have hp1 := mem_ball_zero_iff.1 hp
  have hlen (q : ℂ × ℂ) (hq : ‖q‖ < 3) := norm_lineCoordinate (z := z) (he := he) (u := u)
    (q := fun p => s (Φ p).2) hn hv1 (hΦW (mem_ball_zero_iff.2 hq)).2
  -- there are no small points near `p`
  have h5 (q) (hq : q ∈ closedBall p (R / √r)) :
      3 / 4 ≤ ‖lineCoordinate he u v z Φ (fun p => s (Φ p).2) q‖ ^ 2 := by
    by_contra! h6
    have hq1 : ‖q‖ < 1 / 2 := by
      linarith [norm_le_norm_add_norm_sub' q p, mem_closedBall_iff_norm.1 hq]
    obtain ⟨q', hq', h7⟩ := h3 J r _ _ (by linarith [le_abs_self C₀]) (hK₀.of_le (le_max_left _ _))
      (hw.of_le hr0 (le_max_right _ _))
      (hm.trans (le_max_of_le_right (by linarith [le_abs_self K₁]))) q (mem_ball_zero_iff.2 hq1) h6
    have h8 := mem_closedBall_iff_norm.1 hq'
    have h9 : ‖q'‖ < 1 := by linarith [norm_le_norm_add_norm_sub' q' q]
    have h10 := h0 (Φ q').1 (Φ q').2 (norm_eq_zero.1 (by
      rw [← hlen q' (by linarith), h7, norm_zero]))
    have h11 := hL.dist_le_mul p (mem_closedBall_zero_iff.2 (by linarith)) q'
      (mem_closedBall_zero_iff.2 h9.le)
    have h12 : dist p q' ≤ (R + |C₀|) / √r := by
      rw [add_div]
      linarith [dist_triangle_right p q' q, mem_closedBall'.1 hq, mem_closedBall.1 hq']
    rw [hpy] at h11
    refine (h10.trans_le (h11.trans (mul_le_mul_of_nonneg_left h12 L.2))).not_ge ?_
    rw [← mul_div_assoc]
    gcongr
    linarith
  have h6 := (ht.le_exp p (R / √r) hs0 (fun q hq => mem_ball_zero_iff.2 (by
    linarith [norm_le_norm_add_norm_sub' q p, mem_closedBall_iff_norm.1 hq])) h5).1
  have h7 := ht.le_one_sub p (mem_ball_zero_iff.2 (by linarith))
  have h8 : K₂ / r ≤ |K₂| / r := by
    gcongr
    exact le_abs_self K₂
  rw [hlen p (by linarith), hpy] at h6 h7
  rw [mul_div_cancel₀ _ hr'.ne', mul_add, mul_one_div] at h6
  have h9 := norm_nonneg (alphaPath he u v z 0 y)
  exact abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- **Far from the zeros** a solution has nearly length one. -/
theorem exists_abs_norm_sub_one_le : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, IsThickPath he u v b E r z →
    ∀ t y, (∀ s x, alphaPath he u v z s x = 0 → C / √r < dist (t, κ y) (s, κ x)) →
      |‖alphaPath he u v z t y‖ - 1| ≤ ε := by
  obtain ⟨C, hC, h⟩ : ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, IsThickPath he u v b E r z →
      ∀ y ∈ (univ : Set Y), (∀ s x, alphaPath he u v z s x = 0 →
        C / √r < dist ((0 : ℝ), κ y) (s, κ x)) → |‖alphaPath he u v z 0 y‖ - 1| ≤ ε := by
    refine isCompact_univ.induction_on ⟨1, one_pos, by simp⟩ ?_ ?_ fun y _ => ?_
    · rintro S S' hS ⟨C, hC, h⟩
      exact ⟨C, hC, fun r hr z hz y hy => h r hr z hz y (hS hy)⟩
    · rintro S S' ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C + C', by positivity, fun r hr z hz y hy h0 => ?_⟩
      rcases hy with hy | hy
      · exact h r (by linarith) z hz y hy fun s x hx => (by gcongr; linarith : _ ≤ _).trans_lt
          (h0 s x hx)
      · exact h' r (by linarith) z hz y hy fun s x hx => (by gcongr; linarith : _ ≤ _).trans_lt
          (h0 s x hx)
    · obtain ⟨V, hV, h⟩ := exists_nhds_abs_norm_sub_one_le hdir hn hv hv1 hb hκ E hε y
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, h⟩
  refine ⟨C, hC, fun r hr z hz t y h0 => ?_⟩
  have h1 := h r hr _ (hz.comp_add_const t) y trivial fun s x hx => ?_
  · change |‖alphaPath he u v z (0 + t) y‖ - 1| ≤ ε at h1
    rwa [zero_add] at h1
  · simpa [Prod.dist_eq] using h0 (s + t) x hx

end SeibergWitten.VortexPosition

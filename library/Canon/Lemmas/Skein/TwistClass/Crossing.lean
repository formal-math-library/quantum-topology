/-
How the centre line of an annulus crosses the window of a twist.
-/
import Canon.Lemmas.Skein.StripSurgery
import Canon.Lemmas.Skein.Wall.IsotopicTrans

/-!
# The centre line in the window of a twist

An annulus is given in two parametrisations which differ by the change of parameters `Φ`, and has
a wide flat strip in the second one.  If the centre line `s ↦ Φ (s, 0)` of the first parametrisation
lies on the axis of the strip, or on the line across its middle, it crosses the strip along
the axis.

## Main results

* `Skein.StripSurgery.IsWide.crossing`: the centre line runs along the axis.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {m : ℕ} {c : Fin m → ℝ × ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₀ : Fin m} {t₀ l e : ℝ} {Φ : ℝ × ℝ → ℝ × ℝ} {K : ℤ}

/-- **The centre line crosses the window along the axis**, in the direction of `K`. -/
theorem IsWide.crossing (hw : IsWide I o c φ i₀ t₀ l e) (hΦ : IsAnnulusReparam Φ)
    (hK : K = 1 ∨ K = -1) (hΦK : ∀ s t, Φ (s + 1, t) = Φ (s, t) + ((K : ℝ), 0))
    (h : ∀ s, |coord t₀ l (Φ (s, 0)).1| < 1 → coord t₀ l (Φ (s, 0)).1 ≠ 0 → (Φ (s, 0)).2 = 0)
    {s : ℝ} (hs : |coord t₀ l (Φ (s, 0)).1| < 1) :
    (Φ (s, 0)).2 = 0 ∧ (fderiv ℝ Φ (s, 0) (1, 0)).2 = 0 ∧
      0 < K * (fderiv ℝ Φ (s, 0) (1, 0)).1 := by
  have hc : Continuous fun u : ℝ => Φ (u, 0) := hΦ.contDiff.continuous.comp (by fun_prop)
  have hcc : Continuous fun u : ℝ => |coord t₀ l (Φ (u, 0)).1| :=
    (continuous_abs_coord t₀).comp (continuous_fst.comp hc)
  have hd : ∀ u, HasDerivAt (fun u : ℝ => Φ (u, 0)) (fderiv ℝ Φ (u, 0) (1, 0)) u := fun u =>
    ((hΦ.contDiff.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ)))
  have hd1 := fun u => (hasFDerivAt_fst (𝕜 := ℝ) (p := Φ (u, 0))).comp_hasDerivAt u (hd u)
  have hd2 := fun u => (hasFDerivAt_snd (𝕜 := ℝ) (p := Φ (u, 0))).comp_hasDerivAt u (hd u)
  have hne : ∀ u, (fderiv ℝ Φ (u, 0) (1, 0)).1 = 0 → (fderiv ℝ Φ (u, 0) (1, 0)).2 ≠ 0 :=
    fun u h1 h2 => by
      have := hΦ.injective_fderiv u 0 (by simp) ((Prod.ext h1 h2).trans (map_zero _).symm)
      simp at this
  -- the centre line does not run across the middle
  have hy : ∀ u, |coord t₀ l (Φ (u, 0)).1| < 1 → (Φ (u, 0)).2 = 0 := by
    by_contra! ⟨u, hu, hyu⟩
    set A : ℝ → ℝ := fun u => |coord t₀ l (Φ (u, 0)).1| with hA
    set Y : ℝ → ℝ := fun u => (Φ (u, 0)).2 ^ 2 with hY
    have hper : Periodic (fun u => (A u, Y u)) 1 := fun u => by
      simp [hA, hY, hΦK, abs_coord, add_sub_right_comm _ _ t₀, gap_add_int]
    have hA0 : ∀ v, A v < 1 → Y v ≠ 0 → A v = 0 := fun v h1 h2 => by
      by_contra h3
      exact h2 (by simp [hY, h v h1 (abs_ne_zero.1 h3)])
    have hYc : Continuous Y := (continuous_snd.comp hc).pow 2
    have hS : ∀ w, A w < 1 → Y w ≠ 0 → ∃ w' ∈ {w | A w = 0} ∩ Icc 0 1, Y w = Y w' :=
      fun w h1 h2 => by
        obtain ⟨w', hw', hww⟩ := hper.exists_mem_Ico₀ one_pos w
        rw [Prod.mk.injEq] at hww
        exact ⟨w', ⟨hww.1.symm.trans (hA0 w h1 h2), Ico_subset_Icc_self hw'⟩, hww.2⟩
    have hYu : Y u ≠ 0 := pow_ne_zero 2 hyu
    obtain ⟨u', hu', hu1⟩ := hS u hu hYu
    obtain ⟨v, ⟨hvA, -⟩, hmax⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).inter_left
      (isClosed_eq hcc continuous_const)).exists_isMaxOn ⟨u', hu'⟩ hYc.continuousOn
    have hvA : A v = 0 := hvA
    have hYv : Y v ≠ 0 := (((sq_nonneg _).lt_of_ne' hYu).trans_le (hu1.trans_le (hmax hu'))).ne'
    have hev : ∀ᶠ w in 𝓝 v, A w < 1 ∧ Y w ≠ 0 :=
      (hcc.continuousAt.eventually_lt_const (by rw [hvA]; exact one_pos)).and
        (hYc.continuousAt.eventually_ne hYv)
    have hloc : IsLocalMax Y v := hev.mono fun w hw => by
      obtain ⟨w', hw', h1⟩ := hS w hw.1 hw.2
      exact h1.trans_le (hmax hw')
    have h2 := hloc.hasDerivAt_eq_zero ((hd2 v).pow 2)
    refine hne v ((hd1 v).unique ((hasDerivAt_const v
      (t₀ + round ((Φ (v, 0)).1 - t₀))).congr_of_eventuallyEq ?_)) ?_
    · have h3 := eventually_coord_eq hw (τ₀ := (Φ (v, 0)).1) (by
        change A v ≤ 3
        rw [hvA]
        norm_num)
      filter_upwards [hev, (continuous_fst.comp hc).continuousAt.eventually h3] with w hw' h4
      have h5 : coord t₀ l (Φ (w, 0)).1 = 0 := abs_eq_zero.1 (hA0 w hw'.1 hw'.2)
      rw [comp_apply, h5, eq_comm, div_eq_zero_iff, or_iff_left hw.c_ne] at h4
      simp only [comp_apply]
      linarith
    · have h3 : (Φ (v, 0)).2 ≠ 0 := fun h3 => hYv (by simp [hY, h3])
      simpa [h3] using h2
  -- hence it runs along the axis
  have h2 : (fderiv ℝ Φ (s, 0) (1, 0)).2 = 0 :=
    (hd2 s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
      ((hcc.continuousAt.eventually_lt_const hs).mono fun u hu => hy u hu))
  have hK2 : (K : ℝ) * K = 1 := by rcases hK with rfl | rfl <;> norm_num
  refine ⟨hy s hs, h2, lt_of_le_of_ne ?_ fun h0 => hne s ?_ h2⟩
  · have h3 : HasDerivAt (fun u : ℝ => K * (Φ (u, 0)).1) (K * (fderiv ℝ Φ (s, 0) (1, 0)).1) s :=
      (hd1 s).const_mul (K : ℝ)
    have hsub : Ioi s ⊆ {s}ᶜ := fun u hu => ne_of_gt hu
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 h3).mono_left
      (nhdsWithin_mono s hsub)) ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one s)] with u hu
    rw [slope_def_field]
    refine div_nonneg (sub_nonneg.2 (not_lt.1 fun hlt => ?_)) (sub_nonneg.2 hu.1.le)
    have h4 : (K : ℝ) * (Φ (s + 1, 0)).1 = K * (Φ (s, 0)).1 + 1 := by
      rw [hΦK, Prod.fst_add, mul_add, hK2]
    obtain ⟨v, hv, hvs⟩ := intermediate_value_Icc hu.2.le
      ((continuous_const.mul (continuous_fst.comp hc)).continuousOn (f := fun u : ℝ =>
        (K : ℝ) * (Φ (u, 0)).1)) ⟨hlt.le, by rw [h4]; linarith⟩
    have h5 : (Φ (v, 0)).1 = (Φ (s, 0)).1 := by
      have := congrArg (fun x => (K : ℝ) * x) hvs
      simpa only [← mul_assoc, hK2, one_mul] using this
    obtain ⟨-, j, hj⟩ := hΦ.eq_of_eq s 0 v 0 (by simp) (by simp) 0
      (Prod.ext (by simpa using h5) (by simp [hy s hs, hy v (h5 ▸ hs)]))
    have h6 : v ≠ s + 1 := fun h6 => by
      linarith [h6 ▸ hvs]
    have h7 : (0 : ℝ) < j := by linarith [hu.1, hv.1]
    have h8 : (j : ℝ) < 1 := by linarith [lt_of_le_of_ne hv.2 h6]
    norm_cast at h7 h8
    omega
  · have h3 := congrArg (fun x => (K : ℝ) * x) h0
    simpa only [← mul_assoc, hK2, one_mul, mul_zero, eq_comm] using h3

end Skein.StripSurgery

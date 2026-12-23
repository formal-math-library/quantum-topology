/-
Solutions that do not change in time, near a point where their defect has a small integral.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.SmallMass
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.MovingPath.InteriorBounds
import Canon.Lemmas.SeibergWitten.MovingPath.SmallBalls
import Canon.Lemmas.SeibergWitten.MovingPath.StaticField
import Canon.Lemmas.SeibergWitten.MovingPath.UnitSection
import Canon.Lemmas.SeibergWitten.MovingPath.VortexSection

/-!
# Small masses of static solutions

A solution that does not change in time is a vortex section in coordinates of the product of the
line and the three-manifold. If the integral of its defect near a point is small, then it has no
zeros there, and its spinor is near that of the vacuum.

## Main results

* `SeibergWitten.MovingPath.exists_cutOff_le_norm_sq_alphaField`: there are no zeros.
* `SeibergWitten.MovingPath.exists_cutOff_le_norm_sq`: the length of the part along the vacuum.
-/

open EmbeddedContact Filter Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The defect of the part along the vacuum, compared with that of the vector of the spinor. -/
theorem IsBoundedAt.mul_abs_sub_le {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {κ r t : ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {y : Y} (h : IsBoundedAt he u l v κ r z t y) (hr : 0 < r)
    (hv : v t y ⬝ᵥ v t y = 1) (hn : direction he u y ⬝ᵥ direction he u y = 1) :
    r * |l t y - ‖alphaField he u v z t y‖ ^ 2| ≤
      r * (l t y - ∑ k, spinorVector (direction he u y) ((z t).2 y) k * v t y k) + 2 * κ := by
  have h1 := h.defect_nonneg
  have h2 := h.nonneg
  rw [sum_spinorVector_mul]
  rw [defect, norm_sq_eq hv hn] at h1
  change r * |l t y - ‖alphaPart (v t y) (direction he u y) ((z t).2 y)‖ ^ 2| ≤ _
  have h3 : 0 ≤ r * (l t y - (‖alphaPart (v t y) (direction he u y) ((z t).2 y)‖ ^ 2 +
      ‖betaPart (v t y) (direction he u y) ((z t).2 y)‖ ^ 2)) + κ := by
    have h4 := mul_nonneg hr.le h1
    rwa [mul_add, mul_div_cancel₀ _ hr.ne'] at h4
  rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr]
  have h5 : 0 ≤ r * ‖betaPart (v t y) (direction he u y) ((z t).2 y)‖ ^ 2 := by positivity
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Coordinates for a field on a smaller set. -/
theorem IsFieldChart.mono {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {V W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsFieldChart he v K V Φ J) (hW : W ⊆ V) :
    IsFieldChart he v K W Φ J :=
  ⟨h.contMDiffOn.mono hW, h.injOn.mono hW, h.contDiffOn.mono hW, h.isNearlyStandard.mono hW,
    fun p hp => h.boxQuaternion_apply p (hW hp), fun p hp => h.norm_le p (hW hp),
    fun p hp => h.norm_iteratedFDeriv_le p (hW hp)⟩

/-- **Small masses have no zeros**, for the spinors of a solution that does not move: if the defect
has a small integral near a point, the part along the vacuum is not small near it. -/
theorem exists_cutOff_le_norm_sq_alphaField [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {l : Y → ℝ} {v : Y → Fin 3 → ℝ}
    {D κ K : ℝ} (hl : Continuous l) (hv : Continuous v) (hl0 : ∀ y, 0 < l y)
    (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hD : ∀ t y, IsFieldAt e D (fun _ => l) (fun _ => v) t y)
    {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΦ : IsFieldChart he (fun _ => v) K (ball 0 2) Φ J)
    {q : ℂ × ℂ → ℍ[ℝ]} (hq : ContDiffOn ℝ ∞ q (ball 0 2)) (hq1 : ∀ p ∈ ball 0 2, ‖q p‖ = 1 ∧
      imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
    {N : Set Y} (hN : N ∈ 𝓝 (Φ 0).2) (C₀ : ℝ) :
    ∃ (s : ℝ) (g : Y → ℝ) (c R : ℝ), 0 < s ∧ s ≤ 1 ∧ 0 < c ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ y, 0 ≤ g y) ∧ tsupport g ⊆ N ∧ ∀ r, R ≤ r → ∀ x : MonopoleFloer.Field Y,
        (∀ p ∈ ball 0 2, IsBoundedAt he u (fun _ => l) (fun _ => v) κ r (fun _ => x)
          (Φ p).1 (Φ p).2) →
        (∀ y ∈ N, IsBoundedAt he u (fun _ => l) (fun _ => v) κ r (fun _ => x) 0 y) →
        ∫ y, g y * (r * (l y - ∑ k, spinorVector (direction he u y) (x.2 y) k * v y k))
          ∂frameVolume e ≤ C₀ * ∫ y, g y ∂frameVolume e + c →
        ∀ p ∈ closedBall 0 s,
          l (Φ p).2 ≤ 2 * ‖alphaField he u (fun _ => v) (fun _ => x) (Φ p).1 (Φ p).2‖ ^ 2 := by
  obtain ⟨K₁, hK₁⟩ := exists_isVortexSection hdir hn D κ K
  obtain ⟨C₁, hC₁, hST⟩ := exists_le_norm_sq_of_integral_le (max K (2 * |K₁|))
  obtain ⟨C₂, hC₂, hint⟩ := exists_setIntegral_snd_le he K
  have hΦ0 : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ 0 :=
    hΦ.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (mem_ball_self two_pos))
  obtain ⟨C₃, hC₃, hcut⟩ := exists_cutOff_ball he hΦ0 hN
  let M : ℝ := |D| * (C₂ * C₃ * ((|C₀| + 2 * |κ|) * C₃ + 1))
  have hM : 0 ≤ M := by positivity
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (min 1 (min C₁⁻¹ (4 * C₁ * M + 1)⁻¹)) :=
    Ioo_mem_nhdsGT (by positivity)
  obtain ⟨s, ⟨g, hg, hg0, hgN, hgI, hg1⟩, hs0, hs⟩ := (hcut.and h1).exists
  refine ⟨s / 2, g, s ^ 3, max (max K₁ C₁) (max 1 ((C₁ / (s / 2)) ^ 2)), by positivity, ?_,
    by positivity, hg, hg0, hgN, fun r hr x hx hxN hI p hp => ?_⟩
  · linarith [hs.trans_le (min_le_left _ _)]
  have hs1 : s < 1 := hs.trans_le (min_le_left _ _)
  have hsC : s < C₁⁻¹ := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hsM : s * (4 * C₁ * M + 1) ≤ 1 := by
    have h2 := (hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rwa [← one_div, le_div_iff₀ (by positivity)] at h2
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hrs : C₁ / √r ≤ s / 2 := by
    have h2 := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    rw [div_le_iff₀ (Real.sqrt_pos.2 hr0), mul_comm, ← div_le_iff₀ (by positivity)]
    exact Real.le_sqrt_of_sq_le h2
  have hw := (hK₁ r ((le_max_left _ _).trans ((le_max_left _ _).trans hr)) (fun _ => l) (fun _ => v)
    (fun _ => x) (ball 0 2) Φ J q isOpen_ball (convex_ball _ _) subset_rfl hΦ hq hq1
    fun p hp => ⟨hD _ _, hx p hp⟩).1
  have hps : closedBall p (s / 2) ⊆ closedBall 0 s := closedBall_subset_closedBall' (by
    linarith [mem_closedBall.1 hp])
  have hs2 : closedBall (0 : ℂ × ℂ) s ⊆ ball 0 2 := closedBall_subset_ball (by linarith)
  have hp2 : p ∈ ball 0 2 := hs2 (hps (mem_closedBall_self (by positivity)))
  have h2 := hST J r (ball 0 2) _ _ ((le_max_right _ _).trans ((le_max_left _ _).trans hr))
    isOpen_ball (hΦ.isNearlyStandard.of_le (le_max_left _ _)) (hw.of_le hr0 (le_max_right _ _)) p
    (s / 2) hrs (by linarith) (hps.trans hs2) ?_
  · rw [norm_fieldCoordinate hn (v := fun _ => v) (hv1 _) (hq1 p hp2).1 (hq1 p hp2).2, div_pow,
      Real.sq_sqrt (hl0 _).le, le_div_iff₀ (hl0 _)] at h2
    linarith [hl0 (Φ p).2]
  let m (y : Y) : ℝ :=
    r * (l y - ∑ k, spinorVector (direction he u y) (x.2 y) k * v y k) + 2 * κ
  have hsmooth := (hx 0 (mem_ball_self two_pos)).smooth
  have hm : Continuous m := by
    refine (continuous_const.mul (hl.sub (continuous_finsetSum _ fun k _ =>
      Continuous.mul ?_ ((continuous_apply k).comp hv)))).add continuous_const
    have h3 : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hsmooth.2
    exact ((isSmoothFunctionFamily_spinorVector hdir h3 k).contMDiff 0).continuous
  have hgm (y : Y) : 0 ≤ g y * m y := by
    by_cases hy : y ∈ N
    · exact mul_nonneg (hg0 y) ((mul_nonneg hr0.le (abs_nonneg _)).trans
        ((hxN y hy).mul_abs_sub_le hr0 (hv1 y) (hn y)))
    · rw [image_eq_zero_of_notMem_tsupport fun h => hy (hgN h), zero_mul]
  have hD0 : 0 ≤ D := by
    have h3 := (hD 0 (Φ p).2).one_le
    have h4 := hl0 (Φ p).2
    by_contra! h5
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h5.le h4.le]
  have hw1 (a : ℂ × ℂ) (ha : a ∈ ball 0 s) :
      r * |1 - ‖fieldCoordinate he u (fun _ => l) (fun _ => x) Φ q a‖ ^ 2| ≤
        D * (g (Φ a).2 * m (Φ a).2) := by
    have ha2 := hs2 (ball_subset_closedBall ha)
    have h3 := hl0 (Φ a).2
    rw [norm_fieldCoordinate hn (v := fun _ => v) (hv1 _) (hq1 a ha2).1 (hq1 a ha2).2, div_pow,
      Real.sq_sqrt h3.le, (hg1 a ha).2, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((hx a ha2).mul_abs_sub_le hr0 (hv1 _) (hn _)) hD0)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hr0.le
    rw [← div_self h3.ne', ← sub_div, abs_div, abs_of_pos h3, div_le_iff₀ h3, mul_right_comm]
    exact le_mul_of_one_le_left (abs_nonneg _) (hD 0 (Φ a).2).one_le
  have := isLocallyFiniteMeasure_frameVolume he
  have h3 : ∫ y, g y * m y ∂frameVolume e ≤ ((|C₀| + 2 * |κ|) * C₃ + 1) * s ^ 3 := by
    have hm' : Continuous fun y => m y - 2 * κ := hm.sub continuous_const
    have i1 : Integrable (fun y => g y * (m y - 2 * κ)) (frameVolume e) :=
      (hg.continuous.mul hm').integrable_of_hasCompactSupport (.of_compactSpace _)
    have i2 : Integrable (fun y => 2 * κ * g y) (frameVolume e) :=
      (continuous_const.mul hg.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have i3 : ∫ y, g y * m y ∂frameVolume e = ∫ y, g y * (m y - 2 * κ) ∂frameVolume e +
        2 * κ * ∫ y, g y ∂frameVolume e := by
      rw [← integral_const_mul, ← integral_add i1 i2]
      exact integral_congr_ae (ae_of_all _ fun y => by ring)
    have i4 : ∫ y, g y * (m y - 2 * κ) ∂frameVolume e ≤ C₀ * ∫ y, g y ∂frameVolume e + s ^ 3 := by
      refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun y => ?_)) hI
      simp only [m, add_sub_cancel_right]
    have i5 : 0 ≤ ∫ y, g y ∂frameVolume e := integral_nonneg hg0
    have i6 : (C₀ + 2 * κ) * ∫ y, g y ∂frameVolume e ≤ (|C₀| + 2 * |κ|) * (C₃ * s ^ 3) :=
      mul_le_mul (by linarith [le_abs_self C₀, le_abs_self κ]) hgI i5 (by positivity)
    linarith
  have h4 : ∫ a in ball 0 s, g (Φ a).2 * m (Φ a).2 ≤
      C₂ * (C₃ * s) * (((|C₀| + 2 * |κ|) * C₃ + 1) * s ^ 3) :=
    (hint _ _ Φ J isOpen_ball (hΦ.mono (ball_subset_closedBall.trans hs2)) (Φ 0).1 (C₃ * s)
      (by positivity) (fun a ha => (hg1 a ha).1) (fun y => g y * m y) (hg.continuous.mul hm)
        hgm).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h5 : IntegrableOn (fun a => r *
      |1 - ‖fieldCoordinate he u (fun _ => l) (fun _ => x) Φ q a‖ ^ 2|) (ball 0 s) :=
    ((continuousOn_const.mul (continuousOn_const.sub
      ((hw.contDiffOn.continuousOn.mono hs2).norm.pow 2)).abs).integrableOn_compact
        (isCompact_closedBall 0 s)).mono_set ball_subset_closedBall
  have h6 : IntegrableOn (fun a => D * (g (Φ a).2 * m (Φ a).2)) (ball 0 s) := by
    refine (continuousOn_const.mul (((hg.continuous.mul hm).comp continuous_snd).comp_continuousOn
      (hΦ.contMDiffOn.continuousOn.mono hs2))).integrableOn_compact
        (isCompact_closedBall 0 s) |>.mono_set ball_subset_closedBall
  have h7 : ball p (s / 2) ⊆ ball 0 s := ball_subset_ball' (by linarith [mem_closedBall.1 hp])
  have h8 := (setIntegral_mono_set h5 (ae_of_all _ fun a => by positivity)
    (ae_of_all _ h7)).trans (setIntegral_mono_on h5 h6 measurableSet_ball hw1)
  have h9 := (h8.trans_eq (integral_const_mul D _)).trans (mul_le_mul (le_abs_self D) h4
    (setIntegral_nonneg measurableSet_ball fun a _ => hgm _) (abs_nonneg D))
  have h10 : 0 ≤ (1 - 4 * C₁ * M * s) * s ^ 3 := mul_nonneg (by linarith) (by positivity)
  have h11 : 0 ≤ (1 - s) * s ^ 2 := mul_nonneg (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_left h9 hC₁.le).trans ?_
  have h12 : C₁ * (|D| * (C₂ * (C₃ * s) * (((|C₀| + 2 * |κ|) * C₃ + 1) * s ^ 3))) =
    C₁ * M * s * s ^ 3 := by ring
  rw [h12]
  nlinarith

/-- **Small masses are near the vacuum**, for solutions that do not change in time: if the defect
has a small integral near a point, the part of the spinor along the vacuum is at least as large as
the vacuum at the points near it, up to a small number. -/
theorem exists_cutOff_le_norm_sq [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {l : Y → ℝ} {v : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ l) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
    (hl0 : ∀ y, 0 < l y) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {y₀ : Y} {N : Set Y} (hN : N ∈ 𝓝 y₀)
    (D E C₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (g : Y → ℝ) (c R : ℝ), 0 < c ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y, 0 ≤ g y) ∧
      tsupport g ⊆ N ∧ ∀ᶠ y in 𝓝 y₀, ∀ r, R ≤ r → ∀ x : MonopoleFloer.Field Y,
        (∀ t, ∀ z ∈ N, IsPathAt he u (fun _ => l) (fun _ => v) r (fun _ => x) t z) →
        (∀ z ∈ N, ‖x.2 z‖ ≤ D) → ∫ z in N, r * |l z - ‖x.2 z‖ ^ 2| ∂frameVolume e ≤ E →
        ∫ z, g z * (r * (l z - ∑ k, spinorVector (direction he u z) (x.2 z) k * v z k))
          ∂frameVolume e ≤ C₀ * ∫ z, g z ∂frameVolume e + c →
          l y ≤ ‖alphaPart (v y) (direction he u y) (x.2 y)‖ ^ 2 + δ := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨D₀, hD₀⟩ := exists_isFieldAt_const he hl hv hl0 hv1
  have hD (t : ℝ) (y : Y) : IsFieldAt e (max D D₀) (fun _ => l) (fun _ => v) t y :=
    (hD₀ t y).mono (le_max_right _ _)
  obtain ⟨N₁, ⟨hN₁, hN₁c⟩, hN₁N⟩ := (compact_basis_nhds y₀).mem_iff.1 hN
  obtain ⟨N₂, ⟨hN₂, hN₂c⟩, hN₂N⟩ := (compact_basis_nhds y₀).mem_iff.1 (interior_mem_nhds.2 hN₁)
  have hAB : Icc (-1 : ℝ) 1 ×ˢ N₂ ⊆ interior (Icc (-2 : ℝ) 2 ×ˢ N₁) := by
    rw [interior_prod_eq, interior_Icc]
    exact prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) hN₂N
  obtain ⟨κ, hκ, hin⟩ := exists_isBoundedAt_inside hdir hn (max D D₀) (4 * |E|)
    (isCompact_Icc.prod hN₁c) (isCompact_Icc.prod hN₂c) hAB
  have hW : (Icc (-1 : ℝ) 1 ×ˢ N₂) ∩ {p | ‖imQ (v p.2) - imQ (v y₀)‖ +
      ‖imQ (direction he u p.2) - imQ (direction he u y₀)‖ < 1} ∈ 𝓝 ((0 : ℝ), y₀) := by
    have h1 : Continuous fun p : ℝ × Y => ‖imQ (v p.2) - imQ (v y₀)‖ +
        ‖imQ (direction he u p.2) - imQ (direction he u y₀)‖ :=
      ((imQCLM.continuous.comp (hv.continuous.comp continuous_snd)).sub continuous_const).norm.add
        ((imQCLM.continuous.comp (hdir.continuous.comp continuous_snd)).sub continuous_const).norm
    exact inter_mem (prod_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num)) hN₂)
      (h1.continuousAt.eventually_lt_const (by simp))
  obtain ⟨K, Φ, J, hΦ, hΦW, hΦ0, -⟩ := exists_isFieldChart_const he hv hv1 (0, y₀) hW
  obtain ⟨q, hq, hq1⟩ := exists_unit_section hdir hn (LargeField.isSmoothFunctionFamily_const hv)
    hΦ.contMDiffOn (fun p _ => hv1 _) (mem_ball_self two_pos) fun p hp => by
      rw [hΦ0]
      exact (hΦW hp).2.le
  obtain ⟨s, g, c, R, hs0, hs1, hc, hg, hg0, hgN, hR⟩ := exists_cutOff_le_norm_sq_alphaField hdir hn
    (κ := κ) hl.continuous hv.continuous hl0 hv1 hD hΦ hq hq1 (N := N₂) (by rwa [hΦ0]) C₀
  obtain ⟨c₁, hc₁, hbar⟩ := exists_barrier he K
  obtain ⟨h, hh, hh1, hh2, hh0, hhs⟩ := hbar (fun _ => v) (ball 0 2) Φ J isOpen_ball hΦ 0 s hs0 hs1
    (closedBall_subset_ball (by linarith))
  obtain ⟨C₂, hC₂, hdec⟩ := exists_one_sub_norm_sq_alphaField_le hdir hn (max D D₀) κ
  have h1 : ∀ᶠ r : ℝ in atTop, C₂ * Real.exp (-(√r * (c₁ * s / 2) / C₂)) + C₂ / r ≤
      δ / max D D₀ := by
    have h2 : Tendsto (fun r : ℝ => √r * (c₁ * s / 2) / C₂) atTop atTop :=
      (Real.tendsto_sqrt_atTop.atTop_mul_const (by positivity)).atTop_div_const hC₂
    have h3 := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp h2).const_mul C₂).add
      (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun r : ℝ => C₂ / r) atTop (𝓝 0))
    rw [mul_zero, add_zero] at h3
    exact (h3.eventually_lt_const (div_pos hδ
      (one_pos.trans_le (hD 0 y₀).length_bounds.1))).mono fun r hr => hr.le
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 h1
  refine ⟨g, c, max (max κ R) (max (max C₂ R₁) ((1 / s) ^ 2)), hc, hg, hg0,
    hgN.trans (hN₂N.trans (interior_subset.trans hN₁N)), ?_⟩
  have h2 : ∀ᶠ y in 𝓝 y₀, c₁ * s / 2 < h 0 y := by
    rw [hΦ0] at hh0
    refine (hh.contMDiff 0).continuous.continuousAt.eventually_const_lt ?_
    rw [hh0]
    linarith [mul_pos hc₁ hs0]
  filter_upwards [h2] with y hy r hr x hx hxD hxE hxg
  obtain ⟨⟨hrκ, hrR⟩, ⟨hrC, hrR₁⟩, hrs⟩ := (max_le_iff.1 hr).imp max_le_iff.1
    fun h => (max_le_iff.1 h).imp max_le_iff.1 id
  have hr0 : 0 < r := hC₂.trans_le hrC
  have hxs := (hx 0 y₀ (mem_of_mem_nhds hN)).smooth
  have hb : ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ N₂,
      IsBoundedAt he u (fun _ => l) (fun _ => v) κ r (fun _ => x) p.1 p.2 := by
    refine hin (fun _ => l) (fun _ => v) r (fun _ => x) hrκ (fun p hp => ⟨hD _ _,
      hx _ _ (hN₁N hp.2), (hxD _ (hN₁N hp.2)).trans (le_max_left _ _)⟩) ?_ ?_
    · simpa using mul_nonneg (mul_nonneg zero_le_four (abs_nonneg E)) (sq_nonneg r)
    · have h4 := setIntegral_prod_mul (μ := volume) (ν := frameVolume e) (fun _ : ℝ => (1 : ℝ))
        (fun z => r * |l z - ‖x.2 z‖ ^ 2|) (Icc (-2) 2) N₁
      simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc] at h4
      have h5 : IntegrableOn (fun z => r * |l z - ‖x.2 z‖ ^ 2|) N (frameVolume e) := by
        have h6 : IsSmoothFunctionFamily fun _ : ℝ => x.2 := hxs.2
        exact (Continuous.integrable_of_hasCompactSupport (continuous_const.mul
          (hl.continuous.sub ((h6.contMDiff 0).continuous.norm.pow 2)).abs)
            (.of_compactSpace _)).integrableOn
      have h6 := setIntegral_mono_set h5 (ae_of_all _ fun z => by positivity) (ae_of_all _ hN₁N)
      rw [show max ((2 : ℝ) - -2) 0 = 4 by norm_num] at h4
      exact h4.trans_le (mul_le_mul_of_nonneg_left (h6.trans (hxE.trans (le_abs_self E)))
        zero_le_four)
  have h3 := hR r hrR x (fun p hp => hb _ (hΦW hp).1)
    (fun z hz => hb (0, z) ⟨by norm_num, hz⟩) hxg
  have hA : IsCompact (Φ '' closedBall 0 s) := (isCompact_closedBall 0 s).image_of_continuousOn
    (hΦ.contMDiffOn.continuousOn.mono (closedBall_subset_ball (by linarith)))
  have h4 := hdec r hrC (fun _ => l) (fun _ => v) (fun _ => x)
    (LargeField.isSmoothFunctionFamily_const hl) (LargeField.isSmoothFunctionFamily_const hv)
    hxs h hh hh1 (fun t z => (neg_le_neg ?_).trans (hh2 t z)) _ hA
    hhs ?_ 0 y ((by positivity : 0 < c₁ * s / 2).trans hy)
  · have h5 := (hD 0 y).length_bounds
    have h6 := h4.trans ((add_le_add_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy.le (Real.sqrt_nonneg r)) hC₂.le)))
        hC₂.le) _).trans (hR₁ r hrR₁))
    have h7 := mul_le_mul_of_nonneg_left h6 h5.2.1.le
    have h8 : l y * (δ / max D D₀) ≤ δ := by
      rw [mul_div_left_comm]
      exact mul_le_of_le_one_right hδ.le (div_le_one_of_le₀ h5.2.2 (h5.2.1.le.trans h5.2.2))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ h5.2.1.ne', alphaField] at h7
    linarith
  · exact Real.le_sqrt_of_sq_le hrs
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨hD _ _, hb _ (hΦW (closedBall_subset_ball (by linarith) hp)).1, h3 p hp⟩

end SeibergWitten.MovingPath

/-
Solutions of the Seiberg-Witten equations with bounded mass in coordinates.
-/
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxDecay
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxTorsion
import Canon.Lemmas.SeibergWitten.VortexPosition.Trajectory

/-!
# Solutions in boxes

In coordinates of the product of the line with a three-manifold the first part of a solution with
bounded mass is a vortex section. The part of type `(0, 2)` of its curvature is small as a
distribution, and the trace of the curvature is given by the vortex equation.

## Main result

* `SeibergWitten.VortexPosition.exists_isVortexSection_of_isThickPath`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set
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
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hv1 hb

/-- The bounds of a solution with bounded mass. -/
theorem exists_bounds_of_isThickPath (E : ℝ) : ∃ κ, 1 ≤ κ ∧ ∀ r, κ ≤ r → ∀ z,
    IsThickPath he u v b E r z → (∀ t y k, |MonopoleFloer.starCurvature he u (z t).1 y k| ≤ κ * r) ∧
      ∀ t y, ‖(z t).2 y‖ ^ 2 ≤ 2 ∧ 0 ≤ 1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r ∧
        r * ‖betaPath he u v z t y‖ ^ 2 ≤ κ * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r) ∧
        ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
          (r + κ * √r) * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r) + κ := by
  obtain ⟨κ₁, hκ₁, h₁⟩ :=
    exists_abs_starCurvature_path_le_of_energy (he := he) hdir hn hv hv1 hb |E|
  obtain ⟨κ₂, hκ₂, h₂⟩ := exists_norm_antiSelfDual_le (he := he) hdir hn hv hv1 hb E
  obtain ⟨κ₃, hκ₃, h₃⟩ := exists_norm_sq_spinor_le (he := he) hdir hn hv hv1 hb
  obtain ⟨κ₄, hκ₄, h₄⟩ := exists_norm_sq_betaPath_le (he := he) hdir hn hv hv1 hb
  refine ⟨1 + κ₁ + κ₂ + κ₃ + κ₄, by linarith, fun r hr z hz => ?_⟩
  set κ := 1 + κ₁ + κ₂ + κ₃ + κ₄
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB⟩ := hz.exists_le
  have hB' t y := (hB t y).1
  have hF := h₁ r (by linarith) z B hz.toIsPath hB' fun s =>
    (integral_sum_deriv_sq_le he hr0.le hz.smooth (hz.energy_le s)).trans (by
      rw [sq]
      exact mul_le_mul (le_abs_self E) (le_mul_of_one_le_left hr0.le hr1) hr0.le (abs_nonneg E))
  refine ⟨fun t y k => (hF t y k).trans (by gcongr; linarith), fun t y => ?_⟩
  have h5 := h₂ r (by linarith) z (max B (κ₁ * r)) hz.toIsPath (fun t y => (hB' t y).trans
    (le_max_left _ _)) (fun t y k => (hF t y k).trans (le_max_right _ _)) hz.mass_le t y
  have h6 := h₃ r hr0 z B hz.toIsPath hB' t y
  have h7 := h₄ r (by linarith) z B hz.toIsPath hB' t y
  have h8 : κ₃ / r ≤ κ / r := by gcongr; linarith
  have h9 : κ₃ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have h10 : 0 ≤ κ / r := by positivity
  have h11 := norm_sq_spinor_eq (he := he) (u := u) (z := z) hn hv1 t y
  have h12 := sq_nonneg ‖betaPath he u v z t y‖
  have h13 : 0 ≤ 1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r := by linarith
  refine ⟨by linarith, h13, h7.trans ?_, h5.trans (add_le_add ?_ (by linarith))⟩
  · have h14 := nonneg_of_mul_nonneg_right (le_trans (by positivity) h7) hκ₄
    gcongr <;> linarith
  · calc (r + κ₂ * √r) * (1 - ‖alphaPath he u v z t y‖ ^ 2) ≤
          (r + κ₂ * √r) * (1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r) := by
            gcongr
            linarith
      _ ≤ _ := by
        gcongr
        linarith

/-- **Solutions in boxes**: the first part of a solution is a vortex section, the part of type
`(0, 2)` of its curvature is small as a distribution, and the trace is given by the vortex
equation. -/
theorem exists_isVortexSection_of_isThickPath {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {q : ℂ × ℂ → ℍ[ℝ]} {U V : Set (ℂ × ℂ)} (hUc : IsCompact (closure U)) (hUV : closure U ⊆ V)
    (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J) (hq : ContDiffOn ℝ ∞ q V)
    (hq1 : ∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) {C : ℝ}
    (hJ : IsNearlyStandard J C U) (E : ℝ) : ∃ K, ∀ r, K ≤ r → ∀ z, IsThickPath he u v b E r z →
      let w := lineCoordinate he u v z Φ q
      let A := lineConnection he u (fun t => (z t).1) Φ q
      IsVortexSection J K r U w A ∧ HasSmallTorsion J K r U w A ∧ ∀ L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ,
        (∀ p ∈ U, ∀ x, L p (I • x) = J p (L p x) ∧
          ‖boxQuaternion he Φ p (L p x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) →
        HasVortexTrace L K r U w A := by
  obtain ⟨κ, hκ, h0⟩ := exists_bounds_of_isThickPath (he := he) hdir hn hv hv1 hb E
  have hJ2 p (hp : p ∈ U) (x : ℂ × ℂ) : ‖J p x‖ ≤ 2 * ‖x‖ := by
    have e1 := hJ.norm_sub_smul_le p hp x
    have e2 := norm_le_norm_sub_add (J p x) (I • x)
    rw [norm_smul, norm_I, one_mul] at e2
    linarith [norm_nonneg x]
  have hq2 p hp := (hq1 p hp).1
  have hκ5 : 0 < 5 * κ := by linarith
  obtain ⟨K₁, h1⟩ := exists_isVortexSection hdir hn hv hv1 hb hUc hUV hV hΦ hq hq1 hJ (5 * κ)
  obtain ⟨K₂, hK₂, h2⟩ :=
    exists_hasVortexTrace hUc hUV hV hΦ hdir hn hv hv1 hb hq hq1 hκ5.le
  obtain ⟨K₃, C₃, hK₃, hC₃, h3⟩ := exists_abs_integral_curvature_sub_le hdir hn hv hv1 hb hUc hUV hV
    hΦ hq hq2 subset_closure hJ2 κ
  obtain ⟨K₄, hK₄, h4⟩ := exists_one_sub_norm_sq_alphaPath_le_of_closedBall hdir hn hv hv1 hb hUc
    hUV hV hΦ
  obtain ⟨K₅, hK₅, h5⟩ := exists_abs_connectionCurvature_le hdir hn hv1 hb hUc hUV hV hΦ hq hq2 hκ5
  have hK₁ := abs_nonneg K₁
  have hK₄5 : 0 ≤ K₅ * (K₄ + 5 * κ + 1) := by positivity
  refine ⟨2 * |K₁| + K₂ + K₃ + C₃ + K₄ + K₅ * (K₄ + 5 * κ + 1) + κ, fun r hr z hz => ?_⟩
  set K := 2 * |K₁| + K₂ + K₃ + C₃ + K₄ + K₅ * (K₄ + 5 * κ + 1) + κ
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨B, hB⟩ := hz.exists_le
  have hB1 t y := (hB t y).1
  have hB2 t y := (hB t y).2
  obtain ⟨hF, hz0⟩ := h0 r (by linarith) z hz
  have hκr : κ / r ≤ 1 := (div_le_one hr0).2 (by linarith)
  have hκr' : r * (κ / r) = κ := mul_div_cancel₀ _ hr0.ne'
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hsr : √r ≤ r := by nlinarith [Real.mul_self_sqrt hr0.le]
  have hκs : κ ≤ κ * √r := le_mul_of_one_le_right (by linarith) hs1
  have hκs' : κ * √r ≤ κ * r := by gcongr
  have hm t y : 1 - ‖alphaPath he u v z t y‖ ^ 2 + κ / r ≤ 2 := by
    linarith [sq_nonneg ‖alphaPath he u v z t y‖]
  have hm' t y := mul_le_mul_of_nonneg_left (hm t y) (by positivity : 0 ≤ κ * √r)
  have hw p (hp : p ∈ U) : ‖lineCoordinate he u v z Φ q p‖ = ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ :=
    norm_lineCoordinate hn hv1 (hq1 p (hUV (subset_closure hp)))
  refine ⟨IsVortexSection.of_le (h1 r (by linarith [le_abs_self K₁]) z B hz.toIsPath hB1 hB2
    (fun t y k => (hF t y k).trans (by gcongr; linarith)) fun p hp => ?_) hr0 (by linarith),
    ⟨fun p hp => ?_, fun p s hs hp hα => ?_, fun h hh hc hhU x y => ?_⟩, fun L hL p hp => ?_⟩
  · obtain ⟨-, -, -, h6⟩ := hz0 (Φ p).1 (Φ p).2
    have h7 := hm' (Φ p).1 (Φ p).2
    linarith
  · rw [hw p hp]
    have h6 : κ / r ≤ K / r := by gcongr; linarith
    linarith [(hz0 (Φ p).1 (Φ p).2).2.1]
  · have hpU := hp (mem_closedBall_self hs)
    have h6 := h4 r (by linarith) z B hz.toIsPath hB1 p s hs hp fun x hx => by
      rw [← hw x (hp hx)]
      linarith [hα x hx]
    have h7 : Real.exp (-(√r * s / K₄)) ≤ Real.exp (-(√r * s / K)) := by
      gcongr
      linarith
    have h8 : K₄ * (Real.exp (-(√r * s / K₄)) + 1 / r) ≤
        K₄ * (Real.exp (-(√r * s / K)) + 1 / r) := by gcongr
    set m := Real.exp (-(√r * s / K))
    have hm0 : 0 < m := Real.exp_pos _
    rw [hw p hpU]
    refine ⟨h6.trans (h8.trans (by gcongr; linarith)), fun x y => ?_⟩
    obtain ⟨b1, b2, b3, b4⟩ := hz0 (Φ p).1 (Φ p).2
    have h9 : κ / r ≤ 5 * κ / r := by gcongr; linarith
    have h10 : r * (5 * κ / r) = 5 * κ := mul_div_cancel₀ _ hr0.ne'
    have h11 := mul_le_mul_of_nonneg_left (h6.trans h8) hr0.le
    have h12 : r * (K₄ * (m + 1 / r)) = K₄ * (r * m) + K₄ := by field_simp
    refine (h5 r hr1 z hz.toIsPath p hpU _ rfl b1 (b3.trans ?_) (b4.trans ?_) x y).trans ?_
    · exact mul_le_mul (by linarith) (add_le_add le_rfl h9) b2 hκ5.le
    · have h13 : r + κ * √r ≤ 5 * κ * r := by
        have h14 := mul_le_mul_of_nonneg_right hκ hr0.le
        linarith
      have h14 := mul_le_mul h13 (add_le_add_right h9 (1 - ‖alphaPath he u v z (Φ p).1
        (Φ p).2‖ ^ 2)) b2 (by positivity)
      linarith
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        (norm_nonneg _)
      have h13 : 0 ≤ r * m := by positivity
      have h14 : r * (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + 5 * κ / r) + 1 ≤
          (K₄ + 5 * κ + 1) * (r * m + 1) := by
        have h15 : 0 ≤ (5 * κ + 1) * (r * m) := by positivity
        linarith
      have h15 := mul_le_mul_of_nonneg_left h14 hK₅
      have h16 : K₅ * (K₄ + 5 * κ + 1) * (r * m + 1) ≤ K * (r * m + 1) := by
        gcongr
        linarith
      linarith
  · have h6 := h3 K r (by linarith) hr z B _ rfl hz.toIsPath hB1 hB2 hF h hh hhU x y
    have h7 : ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
        (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 + K / r)) =
        ∫ p, (|h p| + (‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) *
          (1 - ‖lineCoordinate he u v z Φ q p‖ ^ 2 + K / r)) := by
      refine integral_congr_ae (.of_forall fun p => ?_)
      dsimp only
      by_cases hp : p ∈ U
      · rw [hw p hp]
      · have h8 := FieldParts.eq_zero_of_notMem (g := fderiv ℝ h)
          ((tsupport_fderiv_subset ℝ).trans hhU) hp
        rw [norm_eq_zero.2 h8.1, norm_eq_zero.2 h8.2, add_zero, zero_mul, zero_mul]
    refine h6.trans ?_
    rw [← h7]
    refine mul_le_mul_of_nonneg_right (by gcongr; linarith) (integral_nonneg fun p =>
      add_nonneg (abs_nonneg _) (mul_nonneg (by positivity) ?_))
    have h8 : κ / r ≤ K / r := by gcongr; linarith
    linarith [(hz0 (Φ p).1 (Φ p).2).2.1]
  · have h6 := h2 r hr1 z hz.toIsPath (fun p hp => ?_) L hL p hp
    · have h7 : K₂ ≤ K := by linarith
      exact ⟨fun x => ⟨(h6.1 x).1.trans (by gcongr), (h6.1 x).2.trans (by gcongr)⟩,
        fun x hx => (h6.2 x hx).trans (by gcongr)⟩
    · obtain ⟨b1, b2, b3, b4⟩ := hz0 (Φ p).1 (Φ p).2
      have h7 := hm (Φ p).1 (Φ p).2
      have h8 := mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ κ)
      have h9 := mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ r + κ * √r)
      have h10 := mul_le_mul_of_nonneg_right hκ hr0.le
      exact ⟨b1, by linarith, by linarith⟩

end SeibergWitten.VortexPosition

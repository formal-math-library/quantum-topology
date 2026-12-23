/-
Solutions of the Seiberg-Witten equations for a large moving field are vortex sections in charts.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartTorsion
import Canon.Lemmas.SeibergWitten.MovingPath.Decay
import Canon.Lemmas.SeibergWitten.MovingPath.ExcessDecay
import Canon.Lemmas.SeibergWitten.MovingPath.LineBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.Constants

/-!
# Solutions for a moving field in charts

In coordinates the part of a solution along the vacuum is a vortex section, if the solution has the
expected size.  The part of type `(0, 2)` of its curvature is small as a distribution, and the trace
is given by the vortex equation.  The constant only depends on bounds for the derivatives of the
field and of the coordinates.

## Main result

* `SeibergWitten.MovingPath.exists_isVortexSection`
-/

open Complex EmbeddedContact MeasureTheory Metric Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
include hdir hn

/-- **Away from its zeros** a solution is near the vacuum, and its curvature is small. -/
theorem exists_decay (D κ K : ℝ) : ∃ C, 1 ≤ C ∧ ∀ r, C ≤ r → ∀ l v z V Φ J, IsOpen V →
    IsFieldChart he v K V Φ J → (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) → ∀ p s, 1 ≤ √r * s → s ≤ 1 →
    closedBall p s ⊆ V → (∀ x ∈ closedBall p s,
      l (Φ x).1 (Φ x).2 ≤ 2 * ‖alphaField he u v z (Φ x).1 (Φ x).2‖ ^ 2) →
    1 - ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 / l (Φ p).1 (Φ p).2 ≤
        C * (Real.exp (-(√r * s / C)) + 1 / r) ∧
      excess he u l r z (Φ p).1 (Φ p).2 ≤ C * (√r * Real.exp (-(√r * s / C)) + 1) := by
  obtain ⟨c, hc, h1⟩ := exists_barrier he K
  obtain ⟨C₁, hC₁, h2⟩ := exists_one_sub_norm_sq_alphaField_le hdir hn D κ
  obtain ⟨C₂, hC₂, h3⟩ := exists_excess_le hdir hn D κ
  have hC₁c : 0 ≤ C₁ / c := by positivity
  have hC₂c : 0 ≤ C₂ / c := by positivity
  refine ⟨1 + C₁ + C₂ + C₁ / c + C₂ / c, by linarith,
    fun r hr l v z V Φ J hV hΦ hz p s hs hs1 hp hα => ?_⟩
  set C := 1 + C₁ + C₂ + C₁ / c + C₂ / c
  have hC : 1 ≤ C := by linarith
  have hr0 : 0 < √r := Real.sqrt_pos.2 (by linarith)
  have hs0 : 0 < s := pos_of_mul_pos_right (by linarith) hr0.le
  obtain ⟨h, k1, k2, k3, k4, k5⟩ := h1 v V Φ J hV hΦ p s hs0 hs1 hp
  have hpV := hp (mem_closedBall_self hs0.le)
  have k6 t y : -√r ≤ pathLaplacian e h t y :=
    (neg_le_neg ((div_le_iff₀ hs0).2 hs)).trans (k3 t y)
  have k7 : IsCompact (Φ '' closedBall p s) :=
    (isCompact_closedBall _ _).image_of_continuousOn (hΦ.contMDiffOn.continuousOn.mono hp)
  have k8 : ∀ x ∈ Φ '' closedBall p s, IsFieldAt e D l v x.1 x.2 ∧
      IsBoundedAt he u l v κ r z x.1 x.2 ∧ l x.1 x.2 ≤ 2 * ‖alphaField he u v z x.1 x.2‖ ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hz x (hp hx)).1, (hz x (hp hx)).2, hα x hx⟩
  have k9 : 0 < h (Φ p).1 (Φ p).2 := by
    rw [k4]
    positivity
  have k10 {B : ℝ} (hB : 0 < B) (hBC : B / c ≤ C) :
      Real.exp (-(√r * h (Φ p).1 (Φ p).2 / B)) ≤ Real.exp (-(√r * s / C)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [k4, div_le_div_iff₀ (by linarith) hB]
    rw [div_le_iff₀ hc] at hBC
    calc √r * s * B ≤ √r * s * (C * c) := by gcongr
      _ = _ := by ring
  constructor
  · refine (h2 r (by linarith) l v z (hz p hpV).1.smooth_length (hz p hpV).1.smooth_direction
      (hz p hpV).2.smooth h k1 k2 k6 _ k7 k5 k8 _ _ k9).trans ?_
    rw [mul_add, mul_one_div]
    exact add_le_add (mul_le_mul (by linarith) (k10 hC₁ (by linarith)) (Real.exp_pos _).le
      (by linarith)) (div_le_div_of_nonneg_right (by linarith) (by linarith))
  · refine (h3 r (by linarith) l v z h k1 k2 k6 _ k7 k5 k8 _ _ k9).trans ?_
    exact mul_le_mul (by linarith) (add_le_add_left (mul_le_mul_of_nonneg_left
      (k10 hC₂ (by linarith)) hr0.le) 1) (by positivity) (by linarith)

/-- **Solutions for a moving field in charts** are vortex sections.  The part of type `(0, 2)` of
their curvature is small as a distribution, and the trace is given by the vortex equation. -/
theorem exists_isVortexSection (D κ K : ℝ) : ∃ K', ∀ r, K' ≤ r → ∀ l v z V Φ J q, IsOpen V →
    Convex ℝ V → V ⊆ ball 0 2 → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    IsVortexSection J K' r V w A ∧ HasSmallTorsion J K' r V w A ∧
      ∀ L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ, (∀ p ∈ V, ∀ x, L p (I • x) = J p (L p x) ∧
        l (Φ p).1 (Φ p).2 * ‖boxQuaternion he Φ p (L p x)‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) →
        HasVortexTrace L K' r V w A := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_chart_bounds (he := he) (u := u) hdir hn D κ K
  obtain ⟨C₂, hC₂, h2⟩ := exists_decay hdir hn D κ K
  obtain ⟨C₃, hC₃, h3⟩ := exists_abs_integral_curvature_sub_le hdir hn D κ K
  obtain ⟨C₄, hC₄, h4⟩ := exists_hasVortexTrace hdir hn D κ K
  have hκ := abs_nonneg κ
  obtain ⟨N, hN⟩ : ∃ N, N = C₁ * (1 + C₁ + |κ|) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 8 * C₂ ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hM1 : 8 * C₂ ≤ M := by nlinarith
  have hCC : 0 ≤ C₁ * (2 * C₂ + C₁) := by positivity
  refine ⟨3 + 2 * C₁ + 3 * N + C₁ * (2 * C₂ + C₁) + 2 * C₂ + M + M ^ 2 + C₃ + C₄,
    fun r hr l v z V Φ J q hV hVc hV2 hΦ hq hq1 hz => ?_⟩
  intro w A
  have hM2 := sq_nonneg M
  set K' := 3 + 2 * C₁ + 3 * N + C₁ * (2 * C₂ + C₁) + 2 * C₂ + M + M ^ 2 + C₃ + C₄
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hs1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hsr : √r ≤ r := by nlinarith [Real.mul_self_sqrt hr0.le]
  have hK' : 0 < K' := by linarith
  have hb p (hp : p ∈ V) :=
    h1 r (by linarith) l v z V Φ J q hV hΦ hq hq1 p hp (hz p hp).1 (hz p hp).2
  have hwV : ContDiffOn ℝ ∞ w V := fun p hp => contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq
    (hz p hp).1.smooth_length (fun p hp => (hz p hp).1.length_bounds.2.1) (hz p hp).2.smooth p hp
  have hw p (hp : p ∈ V) :
      ‖w p‖ ^ 2 = ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 / l (Φ p).1 (Φ p).2 := by
    rw [(hb p hp).1, div_pow, Real.sq_sqrt (hz p hp).1.length_bounds.2.1.le]
  have hα p (hp : p ∈ V) (h : 1 / 2 ≤ ‖w p‖ ^ 2) :
      l (Φ p).1 (Φ p).2 ≤ 2 * ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ^ 2 := by
    rw [hw p hp, le_div_iff₀ (hz p hp).1.length_bounds.2.1] at h
    linarith
  -- the curvature
  have hA p (hp : p ∈ V) x y : |connectionCurvature A p x y| ≤ N * r * ‖x‖ * ‖y‖ := by
    refine ((hb p hp).2.2.2.1 x y).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
    have h5 : max 0 (excess he u l r z (Φ p).1 (Φ p).2) ≤ |κ| * r := max_le (by positivity)
      ((hz p hp).2.excess_le.trans (mul_le_mul (le_abs_self κ) hsr (Real.sqrt_nonneg r) hκ))
    have h6 : r * (1 - ‖w p‖ ^ 2 + C₁ / r) ≤ r + C₁ * r := by
      have h7 : r * (C₁ / r) = C₁ := mul_div_cancel₀ _ hr0.ne'
      nlinarith [sq_nonneg ‖w p‖]
    rw [hN, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hC₁
  refine ⟨?_, ⟨fun p hp => ?_, fun p s hs hp hwp => ?_, fun f hf hc hfV x y => ?_⟩, fun L hL =>
    (h4 r (by linarith) l v z V Φ J q hV hVc hΦ hq hq1 hz L hL).of_le hr0.le (by linarith)⟩
  · exact {
      contDiffOn := hwV
      contDiffOn_form := fun p hp => contDiffOn_lineConnection (a := fun t => (z t).1) hdir hV
        hΦ.contMDiffOn hq (hz p hp).2.smooth.1 p hp
      norm_le := fun p hp => (hb p hp).2.1
      norm_covariantDeriv_le := fun p hp x => ((hb p hp).2.2.1 x).1.trans (by gcongr; linarith)
      norm_sub_le := fun p hp x => ((hb p hp).2.2.1 x).2.trans (by gcongr; linarith)
      abs_curvature_le := fun p hp x y => (hA p hp x y).trans (by gcongr; linarith)
      curvature_le := fun p hp x => ((hb p hp).2.2.2.2.1 x).trans (by gcongr; linarith)
      abs_curvature_sub_le := fun p hp x y =>
        ((hb p hp).2.2.2.1 x y).2.trans (by gcongr; linarith)
      le_neg_curvature := fun p hp => by
        have a1 := (hb p hp).2.2.2.2.1 (1, 0)
        have a2 := (hb p hp).2.2.2.2.1 (0, 1)
        simp only [Prod.norm_def, norm_one, norm_zero, zero_le_one, sup_of_le_left, sup_of_le_right,
          one_pow, mul_one] at a1 a2
        have a3 : 2 * C₁ * √r ≤ K' * √r := by gcongr; linarith
        have a4 : 0 ≤ C₁ * √r := by positivity
        refine (hb p hp).2.2.2.2.2.2.trans ?_
        exact (mul_le_mul_of_nonneg_left (by linarith) hC₁).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      exists_norm_sq_lt := fun p hp hwp => by
        by_contra! hwq
        have a1 : closedBall p (M / √r) ⊆ closedBall p (K' / √r) :=
          closedBall_subset_closedBall (by gcongr; linarith)
        have a2 : √r * (M / √r) = M := mul_div_cancel₀ _ (by positivity)
        have a3 := (h2 r (by linarith) l v z V Φ J hV hΦ hz p (M / √r) (by linarith)
          ((div_le_one (by positivity)).2 (Real.le_sqrt_of_sq_le (by linarith))) (a1.trans hp)
            fun x hx => hα x (hp (a1 hx)) (hwq x (a1 hx))).1
        rw [← hw p (hp (mem_closedBall_self (by positivity))), a2] at a3
        have a4 : M / C₂ = 8 * C₂ := by
          rw [hM]
          field_simp
        have a5 : C₂ * Real.exp (-(8 * C₂)) ≤ 1 / 8 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith [Real.add_one_le_exp (8 * C₂)]
        have a6 : C₂ * (1 / r) ≤ 1 / 8 := by
          rw [mul_one_div, div_le_iff₀ hr0]
          linarith
        rw [a4, mul_add] at a3
        linarith }
  · have a1 : C₁ / r ≤ K' / r := by gcongr; linarith
    linarith [(hb p hp).2.2.2.2.2.1]
  · have hpV := hp (mem_closedBall_self hs)
    have hs2 : s ≤ 2 := by
      have a1 (c : ℝ) (hc : |c| ≤ s) : ‖p + (c • (1, 0) : ℂ × ℂ)‖ < 2 := mem_ball_zero_iff.1
        (hV2 (hp (by simpa [mem_closedBall, dist_eq_norm, Prod.norm_def] using hc)))
      have a2 := norm_sub_le (p + (s • (1, 0) : ℂ × ℂ)) (p + (-s) • (1, 0))
      have a3 : p + (s • (1, 0) : ℂ × ℂ) - (p + (-s) • (1, 0)) = (2 * s) • (1, 0) := by
        module
      rw [a3, norm_smul, Prod.norm_def] at a2
      simp only [norm_one, norm_zero, zero_le_one, sup_of_le_left, mul_one, norm_mul,
        Real.norm_ofNat, Real.norm_of_nonneg hs] at a2
      linarith [a1 s (abs_of_nonneg hs).le, a1 (-s) (by rw [abs_neg, abs_of_nonneg hs])]
    set E := Real.exp (-(√r * s / K'))
    have hE : 0 < E := Real.exp_pos _
    rcases le_or_gt 1 (√r * (s / 2)) with h5 | h5
    · have a1 : closedBall p (s / 2) ⊆ closedBall p s := closedBall_subset_closedBall (by linarith)
      obtain ⟨a2, a3⟩ := h2 r (by linarith) l v z V Φ J hV hΦ hz p (s / 2) h5 (by linarith)
        (a1.trans hp) fun x hx => hα x (hp (a1 hx)) (by linarith [hwp x (a1 hx)])
      have a4 : Real.exp (-(√r * (s / 2) / C₂)) ≤ E := by
        refine Real.exp_le_exp.2 (neg_le_neg ?_)
        rw [mul_div_assoc', div_div]
        gcongr
        linarith
      have a5 : C₂ * (Real.exp (-(√r * (s / 2) / C₂)) + 1 / r) ≤ C₂ * (E + 1 / r) := by gcongr
      rw [← hw p hpV] at a2
      refine ⟨(a2.trans a5).trans (by gcongr; linarith), fun x y => ?_⟩
      refine ((hb p hpV).2.2.2.1 x y).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))
      have a6 : max 0 (excess he u l r z (Φ p).1 (Φ p).2) ≤ C₂ * (r * E + 1) :=
        max_le (by positivity) (a3.trans (by gcongr))
      have a7 : r * (1 - ‖w p‖ ^ 2 + C₁ / r) ≤ C₂ * (r * E + 1) + C₁ := by
        have a8 := mul_le_mul_of_nonneg_left (a2.trans a5) hr0.le
        have a9 : r * (C₂ * (E + 1 / r)) = C₂ * (r * E + 1) := by field_simp
        have a10 : r * (C₁ / r) = C₁ := mul_div_cancel₀ _ hr0.ne'
        linarith
      have a8 : C₁ ≤ C₁ * (r * E + 1) := le_mul_of_one_le_right hC₁ (by
        have : 0 ≤ r * E := by positivity
        linarith)
      calc _ ≤ C₁ * ((2 * C₂ + C₁) * (r * E + 1)) := by gcongr; linarith
        _ = C₁ * (2 * C₂ + C₁) * (r * E + 1) := by ring
        _ ≤ K' * (r * E + 1) := by gcongr; linarith
    · have a1 : 1 ≤ 3 * E := by
        have a2 : √r * s / K' ≤ 2 / 3 := by
          rw [div_le_div_iff₀ hK' (by norm_num)]
          linarith
        linarith [Real.add_one_le_exp (-(√r * s / K'))]
      have a2 : 3 * E ≤ K' * E := by gcongr; linarith
      refine ⟨?_, fun x y => (hA p hpV x y).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (norm_nonneg _))⟩
      · rw [mul_add]
        have a3 : 0 ≤ K' * (1 / r) := by positivity
        linarith [sq_nonneg ‖w p‖]
      · calc N * r ≤ N * r * (3 * E) := le_mul_of_one_le_right (by positivity) a1
          _ = 3 * N * (r * E) := by ring
          _ ≤ K' * (r * E + 1) := mul_le_mul (by linarith) (by linarith) (by positivity) hK'.le
  · have a1 (c : ℝ) : ContinuousOn (fun q => 1 - ‖w q‖ ^ 2 + c) (tsupport f) :=
      ((continuousOn_const.sub (hwV.continuousOn.norm.pow 2)).add continuousOn_const).mono hfV
    have a2 : C₃ / r ≤ K' / r := by gcongr; linarith
    refine ((h3 r (by linarith) l v z V Φ J q hV hΦ hq hq1 hz f hf hc hfV x y).trans
      (mul_le_mul_of_nonneg_left (integral_mono (integrable_add_mul hf hc (a1 _))
        (integrable_add_mul hf hc (a1 _)) fun p => by gcongr) (by positivity))).trans
          (mul_le_mul_of_nonneg_right (by gcongr; linarith) (integral_nonneg fun p => ?_))
    by_cases hp : p ∈ tsupport f
    · have a3 : C₁ / r ≤ K' / r := by gcongr; linarith
      have a4 := (hb p (hfV hp)).2.2.2.2.2.1
      have a5 : 0 ≤ 1 - ‖w p‖ ^ 2 + K' / r := by linarith
      positivity
    · exact (abs_add_mul_eq_zero hp _).ge

end SeibergWitten.MovingPath

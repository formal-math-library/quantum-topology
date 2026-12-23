/-
Phases between two solutions whose zeros are near one surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.FarPhase
import Canon.Lemmas.SeibergWitten.MovingPath.FieldChart
import Canon.Lemmas.SeibergWitten.MovingPath.SheetPhase
import Canon.Lemmas.SeibergWitten.MovingPath.SteadySurface
import Canon.Lemmas.SeibergWitten.MovingPath.SurfaceDistance
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseCover

/-!
# Phases along a surface

The zeros of two solutions of the Seiberg-Witten equations for a large perturbation may be near one
surface that is holomorphic for the direction of the perturbation. Then the solutions differ by a
phase near each point, up to small errors. The constants do not depend on the time.

## Main result

* `SeibergWitten.MovingPath.IsSteadySurface.exists_hasPhaseNear`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The length and the direction of a field, and the scale of solutions. -/
private theorem field_eq {D r t : ℝ} {y : Y} {l : ℝ → Y → ℝ} {v W : ℝ → Y → Fin 3 → ℝ} (hr : 1 ≤ r)
    (hW : W t y = (r * l t y) • v t y) (hv : IsFieldAt e D l v t y) :
    fieldLength r W t y = l t y ∧ fieldDirection W t y = v t y ∧
      localScale W r t y ≤ 2 * D * √r ∧ √r ≤ D * localScale W r t y := by
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨hD, hl, hlD⟩ := hv.length_bounds
  have h1 : W t y ⬝ᵥ W t y = (r * l t y) ^ 2 := by
    rw [hW, smul_dotProduct, dotProduct_smul, hv.eventually_dotProduct_self.self_of_nhds]
    simp [sq]
  have h2 : √(W t y ⬝ᵥ W t y) = r * l t y := by rw [h1, Real.sqrt_sq (by positivity)]
  have h3 := localScale_pow_four (w := W) (t := t) (y := y) hr0.le
  have h4 : 0 < localScale W r t y := localScale_pos hr0
  have h5 : √r ^ 4 = r ^ 2 := by
    rw [show √r ^ 4 = (√r ^ 2) ^ 2 by ring, Real.sq_sqrt hr0.le]
  have h6 : r ^ (4 / 3 : ℝ) ≤ r ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  rw [h1] at h3
  refine ⟨?_, ?_, le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_,
    le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_⟩
  · rw [fieldLength, h2, mul_div_cancel_left₀ _ hr0.ne']
  · rw [fieldDirection, h2, hW, inv_smul_smul₀ (by positivity)]
  · have h7 : (D ^ 2 + 1) * r ^ 2 ≤ (2 * D) ^ 4 * r ^ 2 := by
      gcongr
      nlinarith [one_le_pow₀ (n := 2) hD]
    have h8 : (r * l t y) ^ 2 ≤ (r * D) ^ 2 := by gcongr
    rw [h3, mul_pow _ √r, h5]
    linarith
  · have h7 : r ^ 2 * 1 ≤ r ^ 2 * (D * l t y) ^ 2 := by
      gcongr
      exact one_le_pow₀ hv.one_le
    have h8 : D ^ 2 * (r * l t y) ^ 2 ≤ D ^ 4 * (r * l t y) ^ 2 := by
      gcongr
      norm_num
    have h9 : 0 ≤ D ^ 4 * r ^ (4 / 3 : ℝ) := by positivity
    rw [h5, mul_pow, h3]
    linarith

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {S : Set (ℝ × Y)}
  {O : Set Y} (hr : Tendsto r atTop atTop)

/-- The mass of the zeros of a solution in coordinates. -/
private theorem exists_mass_le
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) :
    ∃ C, 0 < C ∧ ∀ v V Φ J, IsOpen V → IsFieldChart he v K V Φ J → ∀ {r s M l z} {A : Set Y},
      0 ≤ r → IsCompact A → MapsTo Φ V (Icc s (s + 1) ×ˢ A) → IsSmoothFunctionFamily l →
      IsSmoothFamily z → ∫ p in Icc s (s + 1) ×ˢ A, r * |defect l z p.1 p.2|
        ∂(volume.prod (frameVolume e)) ≤ M →
      ∫ p in V, r * |defect l z (Φ p).1 (Φ p).2| ≤ C * M := by
  obtain ⟨C, hC, h⟩ := exists_setIntegral_chart_le he K
  refine ⟨C, hC, fun v V Φ J hV hΦ {r s M l z A} hr hA hVA hl hz hM => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have h1 : IntegrableOn (fun p : ℝ × Y => r * |defect l z p.1 p.2|) (Icc s (s + 1) ×ˢ A)
      (volume.prod (frameVolume e)) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod hA) (Continuous.continuousOn ?_)
    exact continuous_const.mul (hl.continuous.sub (hz.2.continuous.norm.pow 2)).abs
  refine (h v V Φ J hV hΦ (fun p => r * |defect l z p.1 p.2|) (fun p => by positivity)
    (h1.mono_set hVA.image_subset)).trans ?_
  gcongr
  exact (setIntegral_mono_set h1 (ae_of_all _ fun p => by positivity)
    hVA.image_subset.eventuallyLE).trans hM

omit [MeasurableSpace Y] [BorelSpace Y] in
include hκ in
/-- Small coordinates along a surface. -/
private theorem exists_small_chart (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (K : ℝ) {c : ℝ} (hc : 0 < c) : ∃ K', 0 < K' ∧ ∀ v Z Ψ J, IsAxisChart he v K Z Ψ J →
      ∃ Ψ' J', Ψ' 0 = Ψ 0 ∧ IsAxisChart he v K' Z Ψ' J' ∧ MapsTo Ψ' (ball 0 2) (Ψ '' ball 0 2) ∧
        ∀ p ∈ ball 0 2, (∀ x, ‖J' p x - I • x‖ ≤ ‖x‖ / 16) ∧
          (∀ x, ‖boxQuaternion he Ψ' p x‖ ≤ c * ‖x‖) ∧ |(Ψ' p).1 - (Ψ 0).1| ≤ 1 / 2 ∧
            ∀ q ∈ Z, ‖p.2‖ ≤ K' * dist ((Ψ' p).1, κ (Ψ' p).2) (q.1, κ q.2) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_dist_le_of_isWithin he hκ.1
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_snd_le_mul_dist he hκ.1 hκ.2.1 hκ.2.2 K
  obtain ⟨c', hc', hcc, hc1, hc2⟩ : ∃ c' > 0, c' ≤ c ∧ c' ≤ 1 / 32 ∧ C₁ * (c' * 2) ≤ 1 / 2 := by
    refine ⟨min c (min (1 / 32) (1 / (4 * C₁))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), ?_⟩
    have h3 : min c (min (1 / 32) (1 / (4 * C₁))) ≤ 1 / (4 * C₁) :=
      (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h3
    linarith
  obtain ⟨σ, hσ, hσ1, hσK⟩ : ∃ σ > 0, σ ≤ 1 / 2 ∧ σ * |K| ≤ c' := by
    refine ⟨min (1 / 2) (c' / (1 + |K|)), by positivity, min_le_left _ _, ?_⟩
    have h3 : min (1 / 2) (c' / (1 + |K|)) ≤ c' / (1 + |K|) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg K, show 0 < min (1 / 2) (c' / (1 + |K|)) by positivity]
  refine ⟨|K| / σ + C₂ / σ, by positivity, fun v Z Ψ J hΨ => ?_⟩
  obtain ⟨h3, h4, h5⟩ := hΨ.comp_smul_zero hσ (by linarith)
  have h6 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, ‖boxQuaternion he (fun p => Ψ (σ • p)) p x‖ ≤ c' * ‖x‖ :=
    fun p hp x => (h5 p hp x).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_abs_self K) hσ.le).trans hσK) (norm_nonneg x))
  have h0 : Ψ (σ • 0) = Ψ 0 := by rw [smul_zero]
  refine ⟨_, _, h0, h3.of_le ?_, fun p hp => ?_, fun p hp => ⟨fun x => ?_, fun x => ?_, ?_,
    fun q hq => ?_⟩⟩
  · exact (div_le_div_of_nonneg_right (le_abs_self K) hσ.le).trans
      (le_add_of_nonneg_right (by positivity))
  · refine mem_image_of_mem Ψ (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hσ.le]
    nlinarith [mem_ball_zero_iff.1 hp, norm_nonneg p]
  · have h7 := h4.isNearlyStandard.norm_sub_le p 0 hp (mem_ball_self two_pos)
    have h8 := h4.apply_eq 0 (by simp) x
    rw [Prod.mk_zero_zero] at h8
    rw [← h8, ← sub_apply]
    refine (ContinuousLinearMap.le_of_opNorm_le _ h7 x).trans ?_
    rw [sub_zero, div_eq_inv_mul]
    gcongr
    nlinarith [mem_ball_zero_iff.1 hp, norm_nonneg p,
      mul_le_mul_of_nonneg_left (le_abs_self K) hσ.le]
  · exact (h6 p hp x).trans (by gcongr)
  · have h7 := h1 _ _ _ (isWithin_of_chart (he := he) isOpen_ball h3.contMDiffOn (convex_ball 0 2)
      subset_rfl h6 (mem_ball_self two_pos) hp)
    have h8 := (le_max_left _ _).trans h7
    rw [dist_comm, Real.dist_eq, h0, sub_zero] at h8
    refine h8.trans (le_trans ?_ hc2)
    gcongr
    exact (mem_ball_zero_iff.1 hp).le
  · have h7 : σ • p ∈ ball (0 : ℂ × ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hσ.le]
      nlinarith [mem_ball_zero_iff.1 hp, norm_nonneg p]
    have h8 := h2 v Z Ψ J hΨ _ h7 q hq
    rw [Prod.smul_snd, norm_smul, Real.norm_of_nonneg hσ.le, ← le_div_iff₀' hσ, mul_div_right_comm]
      at h8
    refine h8.trans ?_
    gcongr
    exact le_add_of_nonneg_left (by positivity)

omit [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] in
include hκ in
/-- Points near a compact set lie in a neighbourhood. -/
private theorem exists_dist_lt {A A' : Set Y} (hA : IsCompact A) (hAA' : A ⊆ interior A') :
    ∃ δ > 0, ∀ y ∈ A, ∀ y', dist (κ y) (κ y') < δ → y' ∈ A' := by
  have h1 : IsOpen (κ '' (interior A')ᶜ)ᶜ :=
    (isOpen_interior.isClosed_compl.isCompact.image hκ.1.continuous).isClosed.isOpen_compl
  obtain ⟨δ, hδ, h2⟩ := (hA.image hκ.1.continuous).exists_thickening_subset_open h1 (by
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    exact hy' (hκ.2.1 h ▸ hAA' hy))
  refine ⟨δ, hδ, fun y hy y' hyy' => by_contra fun h => h2 (mem_thickening_iff.2
    ⟨κ y, mem_image_of_mem κ hy, by rwa [dist_comm]⟩) ⟨y', fun h' => h (interior_subset h'), rfl⟩⟩

include hdir hn hκ hr

/-- Phases between two solutions near the surface. -/
private theorem exists_hasPhaseNear_of_dist_lt {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
    (hS : IsSteadySurface he d S O d' L) {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HaveBoundsOver he u r W d O z) (hc : ∀ j, CountsOneOver he u r W d S O (z j))
    (h0 : ∀ j A, IsCompact A → A ⊆ O → ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z j n)) S)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) : ∃ K ρ, 0 < K ∧ 0 < ρ ∧ ∀ ε X : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ p, (∃ q ∈ S, q.2 ∈ A ∧ dist (q.1, κ q.2) (p.1, κ p.2) < ρ) →
        HasPhaseNear he u K X ε (localScale (W n) (r n) p.1 p.2) (z 0 n) (z 1 n) p := by
  obtain ⟨K₁, A₂, hA₂, hA₂O, hchart⟩ := hS.exists_isAxisChart A hA hAO
  obtain ⟨D, hD⟩ := hz A₂ hA₂ hA₂O
  obtain ⟨c, hc0, hunit⟩ := exists_unit_section_of_le (he := he) hdir hn D
  obtain ⟨K₂, hK₂, hsmall⟩ := exists_small_chart hκ he K₁ hc0
  obtain ⟨C₁, hC₁, hmass⟩ := exists_mass_le he K₂
  obtain ⟨C₂, hC₂, hmem⟩ := exists_mem_image_of_dist_lt he hκ.1 hκ.2.1 hκ.2.2 K₂
  obtain ⟨K₃, hK₃, hDK, hDK', hCK⟩ : ∃ K₃, K₂ ≤ K₃ ∧ 2 * D ≤ K₃ ∧ D ≤ K₃ ∧ C₁ * D ≤ K₃ :=
    ⟨max (max K₂ (2 * D)) (max D (C₁ * D)), by simp, by simp, by simp, by simp⟩
  obtain ⟨K, hK, hphase⟩ := exists_hasPhaseNear_of_isAxisChart (he := he) hdir hn D D K₃
  refine ⟨K, 1 / (16 * C₂), hK, by positivity, fun ε X hε => ?_⟩
  obtain ⟨C, hC, hphase⟩ := hphase (X := X) hε
  filter_upwards [hr.eventually_ge_atTop (1 + C), hD, eventually_all.2 fun j => hc j A₂ K₂ hA₂ hA₂O,
    eventually_all.2 fun j => h0 j A₂ hA₂ hA₂O (1 / (K₂ * C)) (by positivity)]
    with n hn1 ⟨l, v, hv, hzn⟩ hcn h0n p ⟨q, hqS, hqA, hqp⟩
  have hr1 : 1 ≤ r n := by linarith
  obtain ⟨Ψ₀, J₀, hΨ₀, hΨ₀', hΨ₀A⟩ := hchart q hqS hqA
  obtain ⟨Ψ, J, hΨ0, hΨ, hΨA, hΨp⟩ := hsmall _ _ _ _ hΨ₀'
  have hA' {x} (hx : x ∈ ball 0 2) : (Ψ x).2 ∈ A₂ := by
    obtain ⟨x', hx', h⟩ := hΨA hx
    exact h ▸ (hΨ₀A hx').2
  have hv' {x} (hx : x ∈ ball 0 2) := hv (Ψ x).1 (Ψ x).2 (hA' hx)
  have hf {x} (hx : x ∈ ball 0 2) := field_eq hr1 (hv' hx).1 (hv' hx).2.1
  obtain ⟨s, hs1, hs2⟩ := hunit l v Ψ hΨ.contMDiffOn fun x hx => ⟨(hv' hx).2.1, (hΨp x hx).2.1⟩
  obtain ⟨x, hx, rfl⟩ := hmem d _ Ψ J isOpen_ball hΨ.toIsFieldChart 0 (1 / 16) p (by norm_num)
    (closedBall_subset_ball (by norm_num)) (by
      rw [hΨ0, hΨ₀, ← lt_div_iff₀' hC₂, div_div]
      exact hqp)
  have hx2 : x ∈ ball (0 : ℂ × ℂ) 2 := closedBall_subset_ball (by norm_num) hx
  refine hphase (r n) _ l d v (fun j => z j n) S Ψ J s (by linarith) ((hf hx2).2.2.1.trans ?_)
    ((hf hx2).2.2.2.trans ?_) (hΨ.of_le hK₃) (fun p hp => ⟨(hΨp p hp).1, (hv' hp).2.2.trans hDK'⟩)
    hs1 hs2 (fun p hp => ⟨(hv' hp).2.1, fun j => (hzn j).1 _ _ (hA' hp)⟩) (fun j => ⟨?_, ?_, ?_⟩) x
    (closedBall_subset_ball (by norm_num) hx)
  · gcongr
  · have h1 := localScale_pos (w := W n) (t := (Ψ x).1) (y := (Ψ x).2) (one_pos.trans_le hr1)
    gcongr
  · refine (hmass d _ Ψ J isOpen_ball hΨ.toIsFieldChart (by linarith) hA₂ (fun p hp => ?_)
      (hv' hx2).2.1.smooth_length ((hzn j).1 0 _ (hA' hx2)).smooth ((hzn j).2 (q.1 - 1 / 2))).trans
        hCK
    have h1 := abs_le.1 (hΨp p hp).2.2.1
    rw [hΨ₀] at h1
    exact ⟨⟨by linarith, by linarith⟩, hA' hp⟩
  · have h1 := hcn j Ψ J s hΨ (fun p hp => ⟨trivial, hA' hp⟩) ⟨hs1, fun p hp => ?_⟩
    · refine (setIntegral_congr_fun measurableSet_ball fun y hy => ?_).trans h1
      refine DFunLike.congr_fun (windingForm_congr ?_ .rfl) _
      have h2 : ((0 : ℂ), y) ∈ ball (0 : ℂ × ℂ) 2 := by
        rw [mem_ball_zero_iff] at hy ⊢
        simpa [Prod.norm_def] using hy.trans one_lt_two
      filter_upwards [isOpen_ball.mem_nhds h2] with p hp
      rw [fieldCoordinate, fieldCoordinate, (hf hp).1]
    · rw [(hf hp).2.1]
      exact hs2 p hp
  · intro p hp h1
    obtain ⟨q', hq', h2⟩ := h0n j (Ψ p) (by rwa [zeroSet, mem_ofPred, alphaField, (hf hp).2.1])
      (hA' hp)
    have h3 := ((hΨp p hp).2.2.2 q' hq').trans (mul_le_mul_of_nonneg_left h2 hK₂.le)
    have hr' : 0 < √(r n) := Real.sqrt_pos.2 (one_pos.trans_le hr1)
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
    field_simp

/-- Phases between two solutions far from the surface. -/
private theorem exists_hasPhaseNear_of_le_dist (hO : IsOpen O)
    {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} (hz : HaveBoundsOver he u r W d O z)
    (h0 : ∀ j A, IsCompact A → A ⊆ O → ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z j n)) S)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) {ρ : ℝ} (hρ : 0 < ρ) : ∃ K, 0 < K ∧
      ∀ ε X : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p : ℝ × Y, p.2 ∈ A →
        (∀ q ∈ S, ρ ≤ dist (p.1, κ p.2) (q.1, κ q.2)) →
          HasPhaseNear he u K X ε (localScale (W n) (r n) p.1 p.2) (z 0 n) (z 1 n) p := by
  obtain ⟨A₁, hA₁, hAA₁, hA₁O⟩ := exists_compact_between hA hO hAO
  obtain ⟨δ, hδ, hδA⟩ := exists_dist_lt hκ hA hAA₁
  obtain ⟨D, hD⟩ := hz A₁ hA₁ hA₁O
  obtain ⟨C₁, hC₁, hwithin⟩ := exists_dist_le_of_isWithin he hκ.1
  obtain ⟨ρ₁, hρ₁, h1, h2, h3⟩ : ∃ ρ₁ > 0, C₁ * ρ₁ < δ ∧ C₁ * ρ₁ ≤ ρ / 4 ∧ C₁ * ρ₁ ≤ 1 / 2 := by
    have h1 : C₁ * (min (δ / 2) (min (ρ / 4) (1 / 2)) / C₁) = min (δ / 2) (min (ρ / 4) (1 / 2)) :=
      mul_div_cancel₀ _ hC₁.ne'
    refine ⟨min (δ / 2) (min (ρ / 4) (1 / 2)) / C₁, by positivity, ?_, ?_, ?_⟩ <;> rw [h1]
    · exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨K₁, hchart⟩ := exists_isFieldChart he D hρ₁
  obtain ⟨C₂, hC₂, hmass⟩ := exists_mass_le he K₁
  obtain ⟨K₂, hK₂, hDK, hDK', hCK⟩ : ∃ K₂, K₁ ≤ K₂ ∧ 2 * D ≤ K₂ ∧ D ≤ K₂ ∧ C₂ * D ≤ K₂ :=
    ⟨max (max K₁ (2 * D)) (max D (C₂ * D)), by simp, by simp, by simp, by simp⟩
  obtain ⟨K, hK, hphase⟩ := exists_hasPhaseNear_of_ne_zero (he := he) hdir hn D D K₂ two_pos
  refine ⟨K, hK, fun ε X hε => ?_⟩
  obtain ⟨C, hC, hphase⟩ := hphase (X := X) hε
  filter_upwards [hr.eventually_ge_atTop (1 + C), hD,
    eventually_all.2 fun j => h0 j A₁ hA₁ hA₁O (ρ / 4) (by positivity)]
    with n hn1 ⟨l, v, hv, hzn⟩ h0n p hpA hpS
  have hr1 : 1 ≤ r n := by linarith
  have hqA {q} (hq : IsWithin e ρ₁ p q) : q.2 ∈ A₁ :=
    hδA p.2 hpA q.2 (((le_max_right _ _).trans (hwithin _ _ _ hq)).trans_lt h1)
  obtain ⟨Φ, J, rfl, hΦ, hΦp⟩ := hchart l v p fun q hq => (hv q.1 q.2 (hqA hq)).2.1
  have hv' {x} (hx : x ∈ ball 0 2) := hv (Φ x).1 (Φ x).2 (hqA (hΦp x hx))
  have h4 : (0 : ℂ × ℂ) ∈ ball 0 2 := mem_ball_self two_pos
  have hf {x} (hx : x ∈ ball 0 2) := field_eq hr1 (hv' hx).1 (hv' hx).2.1
  refine hphase (r n) _ l v (fun j => z j n) Φ J 0 (by linarith) ((hf h4).2.2.1.trans ?_)
    ((hf h4).2.2.2.trans ?_) subset_rfl { hΦ with
      isNearlyStandard := hΦ.isNearlyStandard.of_le hK₂
      norm_le := fun p hp x => (hΦ.norm_le p hp x).trans (by gcongr)
      norm_iteratedFDeriv_le := fun p hp k hk => (hΦ.norm_iteratedFDeriv_le p hp k hk).trans hK₂ }
    (fun x hx => ⟨(hv' hx).2.1, fun j => ⟨(hzn j).1 _ _ (hqA (hΦp x hx)), fun h5 => ?_⟩⟩)
    fun j => ?_
  · gcongr
  · have h1 := localScale_pos (w := W n) (t := (Φ 0).1) (y := (Φ 0).2) (one_pos.trans_le hr1)
    gcongr
  · obtain ⟨q, hq, h6⟩ := h0n j (Φ x) (by rwa [zeroSet, mem_ofPred, alphaField, (hf hx).2.1])
      (hqA (hΦp x hx))
    have h7 := hpS q hq
    have h8 := dist_triangle ((Φ 0).1, κ (Φ 0).2) ((Φ x).1, κ (Φ x).2) (q.1, κ q.2)
    have h9 := hwithin _ _ _ (hΦp x hx)
    have h10 : ρ / 4 / √(r n) ≤ ρ / 4 := div_le_self (by positivity) (Real.one_le_sqrt.2 hr1)
    linarith
  · refine (hmass v _ Φ J isOpen_ball hΦ (by linarith) hA₁ (fun x hx => ?_)
      (hv' h4).2.1.smooth_length ((hzn j).1 0 _ (hqA (hΦp 0 h4))).smooth
        ((hzn j).2 ((Φ 0).1 - 1 / 2))).trans hCK
    have h5 := ((le_max_left _ _).trans (hwithin _ _ _ (hΦp x hx))).trans h3
    rw [dist_comm, Real.dist_eq, abs_le] at h5
    exact ⟨⟨by linarith, by linarith⟩, hqA (hΦp x hx)⟩

/-- **Phases between two solutions** whose zeros are near the surface `S`. -/
theorem IsSteadySurface.exists_hasPhaseNear {d' : ℤˣ → Y → Fin 3 → ℝ} {L : ℤˣ → Set Y}
    (hS : IsSteadySurface he d S O d' L) {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : HaveBoundsOver he u r W d O z) (hc : ∀ j, CountsOneOver he u r W d S O (z j))
    (h0 : ∀ j A, IsCompact A → A ⊆ O → ∀ η > 0, ∀ᶠ n in atTop,
      IsNearOver κ A (η / √(r n)) (zeroSet he u (W n) (z j n)) S)
    {A : Set Y} (hA : IsCompact A) (hAO : A ⊆ O) :
    ∃ K, ∀ ε X : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t, ∀ y ∈ A,
      HasPhaseNear he u K X ε (localScale (W n) (r n) t y) (z 0 n) (z 1 n) (t, y) := by
  obtain ⟨A₁, hA₁, hAA₁, hA₁O⟩ := exists_compact_between hA hS.isOpen hAO
  obtain ⟨δ, hδ, hδA⟩ := exists_dist_lt hκ hA hAA₁
  obtain ⟨K, ρ, hK, hρ, h1⟩ :=
    exists_hasPhaseNear_of_dist_lt hdir hn hκ hr hS hz hc h0 hA₁ hA₁O
  obtain ⟨K', hK', h2⟩ :=
    exists_hasPhaseNear_of_le_dist hdir hn hκ hr hS.isOpen hz h0 hA hAO (lt_min hρ hδ)
  refine ⟨max K K', fun ε X hε => ?_⟩
  filter_upwards [h1 ε X hε, h2 ε X hε, hr.eventually_gt_atTop 0] with n h1 h2 h3 t y hy
  have h4 := (localScale_pos (w := W n) (t := t) (y := y) h3).le
  by_cases h5 : ∀ q ∈ S, min ρ δ ≤ dist (t, κ y) (q.1, κ q.2)
  · exact (h2 (t, y) hy h5).mono h4 (le_max_right _ _) le_rfl
  · push Not at h5
    obtain ⟨q, hq, h5⟩ := h5
    refine (h1 (t, y) ⟨q, hq, hδA y hy q.2 ?_, ?_⟩).mono h4 (le_max_left _ _) le_rfl
    · exact (le_max_right _ _).trans_lt (h5.trans_le (min_le_right _ _))
    · rw [dist_comm]
      exact h5.trans_le (min_le_left _ _)

end SeibergWitten.MovingPath

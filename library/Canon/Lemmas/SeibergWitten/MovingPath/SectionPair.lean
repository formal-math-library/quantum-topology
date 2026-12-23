/-
Two solutions whose zeros are near a surface, in coordinates along the surface.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurvatureDifference
import Canon.Lemmas.SeibergWitten.MovingPath.MassInTime
import Canon.Lemmas.SeibergWitten.MovingPath.NearZero
import Canon.Lemmas.SeibergWitten.MovingPath.StaticVacuum
import Canon.Lemmas.SeibergWitten.MovingPath.SurfaceSection

/-!
# Two solutions near a surface

In coordinates along a surface two solutions for the same moving field whose zeros are near the
surface are sections of one line bundle whose zeros are near `ℂ × {0}`. The difference of their
curvatures is near that of the two-forms of the zeros.

## Main result

* `SeibergWitten.MovingPath.exists_eventually_isNearAxis`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  [T2Space Y] (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Two solutions for the same field in coordinates along a surface, on a smaller ball. -/
private theorem exists_sections (D κ K : ℝ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ K₂ K' : ℝ, 1 ≤ K₂ ∧ ∀ r, K' ≤ r → ∀ (l : ℝ → Y → ℝ) (v d : ℝ → Y → Fin 3 → ℝ)
      (S : Set (ℝ × Y)) (Ψ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ])
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y), IsAxisChart he d K S Ψ J →
    ContDiffOn ℝ ∞ q (ball 0 (1 + t)) →
    (∀ p ∈ ball 0 (1 + t), ((∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16) ∧
      r * ‖v (Ψ p).1 (Ψ p).2 - d (Ψ p).1 (Ψ p).2‖ ≤ K) ∧
      (‖q p‖ = 1 ∧ imQ (v (Ψ p).1 (Ψ p).2) * q p = q p * imQ (direction he u (Ψ p).2)) ∧
      IsFieldAt e D l v (Ψ p).1 (Ψ p).2 ∧ ∀ k, IsBoundedAt he u l v κ r (z k) (Ψ p).1 (Ψ p).2) →
    (∀ k, ∫ p in ball 0 (1 + t), r * |defect l (z k) (Ψ p).1 (Ψ p).2| ≤ K) →
    let w k := fieldCoordinate he u l (z k) (fun p => Ψ (t • p)) fun p => q (t • p)
    let A k := lineConnection he u (fun s => (z k s).1) (fun p => Ψ (t • p)) fun p => q (t • p)
    (∃ L, ∀ k, IsSheetSection (fun p => ‖alphaField he u v (z k) p.1 p.2‖ / √(l p.1 p.2))
      (fun p => Ψ (t • p)) (fun p => J (t • p)) K₂ r (w k) (A k) L) ∧
    (∀ k, ∀ x ∈ ball (0 : ℂ × ℂ) 2, ‖w k x‖ ^ 2 < 3 / 4 →
      ∃ p ∈ closedBall (t • x) (K' / √r), alphaField he u v (z k) (Ψ p).1 (Ψ p).2 = 0) ∧
    ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 2 → ∀ M,
      (∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M) → ∀ x y,
      |∫ p, h p * (2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
        windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
          connectionCurvature (A 0) p x y))| ≤ K' * ‖x‖ * ‖y‖ * M / r := by
  obtain ⟨K₀, hK₀, hKK₀, h0⟩ := exists_isFieldChart_of_near he D K
  obtain ⟨C₁, hC₁, h1⟩ := exists_setIntegral_comp_smul_le ht0
  obtain ⟨K₁, hKK₁, hKt, hCK⟩ : ∃ K₁, K ≤ K₁ ∧ K / t ≤ K₁ ∧ C₁ * |K| ≤ K₁ := by
    have a1 := abs_nonneg K
    have a2 : 0 ≤ |K| / t := by positivity
    have a3 : 0 ≤ C₁ * |K| := by positivity
    exact ⟨|K| + |K| / t + C₁ * |K|, by linarith [le_abs_self K],
      by linarith [div_le_div_of_nonneg_right (le_abs_self K) ht0.le], by linarith⟩
  obtain ⟨K₂, hK₂, h2⟩ := exists_isSheetSection_of_isAxisChart (he := he) hdir hn D κ K₁
  obtain ⟨C₃, hC₃, h3⟩ := exists_alphaField_eq_zero (he := he) hdir hn D κ K₀ (sub_pos.2 ht1)
  obtain ⟨K₄, hK₄, -, h4⟩ := exists_isFieldChart_of_near he D K₁
  obtain ⟨C₅, hC₅, h5⟩ := exists_abs_integral_windingForm_sub_le_div (he := he) hdir hn D κ K₄ K₁
  refine ⟨K₂, 1 + K₀ + K₂ + C₃ + K₄ + C₅, hK₂, fun r hr l v d S Ψ J q z hΨ hq hp hm => ?_⟩
  intro w A
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hU : MapsTo (fun p : ℂ × ℂ => t • p) (ball 0 2) (ball 0 (1 + t)) := fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  have hU2 : ball (0 : ℂ × ℂ) (1 + t) ⊆ ball 0 2 := ball_subset_ball (by linarith)
  have hΦ : IsAxisChart he d K₁ S (fun p => Ψ (t • p)) fun p => J (t • p) :=
    (hΨ.comp_smul_zero ht0 ht1.le).1.mono_right hKt
  have hqt : ContDiffOn ℝ ∞ (fun p => q (t • p)) (ball 0 2) :=
    hq.comp (contDiff_id.const_smul t).contDiffOn hU
  have hmt (k : Fin 2) :
      ∫ p in ball (0 : ℂ × ℂ) 2, r * |defect l (z k) (Ψ (t • p)).1 (Ψ (t • p)).2| ≤ K₁ := by
    have h6 := h1 (fun p => r * |defect l (z k) (Ψ p).1 (Ψ p).2|) 0 (ball 0 2) (ball 0 (1 + t))
      measurableSet_ball measurableSet_ball (by simpa only [zero_add] using hU)
      (fun p => by positivity) (integrableOn_defect hr1 isOpen_ball hU2
        (hΨ.contMDiffOn.mono hU2) fun p h => ⟨(hp p h).2.2.1, (hp p h).2.2.2 k⟩)
    simp only [zero_add] at h6
    exact (h6.trans (mul_le_mul_of_nonneg_left ((hm k).trans (le_abs_self K)) hC₁.le)).trans hCK
  refine ⟨?_, fun k x hx hwx => ?_, fun h hh hc hs M hM x y => ?_⟩
  · obtain ⟨L, hL⟩ := h2 r l d v S _ _ _ (by linarith) hΦ
      (fun p h => ⟨(hp _ (hU h)).1.1, (hp _ (hU h)).1.2.trans hKK₁⟩) hqt
      (fun p h => (hp _ (hU h)).2.1) fun p h => (hp _ (hU h)).2.2.1
    exact ⟨L, fun k => hL (z k) (fun p h => (hp _ (hU h)).2.2.2 k) (hmt k)⟩
  · obtain ⟨J', hJ', -⟩ := h0 r l d v (ball 0 (1 + t)) Ψ J (by linarith) isOpen_ball
      (convex_ball 0 _) (hΨ.toIsFieldChart.mono hU2) (fun p h => (hp p h).1) fun p h =>
        (hp p h).2.2.1
    have hb : ball (t • x) (1 - t) ⊆ ball 0 (1 + t) := by
      refine ball_subset_ball' ?_
      rw [mem_ball_zero_iff] at hx
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith
    have hx1 := hp _ (hU hx)
    have hl := hx1.2.2.1.length_bounds.2.1
    have hw : ‖w k x‖ = _ := norm_fieldCoordinate (Φ := fun p => Ψ (t • p)) hn
      hx1.2.2.1.eventually_dotProduct_self.self_of_nhds hx1.2.1.1 hx1.2.1.2
    rw [hw, div_pow, Real.sq_sqrt hl.le, div_lt_iff₀ hl] at hwx
    have hz p (h : p ∈ ball 0 (1 + t)) := And.intro (hp p h).2.2.1 ((hp p h).2.2.2 k)
    obtain ⟨p, hp', hp0⟩ := h3 r l v (z k) Ψ J' (t • x) (by linarith) (hb.trans hU2) (hJ'.mono hb)
      (fun p h => hz p (hb h)) ((setIntegral_defect_le hr1 isOpen_ball hU2
        (hΨ.contMDiffOn.mono hU2) hz hb).trans ((hm k).trans hKK₀)) hwx
    exact ⟨p, closedBall_subset_closedBall (by gcongr; linarith) hp', hp0⟩
  · obtain ⟨J', hJ', -⟩ := h4 r l d v (ball 0 2) _ _ (by linarith) isOpen_ball (convex_ball 0 2)
      hΦ.toIsFieldChart (fun p h => ⟨(hp _ (hU h)).1.1, (hp _ (hU h)).1.2.trans hKK₁⟩) fun p h =>
        (hp _ (hU h)).2.2.1
    have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
    refine (h5 r (by linarith) l v z (ball 0 2) _ J' _ h M isOpen_ball subset_rfl hJ' hqt
      (fun p h => (hp _ (hU h)).2.1) (fun p h => ⟨(hp _ (hU h)).2.2.1, fun k =>
        ((hp _ (hU h)).2.2.2 k).hasBoundedSpinorAt⟩) (fun k => ⟨integrableOn_defect hr1 isOpen_ball
          subset_rfl hΦ.contMDiffOn fun p h => ⟨(hp _ (hU h)).2.2.1, (hp _ (hU h)).2.2.2 k⟩,
            hmt k⟩) hh hc hs hM x y).trans ?_
    gcongr
    linarith

variable {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ}
  {S : Set (ℝ × Y)} {O : Set Y} {z : ι → ℕ → ℝ → MonopoleFloer.Field Y}
  (hr : Tendsto r atTop atTop) (hz : HaveBoundsOver he u r W d O z)

include hdir hn hr hz

/-- Two solutions whose zeros are near a surface, in coordinates along the surface. -/
theorem exists_eventually_isNearAxis (j : Fin 2 → ι)
    (hc : ∀ k, CountsOneOver he u r W d S O (z (j k))) {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he d K S Ψ J)
    (hΨJ : ∀ p ∈ ball (0 : ℂ × ℂ) 2, (Ψ p).2 ∈ O ∧ ∀ x, ‖J p x - I • x‖ ≤ ‖x‖ / 16)
    (hΨq : ∀ᶠ n in atTop, ∃ q, IsUnitSection he u (W n) Ψ q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝[>] 0)) {E C : ℝ}
    (hδr : ∀ᶠ n in atTop, 1 ≤ E * δ n * √(r n))
    (h0 : ∀ᶠ n in atTop, ∀ k, ∀ x ∈ closedBall (0 : ℂ × ℂ) (1 + t),
      Ψ x ∈ zeroSet he u (W n) (z (j k) n) → ‖x.2‖ ≤ C * δ n) :
    ∃ D K' : ℝ, 0 < D ∧ IsAlongAxis (fun p => J (t • p)) K' ∧ ∀ᶠ n in atTop,
      1 ≤ K' * (D * δ n) * √(r n) ∧ ∃ (q : ℂ × ℂ → ℍ[ℝ]) (w : Fin 2 → ℂ × ℂ → ℂ)
        (L : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ), IsUnitSection he u (W n) (fun p => Ψ (t • p)) q ∧
          (∀ ζ x, ‖ζ‖ < 2 → L (ζ, 0) (I • x) = I • L (ζ, 0) x) ∧
        let A k := lineConnection he u (fun s => (z (j k) n s).1) (fun p => Ψ (t • p)) q
        (∀ k, IsNearAxis (fun p => J (t • p)) K' (r n) (D * δ n) (w k) (A k) ∧
          HasVortexTrace L K' (r n) (ball 0 2) (w k) (A k) ∧ ∀ x ∈ ball (0 : ℂ × ℂ) 2, w k x = 0 →
            Ψ (t • x) ∈ zeroSet he u (W n) (z (j k) n)) ∧
        ∀ h : ℂ × ℂ → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ ball 0 2 → ∀ M,
          (∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M) → ∀ x y,
          |∫ p, h p * (2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
            windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
              connectionCurvature (A 0) p x y))| ≤ K' / r n * ‖x‖ * ‖y‖ * M := by
  have hb2 : closedBall (0 : ℂ × ℂ) (1 + t) ⊆ ball 0 2 := closedBall_subset_ball (by linarith)
  have hcΨ := hΨ.contMDiffOn.continuousOn.mono hb2
  have hcb := isCompact_closedBall (0 : ℂ × ℂ) (1 + t)
  have := isFiniteMeasure_frameVolume he
  set A := (fun x => (Ψ x).2) '' closedBall 0 (1 + t) with hAdef
  have hA : IsCompact A := hcb.image_of_continuousOn (continuous_snd.comp_continuousOn hcΨ)
  have hAO : A ⊆ O := image_subset_iff.2 fun x hx => (hΨJ x (hb2 hx)).1
  have hΨA {x} (hx : x ∈ closedBall (0 : ℂ × ℂ) (1 + t)) : (Ψ x).2 ∈ A := mem_image_of_mem _ hx
  obtain ⟨κ₀, hκ₀⟩ := hz A hA hAO
  -- the times
  obtain ⟨T, hT⟩ := hcb.exists_bound_of_continuousOn (continuous_fst.comp_continuousOn hcΨ)
  obtain ⟨m, hm⟩ := exists_nat_ge (2 * T)
  have hIcc : Ψ '' ball 0 (1 + t) ⊆ Icc (-T) (-T + (m + 1)) ×ˢ A := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := abs_le.1 (hT x (ball_subset_closedBall hx))
    exact ⟨⟨h1.1, h1.2.trans (by linarith)⟩, hΨA (ball_subset_closedBall hx)⟩
  obtain ⟨C₁, hC₁, hmass⟩ := exists_setIntegral_chart_le he K
  obtain ⟨K₁, hK₁, hκK₁, hmK₁⟩ : ∃ K₁, K ≤ K₁ ∧ κ₀ ≤ K₁ ∧ C₁ * ((m + 1) * κ₀) ≤ K₁ :=
    ⟨max K (max κ₀ (C₁ * ((m + 1) * κ₀))), by simp, by simp, by simp⟩
  obtain ⟨K₂, K₃, hK₂, hsec⟩ := exists_sections (he := he) hdir hn κ₀ κ₀ K₁ ht0 ht1
  have hΦ := hΨ.comp_smul_zero ht0 ht1.le
  have hMaps : MapsTo (fun p : ℂ × ℂ => t • p) (ball 0 2) (ball 0 (1 + t)) := fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg ht0.le]
    nlinarith
  obtain ⟨D, hD1, hD⟩ : ∃ D, 1 ≤ D ∧ |C| + |K₃| * |E| ≤ t * D :=
    ⟨1 + (|C| + |K₃| * |E|) / t, le_add_of_nonneg_right (by positivity), by
      rw [mul_add, mul_div_cancel₀ _ ht0.ne']
      linarith⟩
  obtain ⟨K', hK₂', htK', hEK', hK₃'⟩ :
      ∃ K', 2 * |K₂| ≤ K' ∧ t * K ≤ K' ∧ |E| ≤ K' ∧ |K₃| ≤ K' :=
    ⟨max (2 * |K₂|) (max (t * K) (max |E| |K₃|)), by simp, by simp, by simp, by simp⟩
  have hK₂K' : K₂ ≤ K' := by linarith [le_abs_self K₂]
  have hR := (Real.tendsto_sqrt_atTop.comp hr).eventually_ge_atTop (|K₃| / (1 - t))
  refine ⟨D, K', by linarith, hΦ.2.1.mono htK', ?_⟩
  filter_upwards [hκ₀, hr.eventually_ge_atTop (1 + |K₃|), hR, hΨq, h0, hδr,
    (tendsto_nhdsWithin_iff.1 hδ).2, hc 0 A (K / t) hA hAO, hc 1 A (K / t) hA hAO]
    with n ⟨l, v, hv, hz⟩ hr1 hr2 ⟨q, hq⟩ h0 hδr (hδ0 : 0 < δ n) hc0 hc1
  have hr0 : 0 < r n := by linarith [abs_nonneg K₃]
  have hR0 : 0 < √(r n) := Real.sqrt_pos.2 hr0
  have hR1 : 1 / √(r n) ≤ |E| * δ n := by
    rw [div_le_iff₀ hR0]
    exact hδr.trans (by gcongr; exact le_abs_self E)
  let z' (k : Fin 2) (s : ℝ) : MonopoleFloer.Field Y :=
    ((z (j k) n s).1, (√(r n))⁻¹ • (z (j k) n s).2)
  have hv1 {s : ℝ} {y : Y} (hy : y ∈ A) := (hv s y hy).2.1.eventually_dotProduct_self.self_of_nhds
  have hl {s : ℝ} {y : Y} (hy : y ∈ A) := (hv s y hy).2.1.length_bounds.2.1
  have hdv {s : ℝ} {y : Y} (hy : y ∈ A) : fieldDirection (W n) s y = v s y :=
    fieldDirection_eq (mul_pos hr0 (hl hy)) (hv1 hy) (hv s y hy).1
  have hlv {s : ℝ} {y : Y} (hy : y ∈ A) : fieldLength (r n) (W n) s y = l s y :=
    fieldLength_eq hr0 (hl hy).le (hv1 hy) (hv s y hy).1
  have hbA {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) (1 + t)) := hΨA (ball_subset_closedBall hp)
  have hb2' : ball (0 : ℂ × ℂ) (1 + t) ⊆ ball 0 2 := ball_subset_ball (by linarith)
  have hzero {k : Fin 2} {s : ℝ} {y : Y} (hy : y ∈ A) : alphaField he u v (z' k) s y = 0 ↔
      (s, y) ∈ zeroSet he u (W n) (z (j k) n) := by
    have h1 : alphaField he u v (z' k) s y = (√(r n))⁻¹ • alphaField he u v (z (j k) n) s y := by
      simp only [alphaField, alphaPart, z', Pi.smul_apply, mul_smul_comm, smul_mul_assoc,
        ← smul_sub, smul_comm (1 / 2 : ℝ)]
    rw [h1, smul_eq_zero_iff_right (inv_ne_zero hR0.ne'), alphaField, ← hdv hy]
    rfl
  have hmz (k : Fin 2) :
      ∫ p in ball (0 : ℂ × ℂ) (1 + t), r n * |defect l (z' k) (Ψ p).1 (Ψ p).2| ≤ K₁ := by
    have hy := hv (Ψ 0).1 _ (hΨA (mem_closedBall_self (by linarith)))
    have h1 : Continuous fun p : ℝ × Y => r n * |defect l (z' k) p.1 p.2| := continuous_const.mul
      (isSmoothFunctionFamily_defect hy.2.1.smooth_length
        ((hz (j k)).1 (Ψ 0).1 _ (hΨA (mem_closedBall_self (by linarith)))).smooth).continuous.abs
    have h2 : IntegrableOn (fun p : ℝ × Y => r n * |defect l (z' k) p.1 p.2|)
        (Icc (-T) (-T + (m + 1)) ×ˢ A) (volume.prod (frameVolume e)) :=
      h1.continuousOn.integrableOn_compact (isCompact_Icc.prod hA)
    refine le_trans ?_ hmK₁
    refine (hmass d _ Ψ J isOpen_ball (hΨ.toIsFieldChart.mono hb2') _ (fun p => by positivity)
      (h2.mono_set hIcc)).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
    exact (setIntegral_mono_set h2 (ae_of_all _ fun p => by positivity) (.of_forall hIcc)).trans
      (setIntegral_Icc_le h1 (fun p => by positivity) hA (hz (j k)).2 _ m)
  obtain ⟨⟨L, hL⟩, hsmall, hcurv⟩ := hsec (r n) (by linarith [le_abs_self K₃]) l v d S Ψ J q z'
    (hΨ.mono_right hK₁) (hq.1.mono hb2') (fun p hp => ⟨⟨(hΨJ p (hb2' hp)).2,
      (hv _ _ (hbA hp)).2.2.trans hκK₁⟩, hdv (hbA hp) ▸ hq.2 p (hb2' hp), (hv _ _ (hbA hp)).2.1,
        fun k => (hz (j k)).1 _ _ (hbA hp)⟩) hmz
  have htA {p : ℂ × ℂ} (hp : p ∈ ball (0 : ℂ × ℂ) 2) := hbA (hMaps hp)
  have hqt : IsUnitSection he u (W n) (fun p => Ψ (t • p)) fun p => q (t • p) :=
    ⟨hq.1.comp (contDiff_id.const_smul t).contDiffOn (hMaps.mono_right hb2'),
      fun p hp => hq.2 _ (hb2' (hMaps hp))⟩
  refine ⟨?_, fun p => q (t • p),
    fun k => fieldCoordinate he u l (z' k) (fun p => Ψ (t • p)) fun p => q (t • p), L, hqt,
      (hL 0).apply_smul, fun k => ⟨⟨(hL k).isVortexSection.of_le hr0 hK₂',
        (hL k).hasSmallTorsion.of_le (hL k).isVortexSection.contDiffOn.continuousOn hr0
          (by linarith) hK₂K', (hL k).integral_le.trans hK₂K', ?_, fun x hx hwx => ?_⟩,
            (hL k).hasVortexTrace.of_le hr0.le hK₂K', fun x hx hwx => ?_⟩, ?_⟩
  · have h1 := hδr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((le_abs_self E).trans hEK') hδ0.le) hR0.le)
    refine h1.trans ?_
    gcongr
    · exact (abs_nonneg E).trans hEK'
    · exact le_mul_of_one_le_left hδ0.le hD1
  · have h1 : discCount he u (r n) (W n) (z (j k) n) (fun p => Ψ (t • p)) (fun p => q (t • p)) =
        1 := by
      fin_cases k
      · exact hc0 _ _ _ hΦ.1 (fun p hp => ⟨mem_univ _, htA hp⟩) hqt
      · exact hc1 _ _ _ hΦ.1 (fun p hp => ⟨mem_univ _, htA hp⟩) hqt
    refine Eq.trans (setIntegral_congr_fun measurableSet_ball fun x hx => ?_) h1
    refine congrFun (congrArg DFunLike.coe (windingForm_congr ?_ .rfl)) _
    have h2 : ((0 : ℂ), x) ∈ ball (0 : ℂ × ℂ) 2 := by
      simpa [Prod.norm_def] using (mem_ball_zero_iff.1 hx).trans one_lt_two
    filter_upwards [isOpen_ball.mem_nhds h2] with p hp
    simp only [fieldCoordinate, hlv (htA hp), z']
  · obtain ⟨p, hp, hp0⟩ := hsmall k x hx hwx
    have h1 : ‖p - t • x‖ ≤ |K₃| / √(r n) := (mem_closedBall_iff_norm.1 hp).trans (by
      gcongr
      exact le_abs_self K₃)
    have h2 : |K₃| / √(r n) ≤ 1 - t := by
      rw [div_le_iff₀ hR0]
      rwa [div_le_iff₀' (by linarith)] at hr2
    have h3 : ‖t • x‖ ≤ 2 * t := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le]
      nlinarith [mem_ball_zero_iff.1 hx]
    have h4 : p ∈ closedBall 0 (1 + t) := mem_closedBall_zero_iff.2 (by
      linarith [norm_le_norm_add_norm_sub' p (t • x)])
    have h5 := h0 k p h4 ((hzero (hΨA h4)).1 hp0)
    have h6 := norm_le_norm_add_norm_sub (p.2) (t • x.2)
    have h7 : ‖p.2 - t • x.2‖ ≤ |K₃| / √(r n) := (norm_snd_le (p - t • x)).trans h1
    rw [norm_smul, Real.norm_of_nonneg ht0.le] at h6
    have h8 := mul_le_mul_of_nonneg_left hR1 (abs_nonneg K₃)
    rw [mul_one_div] at h8
    refine le_of_mul_le_mul_left ?_ ht0
    calc t * ‖x.2‖ ≤ C * δ n + |K₃| * (|E| * δ n) := by linarith
      _ ≤ |C| * δ n + |K₃| * (|E| * δ n) := by gcongr; exact le_abs_self C
      _ = (|C| + |K₃| * |E|) * δ n := by ring
      _ ≤ t * D * δ n := by gcongr
      _ = _ := by ring
  · have h1 := (hL k).norm_eq x hx
    rw [hwx, norm_zero, eq_comm, div_eq_zero_iff, norm_eq_zero] at h1
    exact (hzero (htA hx)).1 (h1.resolve_right (Real.sqrt_pos.2 (hl (htA hx))).ne')
  · intro h hh hc hs M hM x y
    have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
    refine (hcurv h hh hc hs M hM x y).trans ?_
    calc _ = K₃ / r n * ‖x‖ * ‖y‖ * M := by ring
      _ ≤ _ := by gcongr; exact (le_abs_self K₃).trans hK₃'

end SeibergWitten.MovingPath

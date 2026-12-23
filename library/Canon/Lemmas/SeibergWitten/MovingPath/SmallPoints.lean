/-
Points where a solution near a surface is short, for fields that move.
-/
import Canon.Lemmas.SeibergWitten.LargeField.NearVacuum
import Canon.Lemmas.SeibergWitten.MovingPath.FieldChart
import Canon.Lemmas.SeibergWitten.MovingPath.NearZero
import Canon.Lemmas.SeibergWitten.MovingPath.PhaseOfLength
import Canon.Lemmas.SeibergWitten.MovingPath.StartPositions
import Canon.Lemmas.SeibergWitten.VortexPosition.EmbeddedDistance

/-!
# Small points of solutions near a surface

Let the zeros of a solution be near a surface. In coordinates along the surface the points where the
solution is short are near the axis. The constants do not depend on the coordinates.

## Main results

* `SeibergWitten.VortexPosition.exists_forall_isWithin_mem`: points near a compact set.
* `SeibergWitten.MovingPath.HaveBoundsOver.exists_norm_snd_le`: small points.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The time at near points. -/
theorem IsWithin.abs_fst_sub_le {ρ : ℝ} {p q : ℝ × Y} (h : IsWithin e ρ p q) : |q.1 - p.1| ≤ ρ :=
  h (fun t _ => t) contMDiff_fst fun t y w => by
    simpa [VortexSurface.pathDeriv, FrameHodge.frameDeriv_constant, Quaternion.inner_def] using
      abs_real_inner_le_norm w 1

/-- **Points near a compact set** lie in a given neighbourhood of it. -/
theorem exists_forall_isWithin_mem [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {A U : Set Y} (hA : IsCompact A)
    (hU : IsOpen U) (hAU : A ⊆ U) :
    ∃ ρ > 0, ∀ p q : ℝ × Y, IsWithin e ρ p q → p.2 ∈ A → q.2 ∈ U := by
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := ⊤) (𝓡 3)
    hU.isClosed_compl hA.isClosed (disjoint_compl_left_iff_subset.2 hAU)
  obtain ⟨M, hM, h0⟩ := exists_forall_sum_pathDeriv_sq_le (he := he) f.contMDiff
  have hM0 : 0 < M := one_pos.trans_le hM
  refine ⟨1 / (2 * M), by positivity, fun p q h hp => by_contra fun hq => ?_⟩
  have h1 := h (fun _ y => M⁻¹ * f y) (contMDiff_const.mul (f.contMDiff.comp contMDiff_snd))
    fun t y w => abs_pathDeriv_le_of_sum_le ?_ w
  · rw [hf1 hp, hf0 hq, Pi.zero_apply, Pi.one_apply, mul_zero, mul_one, zero_sub, abs_neg, abs_inv,
      abs_of_pos hM0, ← one_div, one_div_le_one_div hM0 (by positivity)] at h1
    linarith
  · have h2 (i : Option (Fin 3)) : FurtherProofs.MonopoleKnot.pathDeriv e i
        (fun _ y => M⁻¹ * f y) t y = M⁻¹ * FurtherProofs.MonopoleKnot.pathDeriv e i
          (fun _ => f) t y :=
      congrFun₂ (pathDeriv_const_mul M⁻¹ (LargeField.isSmoothFunctionFamily_const f.contMDiff)
        i) t y
    simp only [h2, mul_pow, ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (h0 t y).1 (by positivity)).trans ?_
    rw [sq, mul_assoc, inv_mul_cancel₀ hM0.ne', mul_one]
    exact inv_le_one_of_one_le₀ hM

end SeibergWitten.VortexPosition

namespace SeibergWitten.MovingPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The bound of the derivatives is not important. -/
private theorem IsFieldChart.of_le {v : ℝ → Y → Fin 3 → ℝ} {K K' : ℝ} {V : Set (ℂ × ℂ)}
    {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsFieldChart he v K V Φ J)
    (hK : K ≤ K') : IsFieldChart he v K' V Φ J where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  contDiffOn := h.contDiffOn
  isNearlyStandard := h.isNearlyStandard.of_le hK
  boxQuaternion_apply := h.boxQuaternion_apply
  norm_le p hp x := (h.norm_le p hp x).trans (by gcongr)
  norm_iteratedFDeriv_le p hp k hk := (h.norm_iteratedFDeriv_le p hp k hk).trans hK

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {N : ℕ} {κ : Y → EuclideanSpace ℝ (Fin N)}
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {ι : Type*} {r : ℕ → ℝ} {W : ℕ → ℝ → Y → Fin 3 → ℝ} {d : ℝ → Y → Fin 3 → ℝ} {O : Set Y}
  {z : ι → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
  (hz : HaveBoundsOver he u r W d O z)

include hdir hn hκ hr hz

/-- **Small points are near the surface**: if the zeros of a solution over a compact set are within
`η` of a surface, then the points where it is short are near the axis in coordinates along it. -/
theorem HaveBoundsOver.exists_norm_snd_le {A : Set Y} (hA : IsCompact A) (hO : IsOpen O)
    (hAO : A ⊆ O) (K : ℝ) : ∃ (A₁ : Set Y) (C : ℝ), IsCompact A₁ ∧ A₁ ⊆ O ∧ 0 < C ∧
      ∀ᶠ n in atTop, ∀ j η S v Ψ J, C * η ≤ 1 →
        IsNearOver κ A₁ η (zeroSet he u (W n) (z j n)) S → IsAxisChart he v K S Ψ J →
        MapsTo Ψ (ball 0 2) (univ ×ˢ A) → ∀ p ∈ closedBall (0 : ℂ × ℂ) 1,
          ‖alphaField he u (fieldDirection (W n)) (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
            (Ψ p).1 (Ψ p).2‖ ^ 2 < 3 / 4 * fieldLength (r n) (W n) (Ψ p).1 (Ψ p).2 →
            ‖p.2‖ ≤ C * (η + 1 / √(r n)) := by
  obtain ⟨A₁, hA₁, hAA₁, hA₁O⟩ := exists_compact_between hA hO hAO
  obtain ⟨ρ₀, hρ₀, hρA⟩ := exists_forall_isWithin_mem he hA isOpen_interior hAA₁
  obtain ⟨D, hD⟩ := hz A₁ hA₁ hA₁O
  obtain ⟨K₁, hK₁⟩ := exists_isFieldChart he D (ρ := min ρ₀ (1 / 2)) (by positivity)
  obtain ⟨C₁, hC₁, hint⟩ := exists_setIntegral_chart_le he K₁
  obtain ⟨C₂, hC₂, hzero⟩ := exists_alphaField_eq_zero (he := he) hdir hn D D (max K₁ (C₁ * D))
    two_pos
  obtain ⟨C₃, hC₃, hdist⟩ := exists_isWithin_of_dist_le he hκ.1 hκ.2.1 hκ.2.2
  obtain ⟨c, hc, hball⟩ := exists_mem_closedBall_of_isWithin he K
  obtain ⟨k, hk, hk0⟩ : ∃ k, K₁ * C₂ ≤ k ∧ 0 < k := ⟨|K₁| * C₂ + 1, by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self K₁) hC₂.le], by positivity⟩
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC0, hC3, hCc, hCk⟩ : ∃ C : ℝ, 0 < C ∧ C₃ ≤ C ∧ 8 * C₃ / c ≤ C ∧ 2 * k / c ≤ C := by
    have h1 : 0 < 8 * C₃ / c := by positivity
    have h2 : 0 < 2 * k / c := by positivity
    exact ⟨C₃ + 8 * C₃ / c + 2 * k / c, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨A₁, C, hA₁, hA₁O, hC0, ?_⟩
  filter_upwards [hD, hr.eventually_ge_atTop (max 1 C₂),
    (Real.tendsto_sqrt_atTop.comp hr).eventually_ge_atTop (max C₂ (8 * k / c))]
    with n hD hr1 hr2 j η S v' Ψ J hη hnear hΨ hΨA p hp hsmall
  obtain ⟨l, v, hlv, hD⟩ := hD
  obtain ⟨hzb, hmass⟩ := hD j
  have hyA : (Ψ p).2 ∈ A := (hΨA (closedBall_subset_ball one_lt_two hp)).2
  have hy (q : ℝ × Y) (hq : IsWithin e (min ρ₀ (1 / 2)) (Ψ p) q) : q.2 ∈ A₁ :=
    interior_subset (hρA _ _ (hq.mono (min_le_left _ _)) hyA)
  obtain ⟨Φ, J', hΦ0, hΦ, hΦρ⟩ := hK₁ l v (Ψ p) fun q hq => (hlv q.1 q.2 (hy q hq)).2.1
  have hb0 : (0 : ℂ × ℂ) ∈ ball (0 : ℂ × ℂ) 2 := mem_ball_self two_pos
  have hyA₁ : (Ψ p).2 ∈ A₁ := interior_subset (hAA₁ hyA)
  set z' : ℝ → MonopoleFloer.Field Y := fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)
  have hr0 : 0 < r n := by linarith [le_max_left 1 C₂]
  have hl : 0 < l (Ψ p).1 (Ψ p).2 := (hlv _ _ hyA₁).2.1.length_bounds.2.1
  -- the mass in the coordinates
  have hm : ∫ x in ball 0 2, r n * |defect l z' (Φ x).1 (Φ x).2| ≤ C₁ * D := by
    have h1 : Φ '' ball 0 2 ⊆ Icc ((Ψ p).1 - 1 / 2) ((Ψ p).1 - 1 / 2 + 1) ×ˢ A₁ := by
      rintro _ ⟨x, hx, rfl⟩
      have h2 := abs_le.1 ((hΦρ x hx).mono (min_le_right _ _)).abs_fst_sub_le
      exact ⟨⟨by linarith, by linarith⟩, hy _ (hΦρ x hx)⟩
    have h2 : Continuous fun p : ℝ × Y => r n * |defect l z' p.1 p.2| := by
      have h3 := (hlv 0 _ hyA₁).2.1.smooth_length.continuous
      have h4 := (hzb 0 _ hyA₁).smooth.2.continuous
      exact continuous_const.mul (h3.sub (h4.norm.pow 2)).abs
    have h3 : IntegrableOn (fun p : ℝ × Y => r n * |defect l z' p.1 p.2|)
        (Icc ((Ψ p).1 - 1 / 2) ((Ψ p).1 - 1 / 2 + 1) ×ˢ A₁) (volume.prod (frameVolume e)) :=
      h2.continuousOn.integrableOn_compact (isCompact_Icc.prod hA₁)
    refine (hint v _ Φ J' isOpen_ball hΦ _ (fun x => by positivity) (h3.mono_set h1)).trans ?_
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (hmass ((Ψ p).1 - 1 / 2))) hC₁.le
    exact setIntegral_mono_set h3 (ae_of_all _ fun x => by positivity) h1.eventuallyLE
  -- a zero
  have hfd (t : ℝ) {y : Y} (hy : y ∈ A₁) (z : ℝ → MonopoleFloer.Field Y) :
      alphaField he u (fieldDirection (W n)) z t y = alphaField he u v z t y := by
    obtain ⟨h1, h2, -⟩ := hlv t y hy
    rw [alphaField, alphaField, fieldDirection_eq (mul_pos hr0 h2.length_bounds.2.1)
      h2.eventually_dotProduct_self.self_of_nhds h1]
  obtain ⟨x, hx, hx0⟩ := hzero (r n) l v z' Φ J' 0 ((le_max_right _ _).trans hr1) subset_rfl
    (hΦ.of_le (le_max_left _ _)) (fun x hx => ⟨(hlv _ _ (hy _ (hΦρ x hx))).2.1,
      hzb _ _ (hy _ (hΦρ x hx))⟩) (hm.trans (le_max_right _ _)) (by
        obtain ⟨h1, h2, -⟩ := hlv (Ψ p).1 _ hyA₁
        rwa [hfd _ hyA₁, fieldLength_eq hr0 hl.le h2.eventually_dotProduct_self.self_of_nhds h1,
          ← hΦ0] at hsmall)
  rw [mem_closedBall_zero_iff] at hx
  have hR : 0 < √(r n) := Real.sqrt_pos.2 hr0
  have hx2 : x ∈ ball (0 : ℂ × ℂ) 2 := by
    have h1 : C₂ / √(r n) ≤ 1 := (div_le_one hR).2 ((le_max_left _ _).trans hr2)
    exact mem_ball_zero_iff.2 (by linarith)
  obtain ⟨y, hyS, hyη⟩ := hnear (Φ x) (by
    rw [(alphaField_smul _).1, smul_eq_zero_iff_right (inv_ne_zero hR.ne')] at hx0
    exact (hfd _ (hy _ (hΦρ x hx2)) _).trans hx0) (hy _ (hΦρ x hx2))
  have hη0 : 0 ≤ η := dist_nonneg.trans hyη
  -- the surface is near
  have h1 : IsWithin e (k / √(r n) + C₃ * η) (Ψ p) y := by
    have h2 := isWithin_of_chart isOpen_ball hΦ.contMDiffOn (convex_ball _ _) subset_rfl
      (fun y hy => hΦ.norm_boxQuaternion_apply_le hy) hb0 hx2
    have h3 := hdist (Φ x) y (hyη.trans ?_)
    · rw [hΦ0, sub_zero] at h2
      refine (h2.mono ?_).trans (h3.mono (mul_le_mul_of_nonneg_left hyη hC₃.le))
      have h4 := (norm_nonneg _).trans (hΦ.norm_iteratedFDeriv_le 0 hb0 0 (by simp))
      refine (mul_le_mul_of_nonneg_left hx h4).trans ?_
      rw [← mul_div_assoc]
      gcongr
    · rw [← one_div, le_div_iff₀' hC₃]
      exact (mul_le_mul_of_nonneg_right hC3 hη0).trans hη
  have h2 : k / √(r n) ≤ c / 8 := by
    have h3 := (le_max_right C₂ (8 * k / c)).trans hr2
    rw [div_le_iff₀ hc] at h3
    rw [div_le_iff₀ hR]
    change 8 * k ≤ √(r n) * c at h3
    linarith
  have h3 : C₃ * η ≤ c / 8 := by
    have h3 := (mul_le_mul_of_nonneg_right hCc hη0).trans hη
    rw [div_mul_eq_mul_div, div_le_iff₀ hc] at h3
    linarith
  have h4 : 0 < k / √(r n) := by positivity
  have h5 : 0 ≤ C₃ * η := by positivity
  have h6 : 2 * (k / √(r n) + C₃ * η) / c ≤ 1 / 2 := by
    rw [div_le_iff₀ hc]
    linarith
  obtain ⟨p', hp', rfl⟩ := hball v' _ Ψ J isOpen_ball hΨ.toIsFieldChart p
    (2 * (k / √(r n) + C₃ * η) / c) _ (by linarith) (closedBall_subset_ball' (by
      linarith [mem_closedBall.1 hp])) (by rw [mul_div_cancel₀ _ hc.ne']; linarith) y h1
  have hp1 : p' ∈ ball (0 : ℂ × ℂ) 2 :=
    closedBall_subset_ball' (by linarith [mem_closedBall.1 hp]) hp'
  rw [hΨ.mem_iff _ hp1] at hyS
  rw [mem_closedBall_iff_norm'] at hp'
  have h7 := (norm_snd_le _).trans hp'
  rw [Prod.snd_sub, hyS, sub_zero] at h7
  refine h7.trans ?_
  have h8 : 2 * (k / √(r n) + C₃ * η) / c = 2 * k / c * (1 / √(r n)) + 2 * C₃ / c * η := by
    field_simp
  have h9 : 2 * C₃ / c ≤ C := (by gcongr; linarith : 2 * C₃ / c ≤ 8 * C₃ / c).trans hCc
  rw [h8, mul_add, add_comm]
  gcongr

end SeibergWitten.MovingPath

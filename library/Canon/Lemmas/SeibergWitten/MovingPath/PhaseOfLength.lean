/-
Phases between solutions of nearly the same length.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartSection
import Canon.Lemmas.SeibergWitten.MovingPath.StaticVacuum
import Canon.Lemmas.SeibergWitten.SpinorFlow.LinePairing
import Canon.Lemmas.SeibergWitten.VortexPosition.NearPoints
import Canon.Lemmas.SeibergWitten.VortexPosition.SectionPhase

/-!
# Phases from lengths

If two solutions for a moving field have nearly the same length near a point, then they differ there
by a phase, up to small errors.

## Main results

* `SeibergWitten.MovingPath.exists_section_of_isFieldChart`: solutions in a chart are vortex
  sections for one unit section of the line bundle of the vacuum.
* `SeibergWitten.MovingPath.exists_hasPhaseNear_of_norm_sub_le`: phases from lengths.
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField hiding boxFrame
open SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- The time and the frame in coordinates are bounded. -/
private theorem IsFieldChart.norm_boxFrame_le' {v : ℝ → Y → Fin 3 → ℝ} {K : ℝ} {V : Set (ℂ × ℂ)}
    {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (h : IsFieldChart he v K V Φ J)
    {p : ℂ × ℂ} (hp : p ∈ V) (i : Fin 4) : ‖boxFrame he Φ p i‖ ≤ K := by
  have h1 (k : Fin 4) : boxForms he Φ p k (boxFrame he Φ p i) = if k = i then 1 else 0 := by
    rw [boxFrame, Matrix.toLin_self, map_sum, ← Matrix.one_apply, ← Matrix.mul_nonsing_inv _
      (isUnit_det_boxMatrix he (h.isBox.injective_boxDeriv p hp)), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => (map_smul _ _ _).trans (mul_comm _ _)
  refine (h.norm_le p hp _).trans_eq ?_
  rw [← chartVector_eq_boxQuaternion, VortexSurface.chartVector]
  simp [h1, VortexSurface.norm_unit]

section Scaled

variable {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y} {D κ r t : ℝ}
  {y : Y} (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hr : 1 ≤ r)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The parts of a multiple of the spinors. -/
theorem alphaField_smul [IsManifold (𝓡 3) ∞ Y]
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} (c : ℝ) :
    alphaField he u v (fun t => ((z t).1, c • (z t).2)) t y = c • alphaField he u v z t y ∧
      betaField he u v (fun t => ((z t).1, c • (z t).2)) t y = c • betaField he u v z t y := by
  simp only [alphaField, betaField, alphaPart, betaPart, Pi.smul_apply, mul_smul_comm,
    smul_mul_assoc, smul_sub, smul_add, smul_comm c]
  simp

include hr in
/-- The lengths of the spinor and of its part across the vacuum. -/
private theorem norm_le (hv : IsFieldAt e D l v t y)
    (hz : IsBoundedAt he u l v κ r (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) t y) :
    ‖(z t).2 y‖ ≤ (1 + |D| + |κ|) * √r ∧
      ‖betaField he u v z t y‖ ≤ 1 + |κ| * (|D| + |κ|) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  have hκ := hz.nonneg
  have h1 := hz.defect_nonneg
  have h2 := hz.norm_sq_betaField_le
  have h3 : κ / r ≤ κ := div_le_self hκ hr
  rw [(alphaField_smul (√r)⁻¹).2, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hr0.le, mul_inv_cancel_left₀ hr0.ne'] at h2
  have h0 : defect l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) t y =
      l t y - r⁻¹ * ‖(z t).2 y‖ ^ 2 := by
    show l t y - ‖(√r)⁻¹ • (z t).2 y‖ ^ 2 = _
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hr0.le]
  rw [h0] at h1 h2
  have h4 := hv.length_bounds.2.2.trans (le_abs_self D)
  rw [abs_of_nonneg hκ]
  constructor
  · have h5 : r⁻¹ * ‖(z t).2 y‖ ^ 2 ≤ |D| + κ := by linarith
    rw [inv_mul_le_iff₀ hr0] at h5
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hr0.le]
    nlinarith [abs_nonneg D]
  · have h5 : 0 ≤ r⁻¹ * ‖(z t).2 y‖ ^ 2 := by positivity
    have h6 : ‖betaField he u v z t y‖ ^ 2 ≤ κ * (|D| + κ) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) hκ)
    have h7 : 0 ≤ κ * (|D| + κ) := by positivity
    nlinarith [norm_nonneg (betaField he u v z t y)]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- The length of the field is not small. -/
private theorem one_le_mul_sqrt (hv : IsFieldAt e D l v t y) : 1 ≤ (1 + |D|) * √(l t y) := by
  have h1 := hv.one_le
  have h2 := Real.sqrt_nonneg (l t y)
  rw [← Real.sq_sqrt hv.length_bounds.2.1.le] at h1
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self D) (sq_nonneg √(l t y))
  obtain h4 | h4 := le_total 1 √(l t y)
  · nlinarith [mul_nonneg (abs_nonneg D) h2]
  · nlinarith [mul_nonneg (abs_nonneg D) h2, mul_nonneg (mul_nonneg (abs_nonneg D) h2)
      (sub_nonneg.2 h4)]

include hn hr in
/-- The part along the vacuum in terms of its coordinate. -/
private theorem spinorSMul_fieldCoordinate {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {p : ℂ × ℂ}
    (hv : IsFieldAt e D l v (Φ p).1 (Φ p).2) (hq : ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) :
    alphaField he u v z (Φ p).1 (Φ p).2 = spinorSMul (direction he u (Φ p).2)
      ((√r * √(l (Φ p).1 (Φ p).2) : ℝ) *
        fieldCoordinate he u l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Φ q p) (q p) := by
  have h1 : ((√r : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans_le hr)).ne'
  have h2 : ((√(l (Φ p).1 (Φ p).2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 hv.length_bounds.2.1).ne'
  have h3 : spinorInner (direction he u (Φ p).2) ((√r)⁻¹ • (z (Φ p).1).2 (Φ p).2) (q p) =
      ((√r)⁻¹ : ℝ) * spinorInner (direction he u (Φ p).2) ((z (Φ p).1).2 (Φ p).2) (q p) := by
    rw [← SpinorFlow.spinorForm_apply, map_smul, SpinorFlow.spinorForm_apply, real_smul]
  have h4 : fieldCoordinate he u l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Φ q p = _ :=
    congrArg (· / _) h3
  rw [h4, alphaField, ← SpinorFlow.spinorSMul_spinorInner_eq_alphaPart
    hv.eventually_dotProduct_self.self_of_nhds (hn _) hq.2 hq.1]
  congr 1
  push_cast
  field_simp

include hn hr in
/-- The length of the part along the vacuum. -/
private theorem norm_alphaField {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]} {p : ℂ × ℂ}
    (hv : IsFieldAt e D l v (Φ p).1 (Φ p).2) (hq : ‖q p‖ = 1 ∧
      imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) :
    ‖alphaField he u v z (Φ p).1 (Φ p).2‖ = √r * √(l (Φ p).1 (Φ p).2) *
      ‖fieldCoordinate he u l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Φ q p‖ := by
  have h1 : direction he u (Φ p).2 0 ^ 2 + direction he u (Φ p).2 1 ^ 2 +
      direction he u (Φ p).2 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn (Φ p).2
  rw [spinorSMul_fieldCoordinate hn hr hv hq, Cylinder.norm_spinorSMul_eq h1, hq.1, mul_one,
    norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]

/-- A phase between the parts of two spinors along the vacuum is one between the spinors. -/
private theorem isPhaseAt_of_alphaField (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    {z z' : ℝ → MonopoleFloer.Field Y} {g : ℝ × Y → ℂ} {p : ℝ × Y} {δ δ' B : ℝ}
    (h : IsPhaseAt he u (alphaField he u v z) (alphaField he u v z') δ 1 z z' g p)
    (hB : ‖betaField he u v z p.1 p.2‖ ≤ B) (hB' : ‖betaField he u v z' p.1 p.2‖ ≤ B)
    (hδ : δ + 2 * B ≤ δ') :
    IsPhaseAt he u (fun t => (z t).2) (fun t => (z' t).2) δ' 1 z z' g p := by
  have hB0 := (norm_nonneg _).trans hB
  refine ⟨h.contMDiffAt, h.norm_eq_one, ?_, fun k => (h.norm_frameDeriv_sub_le k).trans
    (by linarith)⟩
  have hn3 : direction he u p.2 0 ^ 2 + direction he u p.2 1 ^ 2 + direction he u p.2 2 ^ 2 =
      1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn p.2
  have h1 (z : ℝ → MonopoleFloer.Field Y) :
      alphaField he u v z p.1 p.2 + betaField he u v z p.1 p.2 = (z p.1).2 p.2 :=
    alphaPart_add_betaPart _ _ _
  have h2 := norm_sub_le (spinorSMul (direction he u p.2) (g p) (betaField he u v z p.1 p.2))
    (betaField he u v z' p.1 p.2)
  rw [Cylinder.norm_spinorSMul_eq hn3, h.norm_eq_one, one_mul] at h2
  rw [← h1, ← h1, spinorSMul_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans (by linarith [h.norm_sub_le])

end Scaled

/-- **Near points lie in the coordinates**, uniformly over the coordinates. -/
theorem exists_mem_closedBall_of_isWithin [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (K : ℝ) : ∃ c, 0 < c ∧
      ∀ v V Φ J, IsOpen V → IsFieldChart he v K V Φ J → ∀ p s ρ, s ≤ 1 → closedBall p s ⊆ V →
        ρ < c * s → ∀ x, IsWithin e ρ (Φ p) x → x ∈ Φ '' closedBall p s := by
  obtain ⟨c, hc, hbar⟩ := MovingPath.exists_barrier he K
  refine ⟨c, hc, fun v V Φ J hV hΦ p s ρ hs hp hρ x hx => ?_⟩
  obtain ⟨h, h1, h2, -, h3, h4⟩ := hbar v V Φ J hV hΦ p s
    (pos_of_mul_pos_right (hx.nonneg.trans_lt hρ) hc.le) hs hp
  have h5 := hx h h1 fun t y w => abs_pathDeriv_le_of_sum_le (h2 t y) w
  rw [h3, abs_le] at h5
  exact h4 x.1 x.2 (by linarith)

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **Solutions in a chart** are vortex sections on a smaller ball, for one unit section of the line
bundle of the vacuum. -/
theorem exists_section_of_isFieldChart (D κ K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ t' K' : ℝ, 0 < t' ∧
    t' ≤ t ∧ 1 ≤ K' ∧ ∀ l v Φ J c, ball c t ⊆ ball 0 2 → IsFieldChart he v K (ball c t) Φ J →
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2) → IsNearlyStandard J K' (ball c t') ∧
      ∃ q : ℂ × ℂ → ℍ[ℝ], ContDiffOn ℝ ∞ q (ball c t') ∧ (∀ p ∈ ball c t', ‖q p‖ = 1 ∧
        imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) ∧
      ∀ r z, K' ≤ r → (∀ p ∈ ball c t, IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
        let w := fieldCoordinate he u l z Φ q
        let A := lineConnection he u (fun t => (z t).1) Φ q
        IsVortexSection J K' r (ball c t') w A ∧ HasSmallTorsion J K' r (ball c t') w A ∧
          (∫ p in ball c t, r * |defect l z (Φ p).1 (Φ p).2| ≤ K →
            ∫ p in ball c t', ‖windingForm w A p‖ ≤ K') := by
  obtain ⟨c₁, hc₁, hunit⟩ := exists_unit_section_of_convex (he := he) hdir hn D
  obtain ⟨K₁, hK₁⟩ := exists_isVortexSection (he := he) hdir hn D κ K
  obtain ⟨K₂, hK₂⟩ := exists_integral_windingForm_le (he := he) hn D κ K K₁
  obtain ⟨t', ht'⟩ : ∃ t', t' = min t (c₁ / (2 * |K| + 1)) := ⟨_, rfl⟩
  have ht'0 : 0 < t' := ht' ▸ lt_min ht (by positivity)
  have b₁ := abs_nonneg K₁
  have b₂ := abs_nonneg K₂
  have b₃ := abs_nonneg K
  refine ⟨t', 1 + 2 * |K₁| + |K₂| + |K|, ht'0, ht' ▸ min_le_left _ _, by linarith,
    fun l v Φ J c hc hΦ hv => ?_⟩
  have hsub : ball c t' ⊆ ball c t := ball_subset_ball (ht' ▸ min_le_left _ _)
  have hΦ' := hΦ.mono hsub
  obtain ⟨q, hq, hq1⟩ := hunit l v (ball c t') Φ K isOpen_ball (convex_ball c t') hΦ'.contMDiffOn
    (fun p hp => ⟨hv p (hsub hp), hΦ'.norm_boxQuaternion_apply_le hp⟩) fun p hp p' hp' => by
      have h1 := dist_triangle_right p' p c
      rw [dist_eq_norm] at h1
      have h2 : t' ≤ c₁ / (2 * |K| + 1) := ht' ▸ min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h2
      have h3 : ‖p' - p‖ ≤ 2 * t' := by linarith [mem_ball.1 hp, mem_ball.1 hp']
      calc K * ‖p' - p‖ ≤ |K| * (2 * t') := mul_le_mul (le_abs_self K) h3 (norm_nonneg _) b₃
        _ ≤ c₁ := by linarith
  refine ⟨hΦ'.isNearlyStandard.of_le (by linarith [le_abs_self K]), q, hq, hq1,
    fun r z hr hz => ?_⟩
  intro w A
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hz' p (hp : p ∈ ball c t') := And.intro (hv p (hsub hp)) (hz p (hsub hp))
  obtain ⟨h1, h2, -⟩ := hK₁ r (by linarith [le_abs_self K₁]) l v z (ball c t') Φ J q isOpen_ball
    (convex_ball _ _) (hsub.trans hc) hΦ' hq hq1 hz'
  refine ⟨IsVortexSection.of_le h1 hr0 (by linarith), h2.of_le h1.contDiffOn.continuousOn hr0
    (h1.nonneg hr0 (mem_ball_self ht'0)) (by linarith [le_abs_self K₁]), fun hd => ?_⟩
  refine (hK₂ r hr1 l v z (ball c t') Φ J q isOpen_ball (hsub.trans hc) hΦ'.contMDiffOn hq1 hz'
    (le_trans ?_ hd) h1).trans (by linarith [le_abs_self K₂])
  exact setIntegral_mono_set (integrableOn_defect hr1 isOpen_ball hc hΦ.contMDiffOn
    fun p hp => ⟨hv p hp, hz p hp⟩) (ae_of_all _ fun p => by positivity) hsub.eventuallyLE

/-- The spinor of a solution in a chart is **long at a near point**. -/
theorem exists_le_norm_of_isFieldChart (D κ K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ ρ C : ℝ, 0 < ρ ∧
    1 ≤ C ∧ ∀ r l v (z : ℝ → MonopoleFloer.Field Y) Φ J c, C ≤ r → ball c t ⊆ ball 0 2 →
      IsFieldChart he v K (ball c t) Φ J →
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
        IsBoundedAt he u l v κ r (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) (Φ p).1 (Φ p).2) →
      ∫ p in ball c t, r * |defect l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) (Φ p).1 (Φ p).2| ≤ K →
        ∃ p ∈ ball c t, ‖p - c‖ ≤ ρ / √r ∧ √r ≤ 2 * (1 + |D|) * ‖(z (Φ p).1).2 (Φ p).2‖ := by
  obtain ⟨t', K₁, ht', htt, hK₁, hsec⟩ := exists_section_of_isFieldChart (he := he) hdir hn D κ K ht
  obtain ⟨ρ, K₂, hρ, hlong⟩ := exists_lt_norm_sq K₁ ht'
  have b₂ := abs_nonneg K₂
  have b₃ := sq_nonneg (ρ / t')
  refine ⟨ρ, K₁ + |K₂| + (ρ / t') ^ 2, hρ, by linarith, fun r l v z Φ J c hr hc hΦ hz hd => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr' : 0 < √r := Real.sqrt_pos.2 (one_pos.trans_le hr1)
  obtain ⟨hJ, q, hq, hq1, hw⟩ := hsec l v Φ J c hc hΦ fun p hp => (hz p hp).1
  obtain ⟨hw1, -, hw2⟩ := hw r _ (by linarith) fun p hp => (hz p hp).2
  obtain ⟨p, hp, hp1⟩ := hlong J r (ball c t') _ _ c (by linarith [le_abs_self K₂]) isOpen_ball hJ
    hw1 subset_rfl (hw2 hd)
  have hp' : p ∈ ball c t' := by
    refine ball_subset_ball ?_ hp
    rw [div_le_iff₀ hr', ← div_le_iff₀' ht']
    exact Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨p, ball_subset_ball htt hp', (mem_ball_iff_norm.1 hp).le, ?_⟩
  have h1 := (hz p (ball_subset_ball htt hp')).1
  have h3 := norm_sq_eq (φ := (z (Φ p).1).2 (Φ p).2) h1.eventually_dotProduct_self.self_of_nhds
    (hn (Φ p).2)
  have h4 := norm_alphaField (z := z) hn hr1 h1 (hq1 p hp')
  have h5 : ‖alphaField he u v z (Φ p).1 (Φ p).2‖ ≤ ‖(z (Φ p).1).2 (Φ p).2‖ :=
    le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
      rw [h3]
      exact le_add_of_nonneg_right (sq_nonneg _))
  have h6 : 1 / 2 ≤ ‖fieldCoordinate he u l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Φ q p‖ := by
    by_contra! h
    nlinarith [norm_nonneg (fieldCoordinate he u l (fun t => ((z t).1, (√r)⁻¹ • (z t).2)) Φ q p)]
  calc √r ≤ √r * ((1 + |D|) * √(l (Φ p).1 (Φ p).2)) :=
        le_mul_of_one_le_right hr'.le (one_le_mul_sqrt h1)
    _ = 2 * (1 + |D|) * (√r * √(l (Φ p).1 (Φ p).2) * (1 / 2)) := by ring
    _ ≤ 2 * (1 + |D|) * ‖(z (Φ p).1).2 (Φ p).2‖ := by
        gcongr
        refine le_trans ?_ h5
        rw [h4]
        gcongr

/-- Phases between the parts of two solutions along the vacuum. -/
private theorem exists_isPhaseAt_alphaField (D κ K : ℝ) {t : ℝ} (ht : 0 < t) {ε R : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℝ) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (c : ℂ × ℂ), C ≤ r → ball c t ⊆ ball 0 2 → IsFieldChart he v K (ball c t) Φ J →
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ j,
        IsBoundedAt he u l v κ r (fun t => ((z j t).1, (√r)⁻¹ • (z j t).2)) (Φ p).1 (Φ p).2) →
      ∫ p in ball c t, r * |defect l (fun t => ((z 0 t).1, (√r)⁻¹ • (z 0 t).2)) (Φ p).1 (Φ p).2| ≤
        K →
      (∀ p ∈ ball c t, C * |‖alphaField he u v (z 0) (Φ p).1 (Φ p).2‖ -
        ‖alphaField he u v (z 1) (Φ p).1 (Φ p).2‖| ≤ √r) →
      ball c (R / √r) ⊆ ball c t ∧ ∃ g, ∀ p ∈ ball c (R / √r), IsPhaseAt he u
        (alphaField he u v (z 0)) (alphaField he u v (z 1)) (ε * √r) 1 (z 0) (z 1) g (Φ p) := by
  obtain ⟨t', K₁, ht', htt, hK₁, hsec⟩ := exists_section_of_isFieldChart (he := he) hdir hn D κ K ht
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / ((1 + |K|) * (1 + |D|)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := hε₁ ▸ by positivity
  obtain ⟨K₃, hK₃, hphase⟩ := exists_phase_of_isVortexSection K₁ (t := t') (R := R) ht' hε₁0
  have b₃ : K₃ ≤ K₃ * (1 + |D|) := le_mul_of_one_le_right hK₃.le (by linarith [abs_nonneg D])
  have b₄ := sq_nonneg (R / t')
  refine ⟨K₁ + K₃ * (1 + |D|) + (R / t') ^ 2, by linarith,
    fun r l v z Φ J c hr hc hΦ hz hd hl => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hr' : 0 < √r := Real.sqrt_pos.2 hr0
  have hsub : ball c t' ⊆ ball c t := ball_subset_ball htt
  obtain ⟨hJ, q, hq, hq1, hw⟩ := hsec l v Φ J c hc hΦ fun p hp => (hz p hp).1
  let w (j : Fin 2) := fieldCoordinate he u l (fun t => ((z j t).1, (√r)⁻¹ • (z j t).2)) Φ q
  let A (j : Fin 2) := lineConnection he u (fun t => (z j t).1) Φ q
  have hw1 (j : Fin 2) : IsVortexSection J K₁ r (ball c t') (w j) (A j) :=
    (hw r _ (by linarith) fun p hp => (hz p hp).2 j).1
  have hwα (j : Fin 2) {p} (hp : p ∈ ball c t') := spinorSMul_fieldCoordinate (z := z j) hn hr1
    (hz p (hsub hp)).1 (hq1 p hp)
  have hlen (p) (hp : p ∈ ball c t') : |‖w 0 p‖ - ‖w 1 p‖| ≤ 1 / K₃ := by
    have h1 := hl p (hsub hp)
    rw [norm_alphaField hn hr1 (hz p (hsub hp)).1 (hq1 p hp), norm_alphaField hn hr1
      (hz p (hsub hp)).1 (hq1 p hp), ← mul_sub, abs_mul,
      abs_of_nonneg (show 0 ≤ √r * √(l (Φ p).1 (Φ p).2) by positivity)] at h1
    have h2 := one_le_mul_sqrt (hz p (hsub hp)).1
    rw [le_div_iff₀ hK₃]
    set x := |‖w 0 p‖ - ‖w 1 p‖|
    set a := √(l (Φ p).1 (Φ p).2)
    have hx : 0 ≤ x := abs_nonneg _
    have h3 : K₃ * (1 + |D|) * (√r * a * x) ≤ √r :=
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans h1
    have h4 : √r * (x * K₃) ≤ √r * 1 := by
      rw [mul_one]
      refine le_trans ?_ h3
      calc √r * (x * K₃) = √r * (x * K₃) * 1 := (mul_one _).symm
        _ ≤ √r * (x * K₃) * ((1 + |D|) * a) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h4 hr'
  obtain ⟨g, hg, hg1⟩ := hphase J r (ball c t') w A c (by linarith) isOpen_ball hJ hw1 subset_rfl
    ((hw r _ (by linarith) fun p hp => (hz p hp).2 0).2.2 hd) hlen
  have hRt : ball c (R / √r) ⊆ ball c t' := by
    refine ball_subset_ball ?_
    rw [div_le_iff₀ hr', ← div_le_iff₀' ht']
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hl1 {p} (hp : p ∈ ball c t') : √(l (Φ p).1 (Φ p).2) ≤ 1 + |D| := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h1 := (hz p (hsub hp)).1.length_bounds.2.2
    nlinarith [le_abs_self D, abs_nonneg D]
  have h0 : √r * ε₁ * (1 + |D|) = √r * (ε / (1 + |K|)) := by
    rw [hε₁]
    field_simp
  refine ⟨hRt.trans hsub, exists_isPhaseAt (he := he) (u := u) (q := q) isOpen_ball
    (hΦ.mono hsub).isBox hn isOpen_ball hRt hg
    (fun p hp => ⟨(hq1 p (hRt hp)).1, hwα 0 (hRt hp), hwα 1 (hRt hp)⟩)
    (C := |K|) (ε := √r * ε₁ * (1 + |D|)) ?_ (by positivity) ?_ zero_le_one fun p hp => ?_⟩
  · rw [h0, mul_comm]
    exact mul_le_mul_of_nonneg_right (div_le_self hε.le (by linarith [abs_nonneg K])) hr'.le
  · rw [h0]
    calc √r * (ε / (1 + |K|)) * |K| = ε * √r * (|K| / (1 + |K|)) := by ring
      _ ≤ ε * √r := mul_le_of_le_one_right (by positivity)
          (div_le_one_of_le₀ (by linarith) (by positivity))
  · obtain ⟨h1, h2, h3⟩ := hg1 p hp
    refine ⟨fun k => (hΦ.norm_boxFrame_le' (hsub (hRt hp)) k).trans (le_abs_self K), h1, ?_,
      fun x => (h3 x).trans ?_⟩
    · rw [mul_left_comm, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
      calc √r * √(l (Φ p).1 (Φ p).2) * ‖g p * w 0 p - w 1 p‖ ≤ √r * (1 + |D|) * ε₁ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hl1 (hRt hp)) hr'.le) h2 (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    · rw [mul_one, mul_comm ε₁]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity)
        (by linarith [abs_nonneg D])) (norm_nonneg x)

/-- **Phases from lengths**: two solutions of nearly the same length differ by a phase near each
point. -/
theorem exists_hasPhaseNear_of_norm_sub_le (D κ K : ℝ) {t : ℝ} (ht : 0 < t) : ∃ K' : ℝ, 0 < K' ∧
    ∀ {ε X : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (r s : ℝ) (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (Φ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
      (c : ℂ × ℂ), C ≤ r → s ≤ K * √r → √r ≤ K * s → ball c t ⊆ ball 0 2 →
      IsFieldChart he v K (ball c t) Φ J →
      (∀ p ∈ ball c t, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ j,
        IsBoundedAt he u l v κ r (fun t => ((z j t).1, (√r)⁻¹ • (z j t).2)) (Φ p).1 (Φ p).2) →
      ∫ p in ball c t, r * |defect l (fun t => ((z 0 t).1, (√r)⁻¹ • (z 0 t).2)) (Φ p).1 (Φ p).2| ≤
        K →
      (∀ p ∈ ball c t, C * |‖alphaField he u v (z 0) (Φ p).1 (Φ p).2‖ -
        ‖alphaField he u v (z 1) (Φ p).1 (Φ p).2‖| ≤ √r) →
      HasPhaseNear he u K' X ε s (z 0) (z 1) (Φ c) := by
  obtain ⟨c₂, hc₂, hbar⟩ := exists_mem_closedBall_of_isWithin he K
  obtain ⟨ρ, K₂, hρ, hK₂, hlong⟩ := exists_le_norm_of_isFieldChart (he := he) hdir hn D κ K ht
  refine ⟨2 * |K| * (1 + |D| + |κ|) + K ^ 2 * ρ + 1, by positivity, fun {ε X} hε => ?_⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (2 * (|K| + 1)) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := hε₁ ▸ by positivity
  obtain ⟨R, hR⟩ : ∃ R, R = (|X| * |K| + 1) / c₂ := ⟨_, rfl⟩
  have hR0 : 0 < R := hR ▸ by positivity
  obtain ⟨K₃, hK₃, hphase⟩ := exists_isPhaseAt_alphaField (he := he) hdir hn D κ K ht (R := R + 1)
    hε₁0
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + |κ| * (|D| + |κ|) := ⟨_, rfl⟩
  have hB0 : 0 < B := hB ▸ by positivity
  have b₄ := sq_nonneg R
  have b₅ := sq_nonneg (4 * B * |K| / ε)
  refine ⟨K₂ + K₃ + R ^ 2 + (4 * B * |K| / ε) ^ 2, by linarith,
    fun r s l v z Φ J c hr hs hs' hc hΦ hz hd hl => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hr' : 0 < √r := Real.sqrt_pos.2 hr0
  have hK0 : 0 < K := by
    have h1 := hΦ.norm_le c (mem_ball_self ht) (1, 0)
    by_contra! h2
    have h3 : (1 : ℝ) ≤ ‖((1, 0) : ℂ × ℂ)‖ := by simp [Prod.norm_def]
    nlinarith [norm_nonneg (boxQuaternion he Φ c (1, 0))]
  have hs0 : 0 < s := pos_of_mul_pos_right (hr'.trans_le hs') hK0.le
  obtain ⟨hRt, g, hg⟩ := hphase r l v z Φ J c (by linarith) hc hΦ hz hd fun p hp =>
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)).trans (hl p hp)
  obtain ⟨p, hp, hp1, hp2⟩ := hlong r l v (z 0) Φ J c (by linarith) hc hΦ
    (fun p hp => ⟨(hz p hp).1, (hz p hp).2 0⟩) hd
  refine ⟨⟨g, fun x hx => ?_⟩, ⟨Φ p, fun f hf hf1 => ?_, ?_⟩, ?_⟩
  · have h6 : X / s < c₂ * (R / √r) := by
      have hrs : 1 / s ≤ K / √r := by
        rw [div_le_div_iff₀ hs0 hr']
        linarith
      calc X / s ≤ |X| * (1 / s) := by
            rw [mul_one_div]
            gcongr
            exact le_abs_self X
        _ ≤ |X| * (K / √r) := by gcongr
        _ < (|X| * |K| + 1) / √r := by
            rw [mul_div_assoc', abs_of_pos hK0]
            gcongr
            linarith
        _ = c₂ * (R / √r) := by
            rw [hR]
            field_simp
    have h5 : closedBall c (R / √r) ⊆ ball c ((R + 1) / √r) :=
      closedBall_subset_ball (by gcongr; linarith)
    obtain ⟨p, hp, rfl⟩ := hbar v (ball c t) Φ J isOpen_ball hΦ c (R / √r) _
      (by rw [div_le_one hr']; exact Real.le_sqrt_of_sq_le (by linarith)) (h5.trans hRt) h6 x hx
    have h7 (j : Fin 2) : ‖betaField he u v (z j) (Φ p).1 (Φ p).2‖ ≤ B :=
      hB ▸ (norm_le hr1 (hz p (hRt (h5 hp))).1 ((hz p (hRt (h5 hp))).2 j)).2
    refine isPhaseAt_of_alphaField hn (hg p (h5 hp)) (h7 0) (h7 1) ?_
    have h8 : ε₁ * √r ≤ ε * s / 2 := by
      calc ε₁ * √r ≤ ε₁ * ((|K| + 1) * s) := by
            rw [abs_of_pos hK0]
            gcongr
            linarith
        _ = ε * s / 2 := by
            rw [hε₁]
            field_simp
    have h9 : 4 * B * |K| / ε ≤ K * s := (Real.le_sqrt_of_sq_le (by linarith)).trans hs'
    rw [abs_of_pos hK0, div_le_iff₀ hε, mul_comm (4 * B), mul_assoc K] at h9
    linarith [le_of_mul_le_mul_left h9 hK0]
  · refine (isWithin_of_chart (he := he) isOpen_ball hΦ.contMDiffOn (convex_ball c t) subset_rfl
      (fun x hx => hΦ.norm_boxQuaternion_apply_le hx) (mem_ball_self ht) hp f hf hf1).trans ?_
    calc K * ‖p - c‖ ≤ K * (ρ * (1 / √r)) := by
          rw [mul_one_div]
          gcongr
      _ ≤ K * (ρ * (K / s)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((div_le_div_iff₀ hr' hs0).2 (by linarith)) hρ.le) hK0.le
      _ = K ^ 2 * ρ / s := by ring
      _ ≤ _ := by
          gcongr
          linarith [show 0 ≤ 2 * |K| * (1 + |D| + |κ|) by positivity]
  · calc s ≤ K * (2 * (1 + |D|) * ‖(z 0 (Φ p).1).2 (Φ p).2‖) := hs.trans (by gcongr)
      _ = 2 * K * (1 + |D|) * ‖(z 0 (Φ p).1).2 (Φ p).2‖ := by ring
      _ ≤ _ := by
          rw [abs_of_pos hK0]
          gcongr
          linarith [show 0 ≤ 2 * K * |κ| by positivity, show 0 ≤ K ^ 2 * ρ by positivity]
  · calc ‖(z 0 (Φ c).1).2 (Φ c).2‖ ≤ (1 + |D| + |κ|) * (K * s) :=
          (norm_le hr1 (hz c (mem_ball_self ht)).1 ((hz c (mem_ball_self ht)).2 0)).1.trans
            (by gcongr)
      _ = K * (1 + |D| + |κ|) * s := by ring
      _ ≤ _ := by
          rw [abs_of_pos hK0]
          gcongr
          linarith [show 0 ≤ K * (1 + |D| + |κ|) by positivity, show 0 ≤ K ^ 2 * ρ by positivity]

end SeibergWitten.MovingPath

/-
The curvature of two solutions for the same moving field in coordinates.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ChartSection
import Canon.Lemmas.SeibergWitten.MovingPath.FieldPhase

/-!
# The curvature of two solutions

In coordinates the curvature of a solution for a large moving field is near the two-form of its
zeros, up to the sign and a two-form that depends only on the field. So for two solutions for the
same field the difference of the curvatures is near that of the two-forms of the zeros, as a
distribution, and the error is as small as the difference of the solutions from the vacuum. One of
the two solutions may be the vacuum itself.

## Main results

* `SeibergWitten.MovingPath.exists_abs_integral_windingForm_sub_le`
* `SeibergWitten.MovingPath.exists_abs_integral_windingForm_sub_le_div`
-/

open Complex EmbeddedContact Manifold MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.MovingPath

/-- The test function and its derivatives. -/
private def testSize (h : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℝ :=
  ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖

section Test

variable {V : Set (ℂ × ℂ)} {h m : ℂ × ℂ → ℝ} (hh : ContDiff ℝ ∞ h) (hc : HasCompactSupport h)
  (hs : tsupport h ⊆ V) (hm : ContinuousOn m V)

private theorem testSize_eq_zero {p : ℂ × ℂ} (hp : p ∉ tsupport h) :
    testSize h p = 0 ∧ fderiv ℝ h p = 0 := by
  have h1 := FieldParts.eq_zero_of_notMem (g := h) subset_rfl hp
  have h2 := FieldParts.eq_zero_of_notMem (g := fderiv ℝ h) (tsupport_fderiv_subset ℝ) hp
  rw [testSize, h1.1, h1.2, h2.2]
  simp

include hh hc hs hm in
private theorem integrable_testSize_mul : Integrable (fun p => testSize h p * m p) ∧
    ∫ p in V, testSize h p * m p = ∫ p, testSize h p * m p := by
  have h1 := hh.fderiv_right (m := ∞) (by simp)
  refine ⟨FieldParts.integrable_of_eq_zero hc (((hh.continuous.norm.add h1.continuous.norm).add
    (h1.continuous_fderiv (by simp)).norm).continuousOn.mul (hm.mono hs)) fun p hp => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_⟩
  · rw [(testSize_eq_zero hp).1, zero_mul]
  · rw [(testSize_eq_zero fun h => hp (hs h)).1, zero_mul]

include hh hc hs hm in
/-- A function that is at most a multiple of `m`, against a derivative of a test function. -/
private theorem abs_integral_fderiv_mul_le {f : ℂ × ℂ → ℝ} {c : ℝ}
    (hf : ∀ p ∈ V, |f p| ≤ c * m p) (x : ℂ × ℂ) :
    |∫ p, fderiv ℝ h p x * f p| ≤ c * ‖x‖ * ∫ p in V, testSize h p * m p := by
  obtain ⟨i1, i2⟩ := integrable_testSize_mul hh hc hs hm
  rw [i2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i1.const_mul _) (.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport h
  · have h1 := hf p (hs hp)
    have h2 : ‖fderiv ℝ h p x‖ ≤ testSize h p * ‖x‖ := by
      refine ((fderiv ℝ h p).le_opNorm x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
      rw [testSize]
      linarith [norm_nonneg (h p), norm_nonneg (fderiv ℝ (fderiv ℝ h) p)]
    rw [norm_mul]
    exact (mul_le_mul h2 h1 (abs_nonneg _) ((norm_nonneg _).trans h2)).trans_eq (by ring)
  · rw [(testSize_eq_zero hp).1, (testSize_eq_zero hp).2]
    simp

/-- A derivative along a vector field in an integral against a derivative of a test function. -/
private theorem exists_abs_integral_fderiv_mul_fderiv_le : ∃ C, 0 ≤ C ∧
    ∀ {V : Set (ℂ × ℂ)} {h f m : ℂ × ℂ → ℝ} {X : ℂ × ℂ → ℂ × ℂ} {B c : ℝ}, IsOpen V →
      ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V → ContinuousOn m V → 0 ≤ B →
      ContDiffOn ℝ ∞ f V → ContDiffOn ℝ ∞ X V → (∀ p ∈ V, ‖X p‖ ≤ B ∧ ‖fderiv ℝ X p‖ ≤ B) →
      (∀ p ∈ V, |f p| ≤ c * m p) → ∀ x, |∫ p, fderiv ℝ h p x * fderiv ℝ f p (X p)| ≤
        C * B * c * ‖x‖ * ∫ p in V, testSize h p * m p := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨N, hN, hdiv⟩ := FieldParts.exists_divergence_le (ℂ × ℂ)
  refine ⟨N, by linarith, fun {V h f m X B c} hV hh hc hs hm hB hf hX hXB hfm x => ?_⟩
  have h1 := hh.fderiv_right (m := ∞) (by simp)
  have h2 : ContDiff ℝ ∞ fun p => fderiv ℝ h p x := h1.clm_apply contDiff_const
  have h3 := FieldParts.abs_integral_mul_fderiv_le (μ := volume) hV hX hc hs h2
    (tsupport_fderiv_apply_subset ℝ x) hf (B := N * B) fun p hp =>
      ⟨(hXB p (hs hp)).1.trans (le_mul_of_one_le_left hB hN), (hdiv hV hX p (hs hp)).1.trans
        (mul_le_mul_of_nonneg_left (hXB p (hs hp)).2 (by linarith))⟩
  obtain ⟨i1, i2⟩ := integrable_testSize_mul hh hc hs hm
  rw [mul_assoc (N * B), mul_assoc (N * B), i2, ← integral_const_mul]
  refine h3.trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (.of_forall fun p => by positivity) (i1.const_mul _) (.of_forall fun p => ?_)) (by positivity))
  dsimp only
  have h4 : fderiv ℝ (fun p => fderiv ℝ h p x) p = (fderiv ℝ (fderiv ℝ h) p).flip x := by
    rw [fderiv_clm_apply (h1.differentiable (by simp) p) (differentiableAt_const x)]
    simp
  by_cases hp : p ∈ tsupport h
  · have h5 : |fderiv ℝ h p x| + ‖fderiv ℝ (fun p => fderiv ℝ h p x) p‖ ≤ testSize h p * ‖x‖ := by
      rw [h4, testSize, add_assoc, add_mul, add_mul]
      refine (add_le_add ((fderiv ℝ h p).le_opNorm x)
        ((ContinuousLinearMap.le_opNorm _ x).trans_eq ?_)).trans
          (le_add_of_nonneg_left (by positivity))
      rw [ContinuousLinearMap.opNorm_flip]
    exact (mul_le_mul h5 (hfm p (hs hp)) (abs_nonneg _) (le_trans (by positivity) h5)).trans_eq
      (by ring)
  · have h5 := FieldParts.eq_zero_of_notMem (g := fderiv ℝ h) (tsupport_fderiv_subset ℝ) hp
    rw [(testSize_eq_zero hp).1, (testSize_eq_zero hp).2, h4, h5.2]
    simp

end Test

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- The phase of a spinor near the vacuum against a derivative of a test function. -/
private theorem exists_abs_integral_phaseAlong_le (D K S : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ l v z V Φ J q h (m : ℂ × ℂ → ℝ), IsOpen V → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsNearVacuumAt he u l v S (m p) z (Φ p).1 (Φ p).2) → ContinuousOn m V →
    ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V →
    let w := fieldCoordinate he u l z Φ q
    let A := lineConnection he u (fun t => (z t).1) Φ q
    ∃ T : ℂ × ℂ → ℂ × ℂ → ℝ, ∀ y, ContinuousOn (T y) V ∧
      (∀ x, |∫ p, fderiv ℝ h p x * T y p| ≤ C * ‖x‖ * ‖y‖ * ∫ p in V, testSize h p * m p) ∧
      ∀ p ∈ V, |phaseAlong w A y p - (fieldPhase he l v Φ J y p - diracPhase he u l v z Φ y p) -
        T y p| ≤ C * ‖y‖ * m p := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_abs_phaseAlong_sub_le hdir hn D K S
  obtain ⟨C₂, hC₂, h2⟩ := exists_abs_integral_fderiv_mul_fderiv_le
  set B := |K| ^ 2 + |K| ^ 4 + |K| + 2
  have hB : 0 ≤ B := by positivity
  refine ⟨C₁ + (C₂ * B + 16 * (C₂ * B * C₁)), by positivity,
    fun l v z V Φ J q h m hV hΦ hq hq1 H hm hh hc hs => ?_⟩
  intro w A
  obtain ⟨f, hf, h3⟩ := h1 l v z V Φ J q m hV hΦ hq hq1 H
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · obtain rfl : h = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hs)
    exact ⟨fun _ _ => 0, fun y => ⟨continuousOn_const, fun x => by simp, fun p hp =>
      absurd hp (notMem_empty p)⟩⟩
  have hw : ContDiffOn ℝ ∞ w V := contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq
    (H p₀ hp₀).1.smooth_length (fun p hp => (H p hp).1.length_bounds.2.1) (H p₀ hp₀).2.smooth
  have hK {p} (hp : p ∈ V) : 0 ≤ K :=
    (norm_nonneg _).trans (hΦ.norm_iteratedFDeriv_le p hp 0 (by simp))
  have hK0 := hK hp₀
  have hmw p (hp : p ∈ V) : |1 - ‖w p‖ ^ 2| ≤ m p := by
    obtain ⟨h4, h5⟩ := H p hp
    have h6 := h5.abs_sub_le
    rwa [← Real.sq_sqrt h4.length_bounds.2.1.le, ← div_pow, ← norm_fieldCoordinate hn
      h4.eventually_dotProduct_self.self_of_nhds (hq1 p hp).1 (hq1 p hp).2] at h6
  have hm0 p (hp : p ∈ V) : 0 ≤ m p := (abs_nonneg _).trans (hmw p hp)
  let G (p : ℂ × ℂ) : ℝ := cutLog (‖w p‖ ^ 2)
  have hG : ContDiffOn ℝ ∞ G V := contDiff_cutLog.comp_contDiffOn (ContDiffOn.norm_sq ℝ hw)
  have hb := hΦ.contDiffOn_boxQuaternion hV
  let X (y : ℂ × ℂ) (i k : Option (Fin 3)) (p : ℂ × ℂ) : ℂ × ℂ :=
    boxComponent he Φ p k y • boxFrame he Φ i p
  have hc' (y : ℂ × ℂ) (k : Option (Fin 3)) : ContDiffOn ℝ ∞ (fun p => boxComponent he Φ p k y) V :=
    (contDiffOn_boxComponent he hV hΦ.contMDiffOn k).clm_apply contDiffOn_const
  have hX y i k : ContDiffOn ℝ ∞ (X y i k) V :=
    (hc' y k).smul (contDiffOn_boxFrame he hΦ.isBox hV i)
  have hJ (y : ℂ × ℂ) : ContDiffOn ℝ ∞ (fun p => J p y) V :=
    hΦ.contDiffOn.clm_apply contDiffOn_const
  have i1 (y : ℂ × ℂ) : ContinuousOn (fun p => fderiv ℝ G p (J p y)) V :=
    (hG.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply (hJ y).continuousOn
  have i2 y i k : ContinuousOn (fun p => fderiv ℝ (f i k) p (X y i k p)) V :=
    ((hf i k).continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply (hX y i k).continuousOn
  refine ⟨fun y p => -(1 / 2) * fderiv ℝ G p (J p y) + ∑ i, ∑ k, fderiv ℝ (f i k) p (X y i k p),
    fun y => ⟨(continuousOn_const.mul (i1 y)).add (continuousOn_finsetSum _ fun i _ =>
      continuousOn_finsetSum _ fun k _ => i2 y i k), fun x => ?_, fun p hp => ?_⟩⟩
  · have hJB p (hp : p ∈ V) : ‖J p y‖ ≤ B * ‖y‖ ∧ ‖fderiv ℝ (fun p => J p y) p‖ ≤ B * ‖y‖ := by
      have e1 : |K| ≤ B := by
        have : 0 ≤ |K| ^ 2 + |K| ^ 4 + 2 := by positivity
        linarith
      have e2 : 9 / 8 ≤ B := by
        have : 0 ≤ |K| ^ 2 + |K| ^ 4 + |K| := by positivity
        linarith
      refine ⟨(hΦ.isNearlyStandard.norm_apply_le hp y).trans (by gcongr), ?_⟩
      rw [fderiv_clm_apply ((hΦ.contDiffOn.contDiffAt (hV.mem_nhds hp)).differentiableAt (by simp))
        (differentiableAt_const y)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hΦ.isNearlyStandard.norm_fderiv_le hV
        hp).trans e1) (norm_nonneg y))
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' => ?_
      simp
      exact ((fderiv ℝ J p x').le_opNorm y).trans ((mul_le_mul_of_nonneg_right
        ((fderiv ℝ J p).le_opNorm x') (norm_nonneg y)).trans_eq (by ring))
    have hXB i k p (hp : p ∈ V) : ‖X y i k p‖ ≤ B * ‖y‖ ∧ ‖fderiv ℝ (X y i k) p‖ ≤ B * ‖y‖ := by
      obtain ⟨b1, b2⟩ := hΦ.norm_boxFrame_le hV hp i
      have b3 : |boxComponent he Φ p k y| ≤ K * ‖y‖ := by
        rw [← inner_boxQuaternion]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_pathUnit, mul_one]
        exact (boxQuaternion he Φ p).le_of_opNorm_le
          (by simpa using hΦ.norm_iteratedFDeriv_le p hp 0 (by simp)) y
      have b4 : ‖fderiv ℝ (fun p => boxComponent he Φ p k y) p‖ ≤ K * ‖y‖ := by
        have e1 := (((hb.contDiffAt (hV.mem_nhds hp)).differentiableAt
          (by simp)).hasFDerivAt.clm_apply (hasFDerivAt_const y p)).inner ℝ
            (hasFDerivAt_const (pathUnit k) p)
        simp only [inner_boxQuaternion] at e1
        rw [e1.fderiv]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x' => ?_
        simp
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [norm_pathUnit, mul_one]
        have e2 : ‖fderiv ℝ (boxQuaternion he Φ) p‖ ≤ K := by
          simpa using hΦ.norm_iteratedFDeriv_le p hp 1 (by simp)
        calc _ ≤ ‖fderiv ℝ (boxQuaternion he Φ) p x'‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * ‖x'‖ * ‖y‖ := by
            gcongr
            exact (fderiv ℝ (boxQuaternion he Φ) p).le_of_opNorm_le e2 x'
          _ = _ := by ring
      have e1 : B = K ^ 2 + K ^ 4 + K + 2 := by simp only [B, abs_of_nonneg hK0]
      constructor
      · rw [norm_smul, e1]
        have e2 : 0 ≤ (K ^ 4 + K + 2) * ‖y‖ := by positivity
        have e3 := mul_le_mul b3 b1 (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs]
        linarith
      · have e2 := (((hc' y k).contDiffAt (hV.mem_nhds hp)).differentiableAt
          (by simp)).hasFDerivAt.smul (((contDiffOn_boxFrame he hΦ.isBox hV i).contDiffAt
            (hV.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
        rw [show fderiv ℝ (X y i k) p = _ from e2.fderiv]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs, e1]
        have e3 := mul_le_mul b3 b2 (norm_nonneg _) (by positivity)
        have e4 := mul_le_mul b4 b1 (norm_nonneg _) (by positivity)
        have e5 : 0 ≤ (K + 2) * ‖y‖ := by positivity
        linarith
    have hhx : Continuous fun p => fderiv ℝ h p x :=
      (hh.continuous_fderiv (by simp)).clm_apply continuous_const
    have hint {g : ℂ × ℂ → ℝ} (hg : ContinuousOn g V) : Integrable fun p => fderiv ℝ h p x * g p :=
      integrable_mul_of_tsupport_subset hhx (hc.fderiv_apply ℝ x)
        ((tsupport_fderiv_apply_subset ℝ x).trans hs) hg
    have e1 : ∫ p, fderiv ℝ h p x * (-(1 / 2) * fderiv ℝ G p (J p y) +
        ∑ i, ∑ k, fderiv ℝ (f i k) p (X y i k p)) =
          -(1 / 2) * (∫ p, fderiv ℝ h p x * fderiv ℝ G p (J p y)) +
            ∑ i, ∑ k, ∫ p, fderiv ℝ h p x * fderiv ℝ (f i k) p (X y i k p) := by
      rw [← integral_const_mul]
      simp only [← integral_finsetSum _ fun k _ => hint (i2 y _ k)]
      rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint (i2 y i k),
        ← integral_add ((hint (i1 y)).const_mul _) (integrable_finsetSum _ fun i _ =>
          integrable_finsetSum _ fun k _ => hint (i2 y i k))]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [mul_add, Finset.mul_sum]
      ring
    have e2 := h2 hV hh hc hs hm (by positivity : 0 ≤ B * ‖y‖) hG (hJ y) hJB (c := 2)
      (fun p hp => (abs_cutLog_le _).trans (mul_le_mul_of_nonneg_left (hmw p hp) zero_le_two)) x
    have e3 i k := h2 hV hh hc hs hm (by positivity : 0 ≤ B * ‖y‖) (hf i k) (hX y i k) (hXB i k)
      (fun p hp => (h3 p hp).1 i k) x
    have e4 := (Finset.abs_sum_le_sum_abs (fun i => ∑ k, ∫ p, fderiv ℝ h p x *
      fderiv ℝ (f i k) p (X y i k p)) Finset.univ).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => e3 i k))
    rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at e4
    push_cast at e4
    have e5 : 0 ≤ ∫ p in V, testSize h p * m p := setIntegral_nonneg hV.measurableSet fun p hp =>
      mul_nonneg (by rw [testSize]; positivity) (hm0 p hp)
    have e6 : 0 ≤ C₁ * ‖x‖ * ‖y‖ * ∫ p in V, testSize h p * m p := by positivity
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  · have h4 := (h3 p hp).2 y
    have h5 : ∑ i, ∑ k, fderiv ℝ (f i k) p (X y i k p) = ∑ i, ∑ k, boxComponent he Φ p k y *
        fderiv ℝ (f i k) p (boxFrame he Φ i p) := by simp only [X, map_smul, smul_eq_mul]
    dsimp only
    rw [h5]
    refine (le_of_eq ?_).trans (h4.trans ?_)
    · congr 1
      ring
    · have : 0 ≤ C₂ * B + 16 * (C₂ * B * C₁) := by positivity
      have := hm0 p hp
      gcongr
      linarith

omit [CompactSpace Y] hn in
/-- The term of the phase from the Dirac operator is continuous. -/
theorem continuousOn_diracPhase {D K S : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ}
    {z : ℝ → MonopoleFloer.Field Y} {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {m : ℂ × ℂ → ℝ} (hV : IsOpen V) (hΦ : IsFieldChart he v K V Φ J)
    (H : ∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      IsNearVacuumAt he u l v S (m p) z (Φ p).1 (Φ p).2) (x : ℂ × ℂ) :
    ContinuousOn (diracPhase he u l v z Φ x) V := by
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact continuousOn_empty _
  obtain ⟨h1, h2⟩ := H p₀ hp₀
  have h3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Y → E}
      (hf : IsSmoothFunctionFamily f) : ContinuousOn (fun p => f (Φ p).1 (Φ p).2) V :=
    hf.continuous.comp_continuousOn hΦ.contMDiffOn.continuousOn
  have h4 := h3 (isSmoothFunctionFamily_alphaField (he := he) (u := u) hdir h1.smooth_direction
    h2.smooth)
  have h5 := h3 (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hdir))
  have h6 (i : Option (Fin 3)) := h3 (isSmoothFunctionFamily_covariantPath (he := he) (u := u)
    (a := fun t => (z t).1) (f := fun t => (z t).2) hdir h2.smooth.1 i h2.smooth.2)
  have h7 := (hΦ.contDiffOn_boxQuaternion hV).continuousOn.clm_apply (continuousOn_const (c := x))
  exact ((h4.mul h5).inner (h7.mul (continuousOn_finsetSum _ fun i _ =>
    continuousOn_const.mul (h6 i)))).div (h3 h1.smooth_length) fun p hp =>
      (H p hp).1.length_bounds.2.1.ne'

/-- **The curvature of two spinors** near the vacuum of one field: in coordinates the difference is
that of the two-forms of the zeros, as a distribution, up to the sign, the terms from the Dirac
operator, and a small error. -/
theorem exists_abs_integral_windingForm_sub_le (D K S : ℝ) : ∃ C, 0 < C ∧
    ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]) (h m : ℂ × ℂ → ℝ), IsOpen V →
    IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      ∀ j, IsNearVacuumAt he u l v S (m p) (z j) (Φ p).1 (Φ p).2) → ContinuousOn m V →
    ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V →
    let w j := fieldCoordinate he u l (z j) Φ q
    let A j := lineConnection he u (fun t => (z j t).1) Φ q
    let P x p := diracPhase he u l v (z 1) Φ x p - diracPhase he u l v (z 0) Φ x p
    ∀ x y, |(∫ p, h p * (2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
        windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
          connectionCurvature (A 0) p x y))) +
        ((∫ p, fderiv ℝ h p y * P x p) - ∫ p, fderiv ℝ h p x * P y p)| ≤ C * ‖x‖ * ‖y‖ *
      ∫ p in V, (‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m p := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_phaseAlong_le hdir hn D K S
  refine ⟨8 * C + 1, by positivity, fun l v z V Φ J q h m hV hΦ hq hq1 H hm hh hc hs => ?_⟩
  intro w A P x y
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · obtain rfl : h = 0 := tsupport_eq_empty_iff.1 (subset_empty_iff.1 hs)
    simp
  have hw j : ContDiffOn ℝ ∞ (w j) V := contDiffOn_fieldCoordinate hdir hΦ.contMDiffOn hq
    (H p₀ hp₀).1.smooth_length (fun p hp => (H p hp).1.length_bounds.2.1) ((H p₀ hp₀).2 j).smooth
  have hA j : ContDiffOn ℝ ∞ (A j) V := contDiffOn_lineConnection (a := fun t => (z j t).1) hdir hV
    hΦ.contMDiffOn hq ((H p₀ hp₀).2 j).smooth.1
  have Hj j p (hp : p ∈ V) := And.intro (H p hp).1 ((H p hp).2 j)
  choose T hT using fun j => h1 l v (z j) V Φ J q h m hV hΦ hq hq1 (Hj j) hm hh hc hs
  have hint {g : ℂ × ℂ → ℝ} (hg : ContinuousOn g V) (x : ℂ × ℂ) :
      Integrable fun p => fderiv ℝ h p x * g p :=
    integrable_mul_of_tsupport_subset ((hh.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ x) ((tsupport_fderiv_apply_subset ℝ x).trans hs) hg
  have hQ j x := continuousOn_diracPhase (he := he) hdir hV hΦ (Hj j) x
  have hPc x : ContinuousOn (P x) V := (hQ 1 x).sub (hQ 0 x)
  have h2 (x y : ℂ × ℂ) : |(∫ p, fderiv ℝ h p x * phaseAlong (w 1) (A 1) y p) -
      (∫ p, fderiv ℝ h p x * phaseAlong (w 0) (A 0) y p) + ∫ p, fderiv ℝ h p x * P y p| ≤
        4 * C * ‖x‖ * ‖y‖ * ∫ p in V, testSize h p * m p := by
    have hP j := (contDiffOn_phaseAlong hV (hw j) (hA j) y).continuousOn
    have e1 := abs_integral_fderiv_mul_le hh hc hs hm (c := 2 * C * ‖y‖) (f := fun p =>
      phaseAlong (w 1) (A 1) y p - T 1 y p - (phaseAlong (w 0) (A 0) y p - T 0 y p) + P y p)
      (fun p hp => ?_) x
    · have e3 := (hT 0 y).2.1 x
      have e4 := (hT 1 y).2.1 x
      have e5 j := integral_sub (hint (hP j) x) (hint (hT j y).1 x)
      have e6 := integral_sub ((hint (hP 1) x).sub (hint (hT 1 y).1 x))
        ((hint (hP 0) x).sub (hint (hT 0 y).1 x))
      have e7 := integral_add (((hint (hP 1) x).sub (hint (hT 1 y).1 x)).sub
        ((hint (hP 0) x).sub (hint (hT 0 y).1 x))) (hint (hPc y) x)
      simp only [Pi.sub_apply, e5] at e6 e7
      simp only [mul_add, mul_sub, e7, e6] at e1
      rw [abs_le] at e1 e3 e4 ⊢
      constructor <;> linarith
    · have e3 := (hT 0 y).2.2 p hp
      have e4 := (hT 1 y).2.2 p hp
      simp only [P]
      rw [abs_le] at e3 e4 ⊢
      constructor <;> linarith
  have hF j : ContinuousOn (fun p => 2 * Real.pi * windingForm (w j) (A j) p ![x, y] +
      connectionCurvature (A j) p x y) V := by
    have e1 := (hA j).continuousOn_fderiv_of_isOpen hV (by simp)
    have e2 := (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![x, y]).continuous.comp_continuousOn
      (contDiffOn_windingForm hV (hw j) (hA j)).continuousOn
    exact (continuousOn_const.mul e2).add
      (((e1.clm_apply continuousOn_const).clm_apply continuousOn_const).sub
        ((e1.clm_apply continuousOn_const).clm_apply continuousOn_const))
  have h3 j := integrable_mul_of_tsupport_subset (μ := volume) hh.continuous hc hs (hF j)
  have h4 := integral_sub (h3 1) (h3 0)
  rw [integral_mul_windingForm_add hV (hw 1) (hA 1) hh hc hs,
    integral_mul_windingForm_add hV (hw 0) (hA 0) hh hc hs] at h4
  have h5 : ∫ p, h p * (2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
      windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
        connectionCurvature (A 0) p x y)) = _ :=
    (integral_congr_ae (.of_forall fun p => by ring)).trans h4
  have h6 : 0 ≤ ‖x‖ * ‖y‖ * ∫ p in V, testSize h p * m p :=
    mul_nonneg (by positivity) (setIntegral_nonneg hV.measurableSet fun p hp => mul_nonneg
      (by rw [testSize]; positivity) ((abs_nonneg _).trans ((H p hp).2 0).abs_sub_le))
  have h7 := h2 x y
  have h8 := h2 y x
  rw [h5]
  change _ ≤ (8 * C + 1) * ‖x‖ * ‖y‖ * ∫ p in V, testSize h p * m p
  rw [abs_le] at h7 h8 ⊢
  constructor <;> linarith

omit [CompactSpace Y] hdir in
/-- The length of the part along the vacuum, in terms of the defect. -/
private theorem mul_abs_one_sub_le {D κ r : ℝ} (hr : 1 ≤ r) {l : ℝ → Y → ℝ}
    {v : ℝ → Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y} {Φ : ℂ × ℂ → ℝ × Y} {q : ℂ × ℂ → ℍ[ℝ]}
    {p : ℂ × ℂ}
    (hq : ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2))
    (h3 : IsFieldAt e D l v (Φ p).1 (Φ p).2)
    (h4 : HasBoundedSpinorAt he u l v κ r z (Φ p).1 (Φ p).2) :
    r * |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2| ≤
      |D| * ((1 + |κ|) * (r * |defect l z (Φ p).1 (Φ p).2|) + κ ^ 2) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  obtain ⟨-, hl, -⟩ := h3.length_bounds
  have hv := h3.eventually_dotProduct_self.self_of_nhds
  have h5 := norm_sq_eq (φ := (z (Φ p).1).2 (Φ p).2) hv (hn (Φ p).2)
  have h6 : 1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2 = (defect l z (Φ p).1 (Φ p).2 +
      ‖betaField he u v z (Φ p).1 (Φ p).2‖ ^ 2) / l (Φ p).1 (Φ p).2 := by
    rw [norm_fieldCoordinate hn hv hq.1 hq.2, div_pow, Real.sq_sqrt hl.le,
      eq_div_iff hl.ne', sub_mul, div_mul_cancel₀ _ hl.ne', defect, h5]
    simp only [alphaField, betaField]
    ring
  have h7 := h4.norm_sq_betaField_le
  set δ := defect l z (Φ p).1 (Φ p).2
  set b := ‖betaField he u v z (Φ p).1 (Φ p).2‖ ^ 2
  have hb : 0 ≤ b := sq_nonneg _
  have h8 : r * (κ / r) = κ := mul_div_cancel₀ κ hr0.ne'
  have h9 : r * (|δ| + b) ≤ (1 + |κ|) * (r * |δ|) + κ ^ 2 := by
    have h10 : κ * δ ≤ |κ| * (r * |δ|) := (le_abs_self _).trans (by
      rw [abs_mul]
      gcongr
      exact le_mul_of_one_le_left (abs_nonneg δ) hr)
    have h11 : κ * (κ / r) ≤ κ ^ 2 := by
      rw [sq, mul_div_assoc']
      exact div_le_self (mul_self_nonneg κ) hr
    linarith
  have h10 : 1 ≤ |D| * l (Φ p).1 (Φ p).2 :=
    h3.one_le.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hl.le)
  rw [h6, abs_div, abs_of_pos hl, mul_div_assoc', div_le_iff₀ hl]
  calc r * |δ + b| ≤ r * (|δ| + b) := by
        gcongr
        exact (abs_add_le δ b).trans_eq (by rw [abs_of_nonneg hb])
    _ ≤ 1 * ((1 + |κ|) * (r * |δ|) + κ ^ 2) := by rwa [one_mul]
    _ ≤ |D| * l (Φ p).1 (Φ p).2 * ((1 + |κ|) * (r * |δ|) + κ ^ 2) := by gcongr
    _ = _ := by ring

omit [CompactSpace Y] in
/-- The length of a spinor of the expected size is near that of the vacuum in the mean. -/
private theorem exists_setIntegral_abs_one_sub_le_aux (D κ E : ℝ) : ∃ B, 0 ≤ B ∧ ∀ r, 1 ≤ r →
    ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (V : Set (ℂ × ℂ))
      (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]), IsOpen V → V ⊆ ball 0 2 →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      HasBoundedSpinorAt he u l v κ r z (Φ p).1 (Φ p).2) →
    IntegrableOn (fun p => r * |defect l z (Φ p).1 (Φ p).2|) V →
    ∫ p in V, r * |defect l z (Φ p).1 (Φ p).2| ≤ E →
      ContinuousOn (fun p => |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2|) V ∧
      IntegrableOn (fun p => |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2|) V ∧
        ∫ p in V, |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2| ≤ B / r := by
  set b := volume.real (ball (0 : ℂ × ℂ) 2)
  have hb : 0 ≤ b := measureReal_nonneg
  refine ⟨|D| * ((1 + |κ|) * |E| + κ ^ 2 * b), by positivity,
    fun r hr l v z V Φ q hV hV2 hΦ hq hq1 H hd hm => ?_⟩
  have hr0 : 0 < r := by linarith
  rcases V.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
    positivity
  have hvol : volume V ≠ ⊤ := ((measure_mono hV2).trans_lt measure_ball_lt_top).ne
  have hvol' : volume.real V ≤ b := measureReal_mono hV2 measure_ball_lt_top.ne
  let g (p : ℂ × ℂ) : ℝ := |D| * ((1 + |κ|) * (r * |defect l z (Φ p).1 (Φ p).2|) + κ ^ 2) / r
  have hg p (hp : p ∈ V) : |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2| ≤ g p := by
    rw [le_div_iff₀' hr0]
    exact mul_abs_one_sub_le hn hr (hq1 p hp) (H p hp).1 (H p hp).2
  have hκ : IntegrableOn (fun _ : ℂ × ℂ => κ ^ 2) V := integrableOn_const hvol
  have hi : IntegrableOn g V := ((hd.const_mul _).add hκ).const_mul |D| |>.div_const r
  have hc : ContinuousOn (fun p => |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2|) V :=
    (continuousOn_const.sub ((contDiffOn_fieldCoordinate hdir hΦ hq (H p₀ hp₀).1.smooth_length
      (fun p hp => (H p hp).1.length_bounds.2.1) (H p₀ hp₀).2.smooth).continuousOn.norm.pow 2)).abs
  have hi' : IntegrableOn (fun p => |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2|) V :=
    hi.mono' (hc.aestronglyMeasurable hV.measurableSet) (ae_restrict_of_forall_mem hV.measurableSet
      fun p hp => (Real.norm_of_nonneg (abs_nonneg _)).trans_le (hg p hp))
  refine ⟨hc, hi', (setIntegral_mono_on hi' hi hV.measurableSet hg).trans ?_⟩
  simp only [g]
  rw [integral_div, integral_const_mul, integral_add (hd.const_mul _) hκ, integral_const_mul,
    setIntegral_const, smul_eq_mul, mul_comm (volume.real _)]
  gcongr
  exact hm.trans (le_abs_self E)

omit [CompactSpace Y] in
/-- The length of a solution is near that of the vacuum in the mean. -/
theorem exists_setIntegral_abs_one_sub_le (D κ E : ℝ) : ∃ B, 0 ≤ B ∧ ∀ r, 1 ≤ r →
    ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ) (z : ℝ → MonopoleFloer.Field Y) (V : Set (ℂ × ℂ))
      (Φ : ℂ × ℂ → ℝ × Y) (q : ℂ × ℂ → ℍ[ℝ]), IsOpen V → V ⊆ ball 0 2 →
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ V → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) →
    ∫ p in V, r * |defect l z (Φ p).1 (Φ p).2| ≤ E →
      ContinuousOn (fun p => |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2|) V ∧
      IntegrableOn (fun p => |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2|) V ∧
        ∫ p in V, |1 - ‖fieldCoordinate he u l z Φ q p‖ ^ 2| ≤ B / r := by
  obtain ⟨B, hB, h1⟩ := exists_setIntegral_abs_one_sub_le_aux (he := he) hdir hn D κ E
  exact ⟨B, hB, fun r hr l v z V Φ q hV hV2 hΦ hq hq1 H hm => h1 r hr l v z V Φ q hV hV2 hΦ hq hq1
    (fun p hp => ⟨(H p hp).1, (H p hp).2.hasBoundedSpinorAt⟩)
      (integrableOn_defect hr hV hV2 hΦ H) hm⟩

/-- The curvature of two solutions for the same field, if the difference from the vacuum is small in
the mean. -/
theorem exists_abs_integral_windingForm_sub_le_div (D κ K E : ℝ) : ∃ C, 0 < C ∧
    ∀ r, C ≤ r → ∀ (l : ℝ → Y → ℝ) (v : ℝ → Y → Fin 3 → ℝ)
      (z : Fin 2 → ℝ → MonopoleFloer.Field Y) (V : Set (ℂ × ℂ)) (Φ : ℂ × ℂ → ℝ × Y)
      (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (q : ℂ × ℂ → ℍ[ℝ]) (h : ℂ × ℂ → ℝ) (M : ℝ), IsOpen V →
    V ⊆ ball 0 2 → IsFieldChart he v K V Φ J → ContDiffOn ℝ ∞ q V →
    (∀ p ∈ V, ‖q p‖ = 1 ∧ imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
    (∀ p ∈ V, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
      ∀ j, HasBoundedSpinorAt he u l v κ r (z j) (Φ p).1 (Φ p).2) →
    (∀ j, IntegrableOn (fun p => r * |defect l (z j) (Φ p).1 (Φ p).2|) V ∧
      ∫ p in V, r * |defect l (z j) (Φ p).1 (Φ p).2| ≤ E) →
    ContDiff ℝ ∞ h → HasCompactSupport h → tsupport h ⊆ V →
    (∀ p, ‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖ ≤ M) →
    let w j := fieldCoordinate he u l (z j) Φ q
    let A j := lineConnection he u (fun t => (z j t).1) Φ q
    ∀ x y, |∫ p, h p * (2 * Real.pi * (windingForm (w 1) (A 1) p ![x, y] -
        windingForm (w 0) (A 0) p ![x, y]) + (connectionCurvature (A 1) p x y -
          connectionCurvature (A 0) p x y))| ≤ C * ‖x‖ * ‖y‖ * M / r := by
  obtain ⟨C, hC, h1⟩ := exists_abs_integral_windingForm_sub_le (he := he) hdir hn D K
    ((2 * κ + 2) * (D + κ))
  obtain ⟨B, hB, h2⟩ := exists_setIntegral_abs_one_sub_le_aux (he := he) hdir hn D κ E
  set b := volume.real (ball (0 : ℂ × ℂ) 2)
  have hb : 0 ≤ b := measureReal_nonneg
  refine ⟨1 + C + C * (2 * B + b), by positivity,
    fun r hr l v z V Φ J q h M hV hV2 hΦ hq hq1 H hm hh hc hs hM => ?_⟩
  intro w A x y
  have hCB : 0 ≤ C * (2 * B + b) := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM 0)
  have hvol : volume V ≠ ⊤ := ((measure_mono hV2).trans_lt measure_ball_lt_top).ne
  have hvol' : volume.real V ≤ b := measureReal_mono hV2 measure_ball_lt_top.ne
  have hw k : ContinuousOn (fun p => |1 - ‖w k p‖ ^ 2|) V ∧
      IntegrableOn (fun p => |1 - ‖w k p‖ ^ 2|) V ∧ ∫ p in V, |1 - ‖w k p‖ ^ 2| ≤ B / r :=
    h2 r hr1 l v (z k) V Φ q hV hV2 hΦ.contMDiffOn hq hq1
      (fun p hp => ⟨(H p hp).1, (H p hp).2 k⟩) (hm k).1 (hm k).2
  let m (p : ℂ × ℂ) : ℝ := |1 - ‖w 0 p‖ ^ 2| + |1 - ‖w 1 p‖ ^ 2| + 1 / r
  have hm0 p : 0 ≤ m p := by
    simp only [m]
    positivity
  have hmc : ContinuousOn m V := ((hw 0).1.add (hw 1).1).add (continuousOn_const (c := 1 / r))
  have hn' p (hp : p ∈ V) : IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧ ∀ j,
      IsNearVacuumAt he u l v ((2 * κ + 2) * (D + κ)) (m p) (z j) (Φ p).1 (Φ p).2 := by
    refine ⟨(H p hp).1, fun j =>
      (((H p hp).2 j).isNearVacuumAt hdir hn hr1 (H p hp).1).mono le_rfl ?_⟩
    have hl := (H p hp).1.length_bounds.2.1
    have hv := (H p hp).1.eventually_dotProduct_self.self_of_nhds
    have e1 : ‖fieldCoordinate he u l (z j) Φ q p‖ ^ 2 =
        ‖alphaField he u v (z j) (Φ p).1 (Φ p).2‖ ^ 2 / l (Φ p).1 (Φ p).2 := by
      rw [norm_fieldCoordinate hn hv (hq1 p hp).1 (hq1 p hp).2, div_pow, Real.sq_sqrt hl.le]
    have e2 : ∀ j, |1 - ‖w j p‖ ^ 2| ≤ |1 - ‖w 0 p‖ ^ 2| + |1 - ‖w 1 p‖ ^ 2| :=
      Fin.forall_fin_two.2 ⟨le_add_of_nonneg_right (abs_nonneg _),
        le_add_of_nonneg_left (abs_nonneg _)⟩
    rw [← e1]
    exact add_le_add (e2 j) (le_refl (1 / r))
  have hv : IntegrableOn (fun _ : ℂ × ℂ => 1 / r) V := integrableOn_const hvol
  have h01 : IntegrableOn (fun p => |1 - ‖w 0 p‖ ^ 2| + |1 - ‖w 1 p‖ ^ 2|) V :=
    (hw 0).2.1.add (hw 1).2.1
  have hmi : IntegrableOn m V := h01.add hv
  have hmB : ∫ p in V, m p ≤ (2 * B + b) / r := by
    have e1 : ∫ p in V, m p = (∫ p in V, (|1 - ‖w 0 p‖ ^ 2| + |1 - ‖w 1 p‖ ^ 2|)) +
        ∫ _ in V, 1 / r := integral_add h01 hv
    have e2 : ∫ p in V, (|1 - ‖w 0 p‖ ^ 2| + |1 - ‖w 1 p‖ ^ 2|) =
        (∫ p in V, |1 - ‖w 0 p‖ ^ 2|) + ∫ p in V, |1 - ‖w 1 p‖ ^ 2| :=
      integral_add (hw 0).2.1 (hw 1).2.1
    have e3 : ∫ _ in V, 1 / r ≤ b / r := by
      rw [setIntegral_const, smul_eq_mul, mul_one_div]
      exact div_le_div_of_nonneg_right hvol' hr0.le
    have e4 := (hw 0).2.2
    have e5 := (hw 1).2.2
    have e6 : (2 * B + b) / r = B / r + B / r + b / r := by ring
    rw [e1, e2, e6]
    exact add_le_add (add_le_add e4 e5) e3
  have hI : ∫ p in V, (‖h p‖ + ‖fderiv ℝ h p‖ + ‖fderiv ℝ (fderiv ℝ h) p‖) * m p ≤
      M * ((2 * B + b) / r) := by
    refine le_trans (integral_mono_of_nonneg (.of_forall fun p => ?_) (hmi.const_mul M)
      (.of_forall fun p => ?_)) ?_
    · exact mul_nonneg (by positivity) (hm0 p)
    · exact mul_le_mul_of_nonneg_right (hM p) (hm0 p)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hmB hM0
  have h3 := h1 l v z V Φ J q h m hV hΦ hq hq1 hn' hmc hh hc hs x y
  have hd {p} (hp : p ∈ V) (j : Fin 2) (x : ℂ × ℂ) : diracPhase he u l v (z j) Φ x p = 0 := by
    have e1 : ∑ i, star (pathUnit i) * covariantPath he u (fun t => (z j t).1) i
        (fun t => (z j t).2) (Φ p).1 (Φ p).2 = 0 := by
      rw [Fintype.sum_option, ((H p hp).2 j).covariantPath_none]
      simp [pathUnit, star_imQ]
    simp only [diracPhase, e1, mul_zero, inner_zero_right, zero_div]
  have h4 (x y : ℂ × ℂ) : ∫ p, fderiv ℝ h p x * (diracPhase he u l v (z 1) Φ y p -
      diracPhase he u l v (z 0) Φ y p) = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ V
    · simp [hd hp]
    · simp [(testSize_eq_zero fun h' => hp (hs h')).2]
  simp only [h4, sub_zero, add_zero] at h3
  refine h3.trans ?_
  calc _ ≤ C * ‖x‖ * ‖y‖ * (M * ((2 * B + b) / r)) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
    _ = C * (2 * B + b) * ‖x‖ * ‖y‖ * M / r := by ring
    _ ≤ _ := by
        gcongr
        linarith

end SeibergWitten.MovingPath

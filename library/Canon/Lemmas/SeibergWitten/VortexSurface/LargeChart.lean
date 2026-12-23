/-
The linearised equation of a holomorphic curve in a large chart.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartAdjoint
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.DualErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableParts
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableWith

/-!
# Large charts of a holomorphic curve

Solutions of the linearised equation of a holomorphic curve may have large supports, and then the
bounds for a chart that contains them are large too. We solve the equation and its adjoint in such a
chart. The errors depend on lengths in the chart at single points only.

## Main results

* `SeibergWitten.VortexSurface.IsCurveChart.isSolvable_of_norm_le`: the equation.
* `SeibergWitten.VortexSurface.IsDualChart.isDualSolvable_of_norm_le`: the adjoint equation.
-/

open MeasureTheory SeibergWitten.DiscSurface
open Set
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  {K K' : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {k k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {a : ℂ → ℝ}
  {A A' C : ℂ → ℂ →L[ℝ] ℂ} {X X' : Set ℂ} {Z Z' : Set (ℝ × Y)}

/-- **Solutions in a large chart.** -/
theorem IsCurveChart.isSolvable_of_norm_le (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hF' : IsDualChart he u v σ d foot Ω K' U F k k' a) (hK : 1 ≤ K) (hFc : ContinuousOn F U)
    (ha : ContinuousOn a U) (hk' : ∀ z ∈ U, 0 ≤ a z ∧ ∀ b, ‖k' z b‖ ^ 2 * a z ≤ ‖b‖ ^ 2)
    (hX : IsCompact X) (hXU : X ⊆ U) (hX'U : X' ⊆ U) {r : ℝ} (hr : 0 < r)
    (hXr : ∀ z ∈ X, ∀ b, ‖b‖ ^ 2 ≤ r ^ 2 * (‖k' z b‖ ^ 2 * a z)) {c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (h : IsPlaneSolvable (planeOperator A A' C) X X' c δ {0}) (hA : ContinuousOn A U)
    (hA' : ContinuousOn A' U) (hC : ContinuousOn C U) (hZ : IsClosed Z ∧ Z ⊆ interior Ω)
    (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω) (hZX : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ F '' X)
    (hXZ : ∀ z ∈ X', F z ∈ Z') :
    IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') (K * (r * c))
      (r * δ) := by
  have hd := hS.isRetraction
  have h0 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : ℍ[ℝ]) :=
    ⟨contMDiff_const, .zero, subset_univ _⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  refine IsNearlySolvable.isSolvable_of_eq_zero (S := {fun _ _ => 0}) hS hZ hZ'
    ⟨by positivity, by positivity⟩ (fun w hw hws hwc hw1 => ?_) (by
      rintro _ rfl
      exact ⟨h0, fun _ _ _ => rfl⟩)
  have hwX (t : ℝ) (y : Y) (h0 : σ t y = 0) (hwy : w t y ≠ 0) : (t, y) ∈ F '' X :=
    hZX _ (mem_of_isTestField_spread hd hws h0 hwy) h0
  obtain ⟨f, hf, hfw, hfX, -⟩ := hF.exists_function_eq_zero hd hX.isClosed hXU hw hwc hX subset_rfl
    hwX
  have hsq {f : ℂ → ℂ} : ∫ z, ‖r • f z‖ ^ 2 = r ^ 2 * ∫ z, ‖f z‖ ^ 2 := by
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
  have hfr : ∫ z, ‖f z‖ ^ 2 ≤ r ^ 2 := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      rw [hfX z hz, norm_zero, zero_pow two_ne_zero]]
    refine (setIntegral_mono_on
      ((hf.contDiff.continuous.norm.pow 2).continuousOn.integrableOn_compact hX)
      (((((hw.1.continuous.comp_continuousOn hFc).norm.pow 2).mul ha).mono
        hXU).integrableOn_compact hX |>.const_mul (r ^ 2)) hX.measurableSet fun z hz => ?_).trans ?_
    · show ‖f z‖ ^ 2 ≤ r ^ 2 * (‖w (F z).1 (F z).2‖ ^ 2 * a z)
      rw [hfw z (hXU hz)]
      exact hXr z hz _
    · show ∫ z in X, r ^ 2 * (‖w (F z).1 (F z).2‖ ^ 2 * a z) ≤ r ^ 2
      rw [integral_const_mul, ← hF'.curveIntegral_eq (fun t y => ‖w t y‖ ^ 2)
        (hw.1.continuous.norm.pow 2) X hX hXU fun t y h0 hn => hwX t y h0 fun h => hn (by simp [h])]
      exact mul_le_of_le_one_right (sq_nonneg r) hw1
  -- the equation on the plane
  obtain ⟨_, rfl, g, hg, hgc, hgf⟩ := h (fun z => r⁻¹ • f z)
    (IsPlaneTest.smul contDiff_const (hf.mono (subset_univ _)))
    (fun z hz => by rw [hfX z hz, smul_zero]) (by
      refine le_of_mul_le_mul_left ?_ (pow_pos hr 2)
      rw [← hsq, mul_one]
      simpa only [smul_inv_smul₀ hr.ne'] using hfr)
  have hgU : IsPlaneTest U fun z => r • g z := (hg.mono hX'U).smul contDiff_const
  have hgs : tsupport (fun z => r • g z) ⊆ X' :=
    (tsupport_smul_subset_right (fun _ => r) g).trans hg.tsupport_subset
  obtain ⟨η, w', hη, hw', hηu, hηw, hgz, hg0, hgΩ⟩ := hF.exists_field _ hgU
  refine ⟨_, rfl, η, w', hη, hgΩ _ fun p _ hpg _ => ?_, hηu, hw', hηw, ?_, ?_⟩
  · obtain ⟨z, hz, hzp⟩ := hpg
    exact hzp ▸ hXZ z (hgs hz)
  · refine ((hF.curveIntegral_le η hη.1.continuous _ hgU.hasCompactSupport hgU.tsupport_subset
      (fun t y h0 hn => by_contra fun h => hn (hg0 t y h0 h).1) _
        (.inl fun z hz => (hgz z hz).1)).1.trans (mul_le_mul_of_nonneg_left
          (setIntegral_le_integral (integrable_norm_sq hgU.contDiff.continuous
            hgU.hasCompactSupport) (.of_forall fun z => sq_nonneg _)) hK0.le)).trans ?_
    rw [hsq, mul_pow K, mul_pow r, sq K, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hgc (sq_nonneg r)).trans
      (le_mul_of_one_le_left (by positivity) hK)) hK0.le
  · obtain ⟨hD, hDc⟩ := hgU.continuous_planeOperator hF'.isOpen hA hA' hC
    have h2 (z : ℂ) : planeOperator A A' C (fun z => r • g z) z - f z =
        r • (planeOperator A A' C g z - r⁻¹ • f z - (0 : ℂ → ℂ) z) := by
      rw [planeOperator_smul (differentiableAt_const _) (hg.contDiff.differentiable (by simp) z)]
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, zero_smul, add_zero, smul_sub,
        smul_inv_smul₀ hr.ne', sub_zero]
    have h3 : Integrable fun z => ‖planeOperator A A' C (fun z => r • g z) z - f z‖ ^ 2 :=
      integrable_norm_sq (hD.sub hf.contDiff.continuous) (hDc.sub hf.hasCompactSupport)
    have hQ : IsCompact (tsupport (fun z => r • g z) ∪ X) :=
      hgU.hasCompactSupport.isCompact.union hX
    have hQU := union_subset hgU.tsupport_subset hXU
    rw [hF'.curveIntegral_eq (fun t y => ‖w' t y - w t y - 0‖ ^ 2)
      (((hw'.1.continuous.sub hw.1.continuous).sub continuous_const).norm.pow 2) _ hQ hQU
        fun t y h0 hn => ?_]
    · refine (integral_mono_of_nonneg (ae_restrict_of_forall_mem hQ.measurableSet fun z hz =>
        mul_nonneg (sq_nonneg _) (hk' z (hQU hz)).1) h3.integrableOn
          (ae_restrict_of_forall_mem hQ.measurableSet fun z hz => ?_)).trans
        ((setIntegral_le_integral h3 (.of_forall fun z => sq_nonneg _)).trans ?_)
      · show ‖w' (F z).1 (F z).2 - w (F z).1 (F z).2 - 0‖ ^ 2 * a z ≤ _
        rw [(hgz z (hQU hz)).2, hfw z (hQU hz), sub_zero, ← map_sub]
        exact (hk' z (hQU hz)).2 _
      · simp only [h2]
        rw [hsq, mul_pow]
        gcongr
    · rw [image_union]
      by_contra h
      rw [mem_union, not_or] at h
      refine hn ?_
      simp [(hg0 t y h0 h.1).2, by_contra fun h' => h.2 (hwX t y h0 h')]

omit [T2Space Y] [CompactSpace Y] in
/-- **The length of a normal field** with given products. -/
private theorem IsDualChart.curveIntegral_norm_sq_le
    (hF : IsDualChart he u v σ d foot Ω K U F k k' a) {μ : ℂ → ℝ} (hμ : ∀ z, 0 ≤ μ z)
    (hk : ∀ z ∈ U, 0 ≤ a z ∧ ∀ b, ‖b‖ ^ 2 ≤ μ z * (‖k z b‖ ^ 2 * a z)) {x : ℝ → Y → ℍ[ℝ]}
    (hx : Continuous fun p : ℝ × Y => x p.1 p.2) {Q : Set ℂ} (hQ : IsCompact Q) (hQU : Q ⊆ U)
    (hxQ : ∀ t y, σ t y = 0 → x t y ≠ 0 → (t, y) ∈ F '' Q) {g ρ : ℂ → ℂ}
    (hg : ∀ z ∈ U, x (F z).1 (F z).2 = k z (g z))
    (hρ : ∀ z ∈ U, ∀ b, ⟪x (F z).1 (F z).2, k z b⟫ * a z = ⟪ρ z, b⟫)
    (hi : Integrable fun z => μ z * ‖ρ z‖ ^ 2) :
    curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) ≤ ∫ z, μ z * ‖ρ z‖ ^ 2 := by
  rw [hF.curveIntegral_eq (fun t y => ‖x t y‖ ^ 2) (hx.norm.pow 2) Q hQ hQU
    fun t y h0 hn => hxQ t y h0 fun h => hn (by simp [h])]
  refine (integral_mono_of_nonneg (ae_restrict_of_forall_mem hQ.measurableSet fun z hz =>
    mul_nonneg (sq_nonneg _) (hk z (hQU hz)).1) hi.integrableOn
      (ae_restrict_of_forall_mem hQ.measurableSet fun z hz => ?_)).trans
    (setIntegral_le_integral hi (.of_forall fun z => mul_nonneg (hμ z) (sq_nonneg _)))
  show ‖x (F z).1 (F z).2‖ ^ 2 * a z ≤ μ z * ‖ρ z‖ ^ 2
  obtain ⟨ha, hkz⟩ := hk z (hQU hz)
  have h1 := hρ z (hQU hz) (g z)
  rw [hg z (hQU hz), real_inner_self_eq_norm_sq] at h1
  rw [hg z (hQU hz)]
  have h2 : 0 ≤ ‖k z (g z)‖ ^ 2 * a z := by positivity
  rcases h2.eq_or_lt with h3 | h3
  · exact h3 ▸ mul_nonneg (hμ z) (sq_nonneg _)
  · refine le_of_mul_le_mul_right ?_ h3
    calc ‖k z (g z)‖ ^ 2 * a z * (‖k z (g z)‖ ^ 2 * a z)
        ≤ ‖ρ z‖ * ‖g z‖ * (‖ρ z‖ * ‖g z‖) :=
          mul_self_le_mul_self h2 (h1.trans_le (real_inner_le_norm _ _))
      _ = ‖ρ z‖ ^ 2 * ‖g z‖ ^ 2 := by ring
      _ ≤ ‖ρ z‖ ^ 2 * (μ z * (‖k z (g z)‖ ^ 2 * a z)) := by gcongr; exact hkz _
      _ = _ := by ring

/-- **Solutions of the adjoint equation in a large chart.** -/
theorem IsDualChart.isDualSolvable_of_norm_le (hF' : IsDualChart he u v σ d foot Ω K' U F k k' a)
    (hF : IsCurveChart he u v σ P B d foot K U F k k' A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R) (hK : 1 ≤ K') (hFc : ContinuousOn F U)
    (ha : ContinuousOn a U) {μ : ℂ → ℝ} (hμ : Continuous μ) (hμ0 : ∀ z, 0 ≤ μ z)
    (hk : ∀ z ∈ U, 0 ≤ a z ∧ ∀ b, ‖k z b‖ ≤ ‖b‖ ∧ ‖b‖ ^ 2 ≤ μ z * (‖k z b‖ ^ 2 * a z))
    (hX : IsCompact X) (hXU : X ⊆ U) (hX'U : X' ⊆ U) {r : ℝ} (hr : 0 < r)
    (hXr : ∀ z ∈ X, a z ≤ r ^ 2) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) {m : ℕ} {f : Fin m → ℂ → ℂ}
    (hf : ∀ i, IsPlaneTest U (f i)) (h : ∀ g, IsPlaneTest X g → ∫ z, ‖g z‖ ^ 2 ≤ 1 →
      ∃ (b : Fin m → ℝ) (w : ℂ → ℂ), IsPlaneTest X' w ∧ ∑ i, b i ^ 2 + ∫ z, ‖w z‖ ^ 2 ≤ c ^ 2 ∧
        ∫ z, μ z * ‖planeAdjoint A A' C w z + ∑ i, b i • f i z - g z‖ ^ 2 ≤ δ ^ 2)
    (hA : ContDiffOn ℝ ∞ A U) (hA' : ContDiffOn ℝ ∞ A' U) (hC : ContDiffOn ℝ ∞ C U)
    (hZ : IsClosed Z ∧ Z ⊆ interior Ω) (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω)
    (hZX : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ F '' X) (hXZ : ∀ z ∈ U, F z ∈ Z')
    {q : Fin m → ℝ → Y → ℍ[ℝ]} (hq : ∀ i, IsTestField univ (q i))
    (hqf : ∀ i (η : ℝ → Y → ℍ[ℝ]) (g : ℂ → ℂ), IsTestField univ η →
      (∀ z ∈ tsupport (f i), η (F z).1 (F z).2 = k z (g z)) →
        curveIntegral e σ foot (fun t y => ⟪q i t y, η t y⟫) = ∫ z, ⟪f i z, g z⟫) :
    IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot Z') (curveRegion σ d foot Z)
      (curveRegion σ d foot Z') (K' * (r * c) + r * c) (r * δ) := by
  have hd := hS.isRetraction
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hv := hS.contMDiff
  have hvl := hS.exists_norm_pathDerivs_le
  have hv1 := hS.dotProduct_self
  have hσ := hS.isNormalSection
  have hcR := hS.exists_norm_le
  have hK0 : 0 < K' := one_pos.trans_le hK
  choose s hs hsv hs0 hsf using fun i => hF'.exists_normal (f i) (hf i)
  have hηZ {Z : Set (ℝ × Y)} {η : ℝ → Y → ℍ[ℝ]}
      (hη : IsTestField (curveRegion σ d foot Z) (spread σ d foot η)) {t : ℝ} {y : Y}
      (h0 : σ t y = 0) (h : (t, y) ∉ Z) : η t y = 0 :=
    not_imp_comm.1 (mem_of_isTestField_spread hd hη h0) h
  have hZ'Ω : Z' ⊆ Ω := hZ'.2.trans interior_subset
  have hco {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η)
      (hηv : ∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y))
      (h : ∀ t y, σ t y = 0 → (t, y) ∉ Z' → η t y = 0) : ∃ g : ℂ → ℂ,
        ∀ z ∈ U, η (F z).1 (F z).2 = k z (g z) := by
    obtain ⟨g, -, h1, -⟩ := hF'.exists_coordinates η hη hηv ((closure_minimal (fun p hp =>
      by_contra fun h1 => hp.2 (h _ _ hp.1 h1)) hZ'.1).trans hZ'Ω)
    exact ⟨g, h1⟩
  have h1 := IsNearlyDualSolvable.isDualSolvable hn hn1 hv hvl hv1 hσ hd hcR hZ' hZ hZ'
    (K := K' * (r * c)) (K' := r * c) (δ := r * δ) (δ' := 0) (q := q) (S := {x | ∃ b : Fin m → ℝ,
      ∑ i, b i ^ 2 ≤ (r * c) ^ 2 ∧ x = fun t y => ∑ i, b i • s i t y})
    ⟨by positivity, by positivity, by positivity, le_rfl⟩ (fun i => (hq i).1.continuous)
    (fun g hg hgs hgv hg1 => ?_) ?_
  · rwa [add_zero] at h1
  · have hgX (t : ℝ) (y : Y) (h0 : σ t y = 0) (hgy : g t y ≠ 0) : (t, y) ∈ F '' X :=
      hZX _ (mem_of_isTestField_spread hd hgs h0 hgy) h0
    obtain ⟨G, hG, hGg, -⟩ := hF'.exists_isPlaneTest hg hX hXU hgX
    have hsq {f : ℂ → ℂ} : ∫ z, ‖r • f z‖ ^ 2 = r ^ 2 * ∫ z, ‖f z‖ ^ 2 := by
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, integral_const_mul]
    have hGr : ∫ z, ‖G z‖ ^ 2 ≤ r ^ 2 := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hz (hG.tsupport_subset h), norm_zero,
          zero_pow two_ne_zero]]
      refine (setIntegral_mono_on
        ((hG.contDiff.continuous.norm.pow 2).continuousOn.integrableOn_compact hX)
        (((((hg.1.continuous.comp_continuousOn hFc).norm.pow 2).mul ha).mono hXU
          ).integrableOn_compact hX |>.const_mul (r ^ 2)) hX.measurableSet fun z hz => ?_).trans ?_
      · show ‖G z‖ ^ 2 ≤ r ^ 2 * (‖g (F z).1 (F z).2‖ ^ 2 * a z)
        obtain ⟨ha0, hkz⟩ := hk z (hXU hz)
        have h1 := hGg z (hXU hz) (G z)
        rw [real_inner_self_eq_norm_sq] at h1
        have h2 : ‖G z‖ ^ 2 ≤ ‖g (F z).1 (F z).2‖ * ‖G z‖ * a z :=
          h1 ▸ mul_le_mul_of_nonneg_right ((real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hkz _).1 (norm_nonneg _))) ha0
        have h3 : ‖G z‖ ≤ ‖g (F z).1 (F z).2‖ * a z := by
          rcases (norm_nonneg (G z)).eq_or_lt with h | h
          · rw [← h]
            positivity
          · nlinarith
        calc ‖G z‖ ^ 2 ≤ (‖g (F z).1 (F z).2‖ * a z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
          _ = a z * (‖g (F z).1 (F z).2‖ ^ 2 * a z) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hXr z hz) (by positivity)
      · show ∫ z in X, r ^ 2 * (‖g (F z).1 (F z).2‖ ^ 2 * a z) ≤ r ^ 2
        rw [integral_const_mul, ← hF'.curveIntegral_eq (fun t y => ‖g t y‖ ^ 2)
          (hg.1.continuous.norm.pow 2) X hX hXU fun t y h0 hn => hgX t y h0 fun h =>
            hn (by simp [h])]
        exact mul_le_of_le_one_right (sq_nonneg r) hg1
    -- the equation on the plane
    obtain ⟨b, w₀, hw₀, hbw, hwδ⟩ := h (fun z => r⁻¹ • G z) (hG.smul contDiff_const) (by
      refine le_of_mul_le_mul_left ?_ (pow_pos hr 2)
      rw [← hsq, mul_one]
      simpa only [smul_inv_smul₀ hr.ne'] using hGr)
    have hwU : IsPlaneTest U fun z => r • w₀ z := (hw₀.mono hX'U).smul contDiff_const
    obtain ⟨w, s₁, hw, hwc, hs₁, hsv₁, hs0₁, hsf₁, hwΩ, hwn, hwv⟩ :=
      hF'.exists_isDualValue hF hd hA hA' hC hwU
    have hD (z : ℂ) : planeAdjoint A A' C (fun z => r • w₀ z) z = r • planeAdjoint A A' C w₀ z := by
      have h1 (B : ℂ → ℂ →L[ℝ] ℂ) (v : ℂ) :
          fderiv ℝ (fun x => (B x).adjoint (r • w₀ x)) z v =
            r • fderiv ℝ (fun x => (B x).adjoint (w₀ x)) z v := by
        simp only [map_smul]
        exact DFunLike.congr_fun (congrFun (fderiv_const_smul_field r) z) v
      rw [planeAdjoint, planeAdjoint, h1, h1, map_smul, smul_sub, smul_sub]
    have hb0 : 0 ≤ ∑ i, b i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hw0 : 0 ≤ ∫ z, ‖w₀ z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
    refine ⟨fun t y => ∑ i, -(r * b i) • s i t y, ⟨fun i => -(r * b i), ?_, rfl⟩, w, hw,
      hwΩ _ fun p _ hpw _ => ?_, hwc, ?_, fun η w' hη hηs hηv hw' hηw => ?_⟩
    · simp only [neg_sq, mul_pow, ← Finset.mul_sum]
      gcongr
      linarith
    · obtain ⟨z, hz, hzp⟩ := hpw
      exact hzp ▸ hXZ z (hwU.tsupport_subset hz)
    · refine hwn.trans ?_
      rw [hsq, mul_pow K', mul_pow r, sq K', mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)).trans
        (le_mul_of_one_le_left (by positivity) hK)) hK0.le
    · -- the rest of the field
      obtain ⟨x, hx⟩ : ∃ x : ℝ → Y → ℍ[ℝ], x = fun t y =>
        g t y - ∑ i, (r * b i) • s i t y - s₁ t y := ⟨_, rfl⟩
      have hxt : IsTestField univ x := hx ▸ (hg.sub (.sum fun i => (hs i).smul _)).sub hs₁
      have hxv (t : ℝ) (y : Y) : imQ (v t y) * x t y = x t y * imQ (direction he u y) := by
        simp only [hx, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
          smul_mul_assoc, hgv, hsv, hsv₁]
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = X ∪ tsupport (fun z => r • w₀ z) ∪ ⋃ i, tsupport (f i) := ⟨_, rfl⟩
      have hQc : IsCompact Q := hQ ▸ (hX.union hwU.hasCompactSupport).union
        (isCompact_iUnion fun i => (hf i).hasCompactSupport)
      have hQU : Q ⊆ U := hQ ▸ union_subset (union_subset hXU hwU.tsupport_subset)
        (iUnion_subset fun i => (hf i).tsupport_subset)
      have hxQ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : x t y ≠ 0) : (t, y) ∈ F '' Q := by
        by_contra h1
        rw [hQ, image_union, image_union, image_iUnion, mem_union, mem_union, not_or, not_or,
          mem_iUnion, not_exists] at h1
        refine hy ?_
        rw [hx]
        simp only [by_contra fun h => h1.1.1 (hgX t y h0 h), (hs0₁ t y h0 h1.1.2).2,
          fun i => hs0 i t y h0 (h1.2 i), smul_zero, Finset.sum_const_zero, sub_zero]
      have hxZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (h1 : (t, y) ∉ Z') : x t y = 0 := by
        by_contra h2
        obtain ⟨z, hz, hzt⟩ := hxQ t y h0 h2
        exact h1 (hzt ▸ hXZ z (hQU hz))
      obtain ⟨y, hy⟩ := hco hxt hxv hxZ
      obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun z =>
        planeAdjoint A A' C w₀ z + ∑ i, b i • f i z - r⁻¹ • G z := ⟨_, rfl⟩
      have hxρ (z : ℂ) (hz : z ∈ U) (b' : ℂ) : ⟪x (F z).1 (F z).2, k z b'⟫ * a z =
          ⟪-(r • ρ z), b'⟫ := by
        have h1 : -(r • ρ z) = G z - ∑ i, (r * b i) • f i z - r • planeAdjoint A A' C w₀ z := by
          simp only [hρ, smul_sub, smul_add, smul_inv_smul₀ hr.ne', Finset.smul_sum, smul_smul]
          abel
        rw [h1, inner_sub_left, inner_sub_left, sum_inner, ← hD, ← hGg z hz, ← (hsf₁ z hz b').2, hx]
        simp only [inner_sub_left, sum_inner, real_inner_smul_left, sub_mul, Finset.sum_mul,
          mul_assoc, hsf _ z hz]
      have hDw := isPlaneTest_planeAdjoint hF'.isOpen hA hA' hC (hw₀.mono hX'U)
      have hρi : Integrable fun z => μ z * ‖r • ρ z‖ ^ 2 := by
        have h1 : Continuous ρ := hρ ▸ (hDw.contDiff.continuous.add (continuous_finsetSum _
          fun i _ => (hf i).contDiff.continuous.const_smul (b i))).sub
            (hG.contDiff.continuous.const_smul r⁻¹)
        refine (hμ.mul ((h1.const_smul r).norm.pow 2)).integrable_of_hasCompactSupport
          (.intro (hQc.union hDw.hasCompactSupport) fun z hz => ?_)
        rw [mem_union, not_or, hQ, mem_union, mem_union, not_or, not_or, mem_iUnion,
          not_exists] at hz
        simp [hρ, image_eq_zero_of_notMem_tsupport hz.2, image_eq_zero_of_notMem_tsupport
          fun h => hz.1.1.1 (hG.tsupport_subset h),
          fun i => image_eq_zero_of_notMem_tsupport (hz.1.2 i)]
      have h2 : curveIntegral e σ foot (fun t y => ‖x t y‖ ^ 2) ≤ (r * δ) ^ 2 := by
        refine (hF'.curveIntegral_norm_sq_le hμ0 (fun z hz => ⟨(hk z hz).1, fun b =>
          ((hk z hz).2 b).2⟩) hxt.1.continuous hQc hQU hxQ hy hxρ (by
            simpa only [norm_neg] using hρi)).trans ?_
        simp only [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_left_comm _ (r ^ 2),
          integral_const_mul]
        gcongr
        simpa only [hρ] using hwδ
      have h3 := (curveIntegral_add hn hn1 hv hvl hv1 hσ hd hcR
        (isCurveFunction_inner hZ'.1 hZ'Ω hxt.1.continuous hη.isCompactPath fun t y h0 h =>
          .inr (hηZ hηs h0 h))
        (isCurveFunction_inner_sub hZ'.1 hZ'Ω hs₁.1.continuous hη.isCompactPath hw.1.continuous
          hw'.isCompactPath fun t y h0 h => ⟨.inr (hηZ hηs h0 h), ?_⟩) 1 1
        (h := fun t y => ⟪g t y + ∑ i, -(r * b i) • s i t y, η t y⟫ - ⟪w t y, w' t y⟫)
        fun t y _ => ?_)
      · rw [one_mul, one_mul, abs_eq_zero.1 (le_antisymm ((hwv Z' hZ'.1 hZ'Ω η w' hη hηs hηv hw'
          hηw).trans_eq (zero_mul _)) (abs_nonneg _)), add_zero] at h3
        rw [h3]
        refine (IsCompactPath.abs_curveIntegral_inner_le hn hn1 hv hvl hv1 hσ hd hcR hZ'.1 hZ'Ω
          hxt.isCompactPath hη.isCompactPath (fun t y h0 h => not_imp_comm.1 (hxZ t y h0) h)
            fun t y h0 h => not_imp_comm.1 (hηZ hηs h0) h).trans
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, h2⟩)
                (Real.sqrt_nonneg _))
      · refine (hs0₁ t y h0 fun h1 => ?_).1
        obtain ⟨z, hz, hzt⟩ := h1
        exact h (hzt ▸ hXZ z (hwU.tsupport_subset hz))
      · simp only [hx, neg_smul, Finset.sum_neg_distrib, inner_sub_left, inner_add_left,
          inner_neg_left]
        ring
  · rintro _ ⟨b, hb, rfl⟩
    have h0 (Ω : Set (ℝ × Y)) : IsTestField Ω fun _ _ => (0 : ℍ[ℝ]) :=
      ⟨contMDiff_const, .zero, by simp [tsupport]⟩
    have h0' (Ω : Set (ℝ × Y)) : IsTestField Ω (spread σ d foot fun _ _ => (0 : ℍ[ℝ])) := by
      convert h0 Ω using 2
      funext y
      simp [spread]
    refine ⟨.sum fun i => (hs i).smul _, fun t y h2 hy => ?_, fun _ _ => 0, b, h0 _, h0' _,
      fun t y _ b b' _ _ => inner_zero_left _, ?_, fun η w' hη hηs hηv _ _ => ?_⟩
    · by_contra h
      refine hy (Finset.sum_eq_zero fun i _ => ?_)
      rw [hs0 i t y h2 ?_, smul_zero]
      rintro ⟨z, hz, hzt⟩
      exact h (hzt ▸ hXZ z ((hf i).tsupport_subset hz))
    · rw [hd.curveIntegral_eq_zero fun t y _ => by rw [norm_zero, zero_pow two_ne_zero], add_zero]
      exact hb
    · obtain ⟨g, hg⟩ := hco hη hηv fun t y => hηZ hηs
      have h2 {x : ℝ → Y → ℍ[ℝ]} (hx : Continuous fun p : ℝ × Y => x p.1 p.2) :
          IsCurveFunction σ Ω fun t y => ⟪x t y, η t y⟫ :=
        isCurveFunction_inner hZ'.1 hZ'Ω hx hη.isCompactPath fun t y h0 h => .inr (hηZ hηs h0 h)
      have h3 (i : Fin m) : curveIntegral e σ foot (fun t y => ⟪s i t y, η t y⟫) =
          ∫ z, ⟪f i z, g z⟫ := by
        refine (hF'.curveIntegral_eq (fun t y => ⟪s i t y, η t y⟫)
          ((hs i).1.continuous.inner hη.1.continuous) _ (hf i).hasCompactSupport
          (hf i).tsupport_subset fun t y h0 hn => by_contra fun h => hn (by
            rw [hs0 i t y h0 h, inner_zero_left])).trans ((setIntegral_congr_fun
              (isClosed_tsupport _).measurableSet fun z hz => ?_).trans
                (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
                  rw [image_eq_zero_of_notMem_tsupport hz, inner_zero_left]))
        have hzU := (hf i).tsupport_subset hz
        rw [hg z hzU, hsf i z hzU]
      rw [curveIntegral_sum hn hn1 hv hvl hv1 hσ hd hcR
        (f := fun i t y => ⟪b i • s i t y - b i • q i t y, η t y⟫)
        (fun i => h2 (((hs i).1.continuous.const_smul (b i)).sub
          ((hq i).1.continuous.const_smul (b i))))
        fun t y _ => ?_, Finset.sum_eq_zero fun i _ => ?_, abs_zero, zero_mul]
      · rw [curveIntegral_add hn hn1 hv hvl hv1 hσ hd hcR (h2 (hs i).1.continuous)
          (h2 (hq i).1.continuous) (b i) (-b i) fun t y _ => ?_,
          hqf i η g hη fun z hz => hg z ((hf i).tsupport_subset hz), h3, neg_mul, add_neg_cancel]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, neg_mul, sub_eq_add_neg]
      · rw [inner_zero_left, sub_zero, ← sum_inner, Finset.sum_sub_distrib]

end SeibergWitten.VortexSurface

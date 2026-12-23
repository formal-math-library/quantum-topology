/-
Interior bounds of functions on the cylinder from their integrals.
-/
import Canon.Lemmas.Riemannian.TubeWarp
import Canon.Lemmas.SeibergWitten.LargeField.InteriorMaximum
import Canon.Lemmas.SeibergWitten.LargeField.MeanValueFamily

/-!
# Interior bounds from integrals

A function on the cylinder over a closed three-manifold whose Laplacian is bounded below on a
compact set is bounded inside this set by its integral. The constants are uniform for compact
families of frames.

## Main results

* `SeibergWitten.LargeField.exists_bound_levelCutoff`: cut-off functions at the levels of a function
  with compact support.
* `SeibergWitten.LargeField.exists_le_integral_level`: the bound of a function at a point by its
  integral over the points of similar height.
* `SeibergWitten.LargeField.exists_pow_mul_le_integral`: the bound from the integral.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ) (hE : IsFrameFamily e)
  (hM : IsCompact M)

include hE hM in
/-- The derivatives of a function with compact support are bounded, uniformly for a compact family
of frames. -/
theorem exists_bound_of_hasCompactSupport [CompactSpace Y] {f : ℝ → Y → ℝ}
    (hf : IsSmoothFunctionFamily f) (hc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) :
    ∃ c, 0 ≤ c ∧ ∀ w ∈ M, ∀ t y,
      (∀ i, |pathDeriv (e w) i f t y| ≤ c) ∧ |metricLaplacian (he w) f t y| ≤ c := by
  obtain ⟨T, hT⟩ := hc.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨c, hc, h⟩ := exists_abs_pathLaplacian_le (he := he) hE hM hf T
  refine ⟨c, hc, fun w hw t y => ?_⟩
  by_cases hp : (t, y) ∈ tsupport fun p : ℝ × Y => f p.1 p.2
  · exact ⟨(h w hw t (hT _ hp) y).1, (h w hw t (hT _ hp) y).2.2⟩
  · obtain ⟨h1, h2⟩ := pathDeriv_eq_zero_of_notMem_tsupport (he w) hp
    exact ⟨fun i => by rwa [h1 i, abs_zero], by rwa [h2, abs_zero]⟩

variable [CompactSpace Y]

include hE hM in
/-- **Cut-off functions at a level** of a function with compact support. -/
theorem exists_bound_levelCutoff {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) : ∃ a, 1 ≤ a ∧ ∀ s c : ℝ, 0 < s → s ≤ 1 →
      ∀ ζ : ℝ → Y → ℝ, (ζ = fun t y => Real.smoothTransition ((f t y - c) / s)) →
        IsSmoothFunctionFamily ζ ∧ ∀ w ∈ M, ∀ t y, (∀ i, |pathDeriv (e w) i ζ t y| ≤ a / s) ∧
          |metricLaplacian (he w) ζ t y| ≤ (a / s) ^ 2 := by
  obtain ⟨c₀, hc₀, h0⟩ := Riemannian.exists_abs_deriv_smoothTransition_le
  obtain ⟨c₁, hc₁, h1⟩ := exists_bound_of_hasCompactSupport he hE hM hf hc
  set a := 1 + c₀ * c₁ + 4 * c₀ * c₁ ^ 2 with ha
  have k1 : 0 ≤ c₀ * c₁ := by positivity
  have k2 : 0 ≤ 4 * c₀ * c₁ ^ 2 := by positivity
  have ha1 : 1 ≤ a := by linarith
  refine ⟨a, ha1, fun s c hs hs1 ζ hζ => ?_⟩
  set φ : ℝ → ℝ := fun x => Real.smoothTransition ((x - c) / s)
  have hφ : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ1 (x : ℝ) : HasDerivAt φ (s⁻¹ * deriv Real.smoothTransition ((x - c) / s)) x := by
    have := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      ((x - c) / s)).hasDerivAt.comp x (((hasDerivAt_id' x).sub_const c).div_const s)
    exact this.congr_deriv (by ring)
  have hφ2 : deriv φ = fun x => s⁻¹ * deriv Real.smoothTransition ((x - c) / s) :=
    funext fun x => (hφ1 x).deriv
  have hφ3 (x : ℝ) : deriv (deriv φ) x =
      s⁻¹ ^ 2 * deriv (deriv Real.smoothTransition) ((x - c) / s) := by
    have h2 : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).iterate_deriv 1
    have := ((h2.differentiable (by simp) ((x - c) / s)).hasDerivAt.comp x
      (((hasDerivAt_id' x).sub_const c).div_const s)).const_mul s⁻¹
    rw [hφ2]
    exact this.deriv.trans (by ring)
  rw [hζ]
  refine ⟨hφ.contMDiff.comp hf, fun w hw t y => ⟨fun i => ?_, ?_⟩⟩
  · have h2 : pathDeriv (e w) i (fun t y => φ (f t y)) t y =
        deriv φ (f t y) * pathDeriv (e w) i f t y :=
      congrFun (congrFun (pathDeriv_comp (e := e w) hφ hf i) t) y
    have h3 := mul_le_mul (h0 ((f t y - c) / s)).1 ((h1 w hw t y).1 i) (abs_nonneg _) hc₀
    rw [h2, hφ2, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hs), mul_assoc, ← div_eq_inv_mul]
    gcongr
    linarith
  · obtain ⟨h2, h3⟩ := h1 w hw t y
    obtain ⟨h4, h5⟩ := h0 ((f t y - c) / s)
    have h6 : ∑ i, pathDeriv (e w) i f t y ^ 2 ≤ 4 * c₁ ^ 2 := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => ?_).trans_eq (nsmul_eq_mul _ (c₁ ^ 2))
      exact sq_le_sq' (by linarith [(abs_le.1 (h2 i)).1]) (abs_le.1 (h2 i)).2
    have h7 : 0 ≤ ∑ i, pathDeriv (e w) i f t y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h8 := mul_le_mul h4 h3 (abs_nonneg _) hc₀
    have h9 := mul_le_mul h5 h6 h7 hc₀
    have hs2 : s⁻¹ ≤ s⁻¹ ^ 2 := by
      have : 1 ≤ s⁻¹ := (one_le_inv₀ hs).2 hs1
      nlinarith
    rw [metricLaplacian_comp (he w) hφ hf, hφ3, hφ2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg h7, abs_of_pos (inv_pos.2 hs),
      abs_of_nonneg (sq_nonneg s⁻¹), mul_assoc, mul_assoc,
      show (a / s) ^ 2 = s⁻¹ ^ 2 * a ^ 2 by ring]
    have h10 : s⁻¹ * (c₀ * c₁) ≤ s⁻¹ ^ 2 * (c₀ * c₁) := by gcongr
    have h11 := mul_le_mul_of_nonneg_left h8 (inv_pos.2 hs).le
    have h12 := mul_le_mul_of_nonneg_left h9 (sq_nonneg s⁻¹)
    have h13 : s⁻¹ ^ 2 * (c₀ * c₁ + c₀ * (4 * c₁ ^ 2)) ≤ s⁻¹ ^ 2 * a ^ 2 := by
      gcongr
      nlinarith
    linarith

variable [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The integral over a piece of the cylinder of a function with compact support. -/
theorem integral_le_setIntegral {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {h : ℝ → Y → ℝ}
    {T : Set (ℝ × Y)} (hT : IsCompact T) (hh : Continuous fun p : ℝ × Y => h p.1 p.2)
    (h0 : ∀ t y, 0 ≤ h t y) (hT0 : ∀ p ∉ T, h p.1 p.2 = 0) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ∫ y, h t y ∂frameVolume e ≤
      ∫ p in T, h p.1 p.2 ∂(volume.prod (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hc : HasCompactSupport fun p : ℝ × Y => h p.1 p.2 :=
    .of_support_subset_isCompact hT fun p hp => by_contra fun h => hp (hT0 p h)
  have hi : Integrable (fun p : ℝ × Y => h p.1 p.2) (volume.prod (frameVolume e)) :=
    hh.integrable_of_hasCompactSupport hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hT0, intervalIntegral.integral_of_le hab]
  refine Eq.trans_le ?_ (setIntegral_le_integral (s := Ioc a b ×ˢ univ) hi
    (.of_forall fun p => h0 p.1 p.2))
  rw [setIntegral_prod _ hi.integrableOn, Measure.restrict_univ]

include hE hM in
/-- **The mean value inequality on the levels** of a function with compact support: it bounds a
function at a point by its integral over the points of similar height. -/
theorem exists_le_integral_level {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hf1 : ∀ t y, f t y ≤ 1) (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ w ∈ M, ∀ g : ℝ → Y → ℝ, IsSmoothFunctionFamily g →
      (∀ t y, 0 ≤ g t y) → ∀ (p : ℝ × Y) (d B K N ρ : ℝ), f p.1 p.2 = d → 0 < d → 0 ≤ B → 0 ≤ K →
      0 ≤ N → 0 < ρ → ρ ≤ ρ₀ * d → (∀ q : ℝ × Y, 7 / 8 * d ≤ f q.1 q.2 → g q.1 q.2 ≤ N ∧
        -B - K * g q.1 q.2 ≤ metricLaplacian (he w) g q.1 q.2) →
      g p.1 p.2 ≤ C * (((ρ ^ 4)⁻¹ + K ^ 2) * (∫ q in {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2}, g q.1 q.2
        ∂(volume.prod (frameVolume (e w)))) + ρ ^ 2 * B + ρ / d * N) := by
  obtain ⟨R, hR⟩ := hfc.isCompact.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_hasMeanValue he hE hM (-R) R
  obtain ⟨a, ha, hζ⟩ := exists_bound_levelCutoff he hE hM hf hfc
  have ha0 : 0 < a := by linarith
  refine ⟨32 * a * C, min ρ₀ (1 / (16 * a)), by positivity, by positivity,
    fun w hw g hg hg0 p d B K N ρ hp hd hB hK hN hρ hρd h => ?_⟩
  have hd1 : d ≤ 1 := hp ▸ hf1 _ _
  have hT0 (q : ℝ × Y) (hq : 7 / 8 * d ≤ f q.1 q.2) : q ∈ tsupport fun p : ℝ × Y => f p.1 p.2 :=
    subset_tsupport _ (ne_of_gt (by linarith))
  have hT : IsCompact {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2} :=
    hfc.isCompact.of_isClosed_subset (isClosed_le continuous_const hf.continuous) hT0
  obtain ⟨hζs, hζd⟩ := hζ (d / 8) (7 / 8 * d) (by positivity) (by linarith) _ rfl
  set ζ : ℝ → Y → ℝ := fun t y => Real.smoothTransition ((f t y - 7 / 8 * d) / (d / 8))
  have hζ01 (t : ℝ) (y : Y) : ζ t y ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hζ0 (q : ℝ × Y) (hq : ¬7 / 8 * d ≤ f q.1 q.2) : ζ q.1 q.2 = 0 :=
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
  have hζT : (tsupport fun p : ℝ × Y => ζ p.1 p.2) ⊆ {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2} :=
    closure_minimal (fun q hq => by_contra fun h => hq (hζ0 q h)) hT.isClosed
  have hζ1 : ζ p.1 p.2 = 1 := Real.smoothTransition.one_of_one_le (by
    rw [hp, le_div_iff₀ (by positivity)]
    linarith)
  have hρa : ρ * (a / (d / 8)) = 8 * a * (ρ / d) := by
    field_simp
  have hρ1 : ρ ≤ ρ₀ := hρd.trans ((mul_le_of_le_one_right (by positivity) hd1).trans
    (min_le_left _ _))
  have hρ2 : 8 * a * (ρ / d) ≤ 1 := by
    have h1 : ρ / d ≤ 1 / (16 * a) :=
      (div_le_iff₀ hd).2 (hρd.trans (by gcongr; exact min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * a)
    have h3 : 8 * a * (1 / (16 * a)) = 1 / 2 := by
      field_simp
      norm_num
    linarith
  have key := (H w hw).mul_le hC.le hζs hg hζ01 hg0 hB hK hN (by positivity : 0 ≤ a / (d / 8)) hρ
    hρ1 (hζd w hw) (fun q hq => h q (hζT hq)) (abs_le.1 (hR p (hT0 p (by linarith)))) p.2
  have hζg : Continuous fun p : ℝ × Y => ζ p.1 p.2 * g p.1 p.2 := hζs.continuous.mul hg.continuous
  have := isLocallyFiniteMeasure_frameVolume (he w)
  have hI := (integral_le_setIntegral (he w) hT hζg (fun t y => mul_nonneg (hζ01 t y).1 (hg0 t y))
    (fun q hq => by rw [hζ0 q hq, zero_mul]) (by linarith : p.1 - ρ ≤ p.1 + ρ)).trans
      (setIntegral_mono_on (hζg.continuousOn.integrableOn_compact hT)
        (hg.continuous.continuousOn.integrableOn_compact hT) hT.measurableSet fun q _ =>
          mul_le_of_le_one_left (hg0 _ _) (hζ01 _ _).2)
  have hI0 : 0 ≤ ∫ q in {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2}, g q.1 q.2
      ∂(volume.prod (frameVolume (e w))) :=
    setIntegral_nonneg hT.measurableSet fun q _ => hg0 q.1 q.2
  set I := ∫ q in {q : ℝ × Y | 7 / 8 * d ≤ f q.1 q.2}, g q.1 q.2 ∂(volume.prod (frameVolume (e w)))
  rw [hζ1, one_mul, hρa] at key
  refine key.trans ?_
  have h1 : 8 * a * (ρ / d) + (8 * a * (ρ / d)) ^ 2 ≤ 2 * (8 * a * (ρ / d)) := by
    have h2 : 0 ≤ 8 * a * (ρ / d) := by positivity
    nlinarith
  have h2 := mul_le_mul_of_nonneg_right h1 hN
  have h3 := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ (ρ ^ 4)⁻¹ + K ^ 2)
  have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left h3 (ρ ^ 2 * B)) h2)
    (by positivity : 0 ≤ 2 * C)
  refine h4.trans ?_
  have h5 : 2 * C ≤ 32 * a * C := by nlinarith
  have h6 := mul_le_mul_of_nonneg_right h5
    (by positivity : 0 ≤ ((ρ ^ 4)⁻¹ + K ^ 2) * I + ρ ^ 2 * B)
  linarith

include hE hM in
/-- **Interior bounds** of a function with a bounded Laplacian from its integral. -/
theorem exists_pow_mul_le_integral {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hf01 : ∀ t y, f t y ∈ Icc 0 1) (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2) :
    ∃ C, 0 < C ∧ ∀ w ∈ M, ∀ g : ℝ → Y → ℝ, IsSmoothFunctionFamily g → (∀ t y, 0 ≤ g t y) →
      ∀ B K, 0 ≤ B → 0 ≤ K → (∀ p ∈ tsupport fun p : ℝ × Y => f p.1 p.2,
        -B - K * g p.1 p.2 ≤ metricLaplacian (he w) g p.1 p.2) → ∀ t y, f t y ^ 4 * g t y ≤
          C * ((1 + K ^ 2) * (∫ p in tsupport fun p : ℝ × Y => f p.1 p.2, g p.1 p.2
            ∂(volume.prod (frameVolume (e w)))) + B) := by
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_le_integral_level he hE hM hf (fun t y => (hf01 t y).2) hfc
  set ε := min ρ₀ (1 / (8 * C))
  have hε0 : 0 < ε := by positivity
  refine ⟨2 * C * (1 + (ε ^ 4)⁻¹ + ε ^ 2), by positivity, fun w hw g hg hg0 B K hB hK h t₁ y₁ => ?_⟩
  set T := tsupport fun p : ℝ × Y => f p.1 p.2
  have := isLocallyFiniteMeasure_frameVolume (he w)
  have hT : IsCompact T := hfc
  have hI : 0 ≤ ∫ p in T, g p.1 p.2 ∂(volume.prod (frameVolume (e w))) :=
    setIntegral_nonneg hT.measurableSet fun p _ => hg0 p.1 p.2
  set I := ∫ p in T, g p.1 p.2 ∂(volume.prod (frameVolume (e w)))
  have hf0 (p : ℝ × Y) (hp : p ∉ T) : f p.1 p.2 = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => f p.1 p.2) hp
  have hR : 0 ≤ 2 * C * (1 + (ε ^ 4)⁻¹ + ε ^ 2) * ((1 + K ^ 2) * I + B) := by positivity
  by_cases h1 : (t₁, y₁) ∈ T
  swap
  · rw [show f t₁ y₁ = 0 from hf0 _ h1, zero_pow four_ne_zero, zero_mul]
    exact hR
  obtain ⟨p₀, hp₀, hm⟩ := hT.exists_isMaxOn ⟨_, h1⟩
    ((hf.continuous.pow 4).mul hg.continuous).continuousOn
  have hm' (p : ℝ × Y) (hp : p ∈ T) :
      f p.1 p.2 ^ 4 * g p.1 p.2 ≤ f p₀.1 p₀.2 ^ 4 * g p₀.1 p₀.2 := hm hp
  refine (hm' _ h1).trans ?_
  obtain ⟨hd, hd1⟩ := hf01 p₀.1 p₀.2
  have hg₀ := hg0 p₀.1 p₀.2
  rcases hd.eq_or_lt with hd | hd
  · rw [← hd, zero_pow four_ne_zero, zero_mul]
    exact hR
  have hdT : {q : ℝ × Y | 7 / 8 * f p₀.1 p₀.2 ≤ f q.1 q.2} ⊆ T :=
    fun q (hq : 7 / 8 * f p₀.1 p₀.2 ≤ f q.1 q.2) => subset_tsupport _ (ne_of_gt (by linarith))
  have key := H w hw g hg hg0 p₀ _ B K (4 * g p₀.1 p₀.2) (ε * f p₀.1 p₀.2) rfl hd hB hK
    (by positivity) (by positivity) (by gcongr; exact min_le_left _ _)
    fun q hq => ⟨?_, h q (hdT hq)⟩
  · have h2 : ∫ q in {q : ℝ × Y | 7 / 8 * f p₀.1 p₀.2 ≤ f q.1 q.2}, g q.1 q.2
        ∂(volume.prod (frameVolume (e w))) ≤ I :=
      setIntegral_mono_set (hg.continuous.continuousOn.integrableOn_compact hT)
        (.of_forall fun p => hg0 p.1 p.2) hdT.eventuallyLE
    set d := f p₀.1 p₀.2
    set x := g p₀.1 p₀.2
    have h3 : C * (ε * d / d * (4 * x)) ≤ x / 2 := by
      rw [mul_div_cancel_right₀ _ hd.ne']
      have h4 := mul_le_mul_of_nonneg_left (min_le_right ρ₀ (1 / (8 * C))) hC.le
      have h5 : C * (1 / (8 * C)) = 1 / 8 := by field_simp
      have h6 := mul_le_mul_of_nonneg_right (h4.trans_eq h5) (by positivity : 0 ≤ 4 * x)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ C * (((ε * d) ^ 4)⁻¹ + K ^ 2))
    have h5 : x ≤ 2 * C * ((((ε * d) ^ 4)⁻¹ + K ^ 2) * I + (ε * d) ^ 2 * B) := by linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ d ^ 4)
    refine h6.trans ?_
    have h7 : d ^ 4 * K ^ 2 ≤ K ^ 2 := mul_le_of_le_one_left (sq_nonneg K) (pow_le_one₀ hd.le hd1)
    have h8 : d ^ 4 * ((ε * d) ^ 4)⁻¹ = (ε ^ 4)⁻¹ := by field_simp
    have h9 : d ^ 4 * (ε * d) ^ 2 ≤ ε ^ 2 := by
      calc d ^ 4 * (ε * d) ^ 2 = ε ^ 2 * d ^ 6 := by ring
        _ ≤ ε ^ 2 := mul_le_of_le_one_right (sq_nonneg ε) (pow_le_one₀ hd.le hd1)
    calc d ^ 4 * (2 * C * ((((ε * d) ^ 4)⁻¹ + K ^ 2) * I + (ε * d) ^ 2 * B))
        = 2 * C * ((d ^ 4 * ((ε * d) ^ 4)⁻¹ + d ^ 4 * K ^ 2) * I + d ^ 4 * (ε * d) ^ 2 * B) := by
          ring
      _ ≤ 2 * C * (((ε ^ 4)⁻¹ + K ^ 2) * I + ε ^ 2 * B) := by
        rw [h8]
        gcongr
      _ ≤ _ := by
        have h10 : 0 ≤ C * ((1 + ε ^ 2 + ((ε ^ 4)⁻¹ + ε ^ 2) * K ^ 2) * I) := by positivity
        have h11 : 0 ≤ C * ((1 + (ε ^ 4)⁻¹) * B) := by positivity
        linarith
  · have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 4) (hg0 q.1 q.2)
    have h3 : f p₀.1 p₀.2 ^ 4 * (2401 / 4096 * g q.1 q.2) ≤ f p₀.1 p₀.2 ^ 4 * g p₀.1 p₀.2 := by
      linarith [h2.trans (hm' q (hdT hq))]
    linarith [le_of_mul_le_mul_left h3 (by positivity)]

end SeibergWitten.LargeField

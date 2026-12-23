/-
Solutions over an open set are thick curves in coordinates.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxMeasure
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CurrentsInBoxes
import Canon.Lemmas.SeibergWitten.LargeField.ConnectionDeriv
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBounds
import Canon.Lemmas.SeibergWitten.LargeField.ThickSolutions
import Canon.Lemmas.SeibergWitten.LargeField.WindingTime
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.SeibergWitten.LargeField.LocalThick.Basic

/-!
# Solutions over an open set are thick curves

Let a path of pairs solve the equations with the perturbation `r v - b` over an open set of the
cylinder `ℝ × Y`, for large `r`.  If its mass is bounded, then the closed two-form of the zeros of
its part `α` is a thick curve of width `1 / √r` in all coordinates.  Nothing is asked of the path
over the rest of the cylinder.

## Main results

* `SeibergWitten.LargeField.exists_isThickCurve_of_isPathOn`: **solutions are thick curves**.
* `SeibergWitten.LargeField.exists_isThickCurve_of_isBoundedPathAt`: solutions of the expected size.
* `SeibergWitten.LargeField.exists_abs_boxForm_le`: the two-form in the direction of the time.
-/

open Complex MeasureTheory Metric Set Filter Topology Manifold
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.LargeField

open EmbeddedContact VortexSurface FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {z : ℝ → MonopoleFloer.Field Y}
  {τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {V W : Set (ℂ × ℂ)}

include hdir hn hv hv1 in
/-- The integrals of the two-form of the zeros over discs in coordinates are integers. -/
theorem IsWindingForm.exists_integral_disc_eq (hτ : IsWindingForm he u v z τ)
    (hz : MonopoleFloer.IsSmoothFamily z) (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) {D : ℂ → ℂ × ℂ}
    (hD : ContDiff ℝ ∞ D) (hDW : MapsTo D (closedBall 0 1) W)
    (hDZ : ∀ w, ‖w‖ = 1 → Φ (D w) ∉ smallSet he u v z) :
    ∃ m : ℤ, ∫ z in ball 0 1, boxForm Φ τ (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m := by
  obtain ⟨g, hg, hgW, hge⟩ := exists_contDiff_eventuallyEq_id (hW.preimage hD.continuous) hDW
  obtain ⟨c, -, hc, -⟩ := hτ.exists_isDiscCount hdir hn hv hv1 hz
  have hΦD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun z => Φ (D (g z)) :=
    contMDiffOn_univ.1 (hΦ.comp (hD.comp hg).contMDiff.contMDiffOn fun z _ => hgW z)
  refine ⟨c fun z => Φ (D (g z)), ?_⟩
  rw [hc.eq_integral _ hΦD fun z hz => by
    rw [(hge z hz.le).eq_of_nhds]
    exact hDZ z hz]
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have h1 := hge z (mem_ball_zero_iff.1 hz).le
  have h2 := discDensity_comp (τ := τ) (Φ := Φ) (Ψ := D ∘ g) (z := z)
    ((hΦ.contMDiffAt (hW.mem_nhds (hgW z))).of_le (by simp))
    ((hD.comp hg).differentiable (by simp) z)
  rw [(h1.fun_comp D).fderiv_eq, Function.comp_apply, h1.eq_of_nhds] at h2
  exact h2.symm

include hdir hn hv hv1 in
/-- The integrals of the two-form of the zeros over flat discs in coordinates are integers. -/
theorem IsWindingForm.exists_integral_eq (hτ : IsWindingForm he u v z τ)
    (hz : MonopoleFloer.IsSmoothFamily z) (hW : IsOpen W)
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Φ W) {p : ℂ × ℂ} {L : ℂ →L[ℝ] ℂ × ℂ}
    (hL : ∀ z, ‖z‖ ≤ 1 → p + L z ∈ W) (hLZ : ∀ w, ‖w‖ = 1 → Φ (p + L w) ∉ smallSet he u v z) :
    ∃ m : ℤ, ∫ z in ball 0 1, boxForm Φ τ (p + L z) ![L 1, L I] = m := by
  simpa using hτ.exists_integral_disc_eq hdir hn hv hv1 hz hW hΦ (D := fun z => p + L z)
    (contDiff_const.add L.contDiff) (fun z hz => hL z (mem_closedBall_zero_iff.1 hz)) hLZ

variable (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hV : IsOpen V)
  (hΦ : IsBox (leftMul he v) V Φ J)

include hdir hn hv hv1 hb hV hΦ in
/-- **Solutions of the expected size** are thick curves near a point. -/
theorem exists_isThickCurve_ball {C : ℝ} (hJ : IsNearlyStandard J C V) {κ : ℝ} (hκ : 0 ≤ κ)
    {p₀ : ℂ × ℂ} (hp₀ : p₀ ∈ V) : ∃ ρ, 0 < ρ ∧ ∃ K, ∀ r, K ≤ r → 0 < r → ∀ z τ,
      MonopoleFloer.IsSmoothFamily z → IsWindingForm he u v z τ →
      (∀ p ∈ V, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) →
        IsThickCurve J K (1 / √r) (ball p₀ ρ) (Φ ⁻¹' smallSet he u v z) (boxForm Φ τ) := by
  obtain ⟨V', q, hV', hp', hVV, hq, hq1⟩ :=
    exists_line_section (he := he) (u := u) hdir hn hv hv1 hV hΦ.contMDiffOn hp₀
  obtain ⟨ρ, hρ, hρV⟩ := nhds_basis_closedBall.mem_iff.1 (hV'.mem_nhds hp')
  have hcl : closure (ball p₀ ρ) = closedBall p₀ ρ := closure_ball _ hρ.ne'
  have hρV' : ball p₀ ρ ⊆ V' := ball_subset_closedBall.trans hρV
  have hJ' := hJ.mono (hρV'.trans hVV)
  obtain ⟨K₁, hκK, hK₁⟩ := exists_isVortexSection_of_isBoundedPathAt hdir hn hv (U := ball p₀ ρ)
    (hcl ▸ isCompact_closedBall _ _) (hcl ▸ hρV) hV' (hΦ.mono hVV) (fun p _ => hv1 _) hq hq1 hb hκ
    hJ'
  obtain ⟨K₂, hK₂⟩ := exists_isThickCurve_of_isVortexSection (max (2 * |K₁|) C)
  refine ⟨ρ, hρ, max K₁ K₂, fun r hr hr0 z τ hz hτ h => ?_⟩
  have h1 := hK₁ r ((le_max_left _ _).trans hr) z hz fun p hp => h p (hVV (hρV' hp))
  have h2 := hK₂ J r _ _ _ ((le_max_right _ _).trans hr) isOpen_ball (hJ'.of_le (le_max_right _ _))
    (h1.of_le hr0 (le_max_left _ _))
  have hK₂0 : 0 ≤ K₂ := by
    have h3 := (norm_nonneg _).trans (h2.norm_le p₀ (mem_ball_self hρ))
    rwa [le_div_iff₀ (by positivity), zero_mul] at h3
  refine (h2.congr isOpen_ball (by positivity) (fun p hp => ?_) fun p hp => ?_).of_le
    (by positivity) (le_max_right _ _)
  · change _ ↔ ‖_‖ ^ 2 < 3 / 4
    rw [norm_lineCoordinate hn hv1 (hq1 p (hρV' hp))]
    rfl
  · exact hτ Φ q V' hV' (hΦ.contMDiffOn.mono hVV) hq hq1 p (hρV' hp)

include hdir hn hv hv1 hb hV hΦ in
/-- **Solutions of the expected size** are thick curves in coordinates. -/
theorem exists_isThickCurve_of_isBoundedPathAt {C : ℝ} (hJ : IsNearlyStandard J C V) {κ : ℝ}
    (hκ : 0 ≤ κ) (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) : ∃ K, ∀ r, K ≤ r → ∀ z τ,
      MonopoleFloer.IsSmoothFamily z → IsWindingForm he u v z τ →
      (∀ p ∈ V, IsBoundedPathAt he u v b κ r z (Φ p).1 (Φ p).2) →
        IsThickCurve J K (1 / √r) W (Φ ⁻¹' smallSet he u v z) (boxForm Φ τ) := by
  choose! ρ hρ K hK using fun p (hp : p ∈ V) =>
    exists_isThickCurve_ball (he := he) hdir hn hv hv1 hb hV hΦ hJ hκ hp
  obtain ⟨s, hs, hsW⟩ := hWc.elim_nhds_subcover (fun p => ball p (ρ p)) fun p hp =>
    ball_mem_nhds p (hρ p (hWV hp))
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric (c := fun p : s => ball p.1 (ρ p)) hWc
    (fun _ => isOpen_ball) (hsW.trans_eq (by simp [iUnion_subtype]))
  set K' := ∑ p ∈ s, |K p|
  have hK' : 0 ≤ K' := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K' + ((K' + 1) / δ) ^ 2, fun r hr z τ hz hτ hzV => ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hKr : K' * (1 / √r) < δ := by
    have h1 : (K' + 1) / δ ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
    rw [div_le_iff₀ hδ] at h1
    rw [mul_one_div, div_lt_iff₀ (Real.sqrt_pos.2 hr0)]
    linarith
  refine IsThickCurve.of_le (isThickCurve_of_forall_ball (by positivity) hKr (fun p hp => ?_)
    fun p L hL hLZ => hτ.exists_integral_eq hdir hn hv hv1 hz hV hΦ.contMDiffOn
      (fun z hz => hWV (subset_closure (hL z hz))) hLZ) (by positivity)
        (le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨i, hi⟩ := h p (subset_closure hp)
  have hi' : K i ≤ K' := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun p => |K p|) (fun _ _ => abs_nonneg _) i.2)
  exact ⟨_, hi, (hK i (hWV (hs i i.2)) r (by linarith [sq_nonneg ((K' + 1) / δ)]) hr0 z τ hz hτ
    hzV).of_le (by positivity) hi'⟩

include hdir hn hv hv1 hΦ hV in
/-- The two-form of the zeros in coordinates, in the direction of the time. -/
theorem exists_abs_boxForm_le (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) : ∃ C, 0 ≤ C ∧
    ∀ z τ, MonopoleFloer.IsSmoothFamily z → IsWindingForm he u v z τ → ∀ p ∈ W, ∀ x y,
      boxDeriv Φ p x = (1, 0) → |boxForm Φ τ p ![x, y]| ≤
        C * (gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) (Φ p).1 (Φ p).2 *
          ‖deriv (fun s => (z s).2 (Φ p).2) (Φ p).1‖ +
            ‖imQ fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1‖) * ‖y‖ := by
  obtain ⟨c, hc, h1⟩ := exists_norm_boxComponent_le (he := he) hWc hWV hV hΦ.contMDiffOn
  refine ⟨18 * c, by positivity, fun z τ hz hτ p hp x y hx => ?_⟩
  let f (k : Fin 3) : ℝ × EuclideanSpace ℝ (Fin 3) := (0, e k (Φ p).2)
  have h2 : boxDeriv Φ p y = (boxDeriv Φ p y).1 • ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 3)) +
      ∑ k, boxComponent he Φ p (some k) y • f k := by
    have h3 := (he.toBasisAt (mem_univ (Φ p).2)).sum_equivFun (boxDeriv Φ p y).2
    simp only [IsLocalFrameOn.toBasisAt_coe] at h3
    refine Prod.ext ?_ ?_
    · simp [f, Prod.fst_sum]
    · simp only [f, Prod.snd_add, Prod.smul_mk, smul_zero, Prod.snd_sum, zero_add]
      exact h3.symm
  set G := gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) (Φ p).1 (Φ p).2
  set A := ‖imQ fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1‖
  set N := ‖deriv (fun s => (z s).2 (Φ p).2) (Φ p).1‖
  let T := (τ (Φ p)).toMultilinearMap.toLinearMap ![(1, 0), 0] 1
  have hT (w : ℝ × EuclideanSpace ℝ (Fin 3)) : τ (Φ p) ![(1, 0), w] = T w :=
    congrArg (τ (Φ p)) (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))
  have hT0 : T (1, 0) = 0 := by
    rw [← hT]
    exact (τ (Φ p)).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by simp)
  have h3 (k : Fin 3) : |T (f k)| ≤ 6 * (N * G) + A := by
    rw [← hT]
    refine (hτ.abs_apply_time_le hdir hn hv hv1 hz (Φ p).1 (Φ p).2 k).trans
      (add_le_add_right ?_ _)
    exact abs_apply_le_norm_imQ (fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1) k
  rw [boxForm, comp_apply_pair, hx, hT, h2, map_add, map_smul, hT0, smul_zero, zero_add, map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
    (c * ‖y‖ * (6 * (N * G) + A)) fun k _ => ?_).trans ?_)
  · rw [map_smul, smul_eq_mul, abs_mul]
    exact mul_le_mul ((boxComponent he Φ p (some k)).le_of_opNorm_le (h1 p (subset_closure hp) _) y)
      (h3 k) (abs_nonneg _) (by positivity)
  · have hA : 0 ≤ 15 * (c * ‖y‖ * A) := by positivity
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith

include hdir hv hΦ hV in
/-- `exists_integral_norm_boxForm_le` in every universe. -/
private theorem exists_integral_norm_boxForm_le' [MeasurableSpace Y] [BorelSpace Y] (hW : IsOpen W)
    (hWc : IsCompact (closure W)) (hWV : closure W ⊆ V) {S : ℝ} (hS : 0 ≤ S) {U : Set Y}
    (hU : IsOpen U) (hΦU : MapsTo Φ V (Ioo (-S) S ×ˢ U)) (K : ℝ) : ∃ C, 0 ≤ C ∧ ∀ r, 0 < r → ∀ z τ,
      MonopoleFloer.IsSmoothFamily z → (∀ p ∈ W, ‖boxForm Φ τ p‖ ≤ K * r) →
      (∀ p ∈ W, Φ p ∉ smallSet he u v z → boxForm Φ τ p = 0) →
        ∫ p in W, ‖boxForm Φ τ p‖ ≤ C * mass he u v r z S U := by
  have := isFiniteMeasure_frameVolume he
  have hWV' := subset_closure.trans hWV
  have hd : ContinuousOn (fun p => |(boxMatrix he Φ p).det|) (closure W) :=
    ((continuousOn_det_boxMatrix he hV hΦ.contMDiffOn).mono hWV).abs
  obtain ⟨c, hc, h1⟩ := hWc.exists_forall_le' hd (a := 0) fun p hp =>
    abs_pos.2 (isUnit_det_boxMatrix he (hΦ.injective_boxDeriv p (hWV hp))).ne_zero
  refine ⟨4 * |K| / c, by positivity, fun r hr z τ hz hK h0 => ?_⟩
  let g (x : ℝ × Y) : ℝ := r * |1 - ‖alphaPath he u v z x.1 x.2‖ ^ 2|
  have hg : Continuous g := continuous_const.mul (continuous_const.sub (ContMDiff.continuous
    (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath hdir hv hz)))).abs
  have hg0 (x) : 0 ≤ g x := by positivity
  have hs : MeasurableSet (Ioo (-S) S ×ˢ U) := measurableSet_Ioo.prod hU.measurableSet
  have h2 : IntegrableOn g (Ioo (-S) S ×ˢ U) ((volume : Measure ℝ).prod (frameVolume e)) :=
    (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioo_subset_Icc_self (subset_univ _))
  have h3 : mass he u v r z S U =
      ∫ x in Ioo (-S) S ×ˢ U, g x ∂((volume : Measure ℝ).prod (frameVolume e)) := by
    rw [setIntegral_prod g h2, mass, intervalIntegral.integral_of_le (by linarith),
      integral_Ioc_eq_integral_Ioo]
  have h4 := setIntegral_image_eq (g := g) he hV hΦ.contMDiffOn hW.measurableSet hWV'
    (hΦ.injOn.mono hWV') (fun p hp => hΦ.injective_boxDeriv p (hWV' hp)) hg.aestronglyMeasurable
  have h5 : ∫ x in Φ '' W, g x ∂((volume : Measure ℝ).prod (frameVolume e)) ≤
      mass he u v r z S U := by
    rw [h3]
    exact setIntegral_mono_set h2 (ae_of_all _ hg0)
      (image_subset_iff.2 fun p hp => hΦU (hWV' hp)).eventuallyLE
  have h6 : IntegrableOn (fun p => 4 * |K| / c * (|(boxMatrix he Φ p).det| * g (Φ p))) W :=
    ((continuousOn_const.mul (hd.mul (hg.comp_continuousOn (hΦ.contMDiffOn.continuousOn.mono
      hWV)))).integrableOn_compact hWc).mono_set subset_closure
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) h6
    (ae_restrict_of_forall_mem hW.measurableSet fun p hp => ?_)).trans ?_
  · by_cases hp0 : Φ p ∈ smallSet he u v z
    · have h7 : ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2 < 3 / 4 := hp0
      have h8 : r / 4 ≤ g (Φ p) := by
        have h9 := le_abs_self (1 - ‖alphaPath he u v z (Φ p).1 (Φ p).2‖ ^ 2)
        change r / 4 ≤ r * _
        nlinarith
      calc _ ≤ |K| * r := (hK p hp).trans (by gcongr; exact le_abs_self K)
        _ = 4 * |K| / c * (c * (r / 4)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul (h1 p (subset_closure hp)) h8
          (by positivity) (abs_nonneg _)) (by positivity)
    · simp only [h0 p hp hp0, norm_zero]
      have := hg0 (Φ p)
      positivity
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h4.symm.trans_le h5) (by positivity)

include hdir hn hv hv1 hb in
/-- **Solutions over an open set** are thick curves near each point, if the mass is bounded. Their
two-form is small in the direction of the time, if the derivative in the time is small. -/
theorem exists_isThickCurve_of_isPathOn [MeasurableSpace Y] [BorelSpace Y] {U : Set Y}
    (hU : IsOpen U) (hV : IsOpen V) (hΦ : IsBox (leftMul he v) V Φ J)
    (hΦU : MapsTo Φ V (Ioo (-1) 1 ×ˢ U)) (hW : IsOpen W) (hWc : IsCompact (closure W))
    (hWV : closure W ⊆ V) (D : ℝ) (hJ : IsNearlyStandard J D V) : ∃ C, 0 < C ∧ ∀ r, C ≤ r →
      ∀ z τ, IsPathOn he u v b r D 1 U z → IsWindingForm he u v z τ → mass he u v r z 1 U ≤ D →
        IsThickCurve J C (1 / √r) W (Φ ⁻¹' smallSet he u v z) (boxForm Φ τ) ∧
        ∫ p in W, ‖boxForm Φ τ p‖ ≤ C ∧
        ∀ p ∈ W, ∀ x y, boxDeriv Φ p x = (1, 0) → |boxForm Φ τ p ![x, y]| ≤
          C * (√r * ‖deriv (fun s => (z s).2 (Φ p).2) (Φ p).1‖ +
            ‖imQ fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1‖) * ‖y‖ := by
  obtain ⟨V₁, hV₁, hWV₁, hV₁V, hV₁c⟩ := exists_open_between_and_isCompact_closure hWc hV hWV
  have hΦc := hΦ.contMDiffOn.continuousOn.mono hV₁V
  obtain ⟨S, hS, hS1⟩ := hV₁c.exists_forall_le' hΦc.fst.abs.neg (a := -1) fun p hp =>
    neg_lt_neg (abs_lt.2 (hΦU (hV₁V hp)).1)
  obtain ⟨κ, hκ, h1⟩ := exists_isBoundedPathAt_of_isPathOn (W := ℝ) (M := {0}) (he := fun _ => he)
    (u := fun _ => u) (v := fun _ => v) (b := fun _ => b) (isFrameFamily_const he) (fun _ => hdir)
    (fun _ => hn) isCompact_singleton (isSmoothFunctionFamily_const hv) (fun _ => hv1)
    (isSmoothFunctionFamily_const hb) hU (hV₁c.image_of_continuousOn hΦc.snd)
    (image_subset_iff.2 fun p hp => (hΦU (hV₁V hp)).2) D (neg_lt.1 hS)
  obtain ⟨K, hK⟩ := exists_isThickCurve_of_isBoundedPathAt (he := he) hdir hn hv hv1 hb hV₁
    (hΦ.mono (subset_closure.trans hV₁V)) (hJ.mono (subset_closure.trans hV₁V)) hκ.le hWc hWV₁
  obtain ⟨C₁, hC₁, h2⟩ := exists_integral_norm_boxForm_le' (he := he) (u := u) hdir hv hV hΦ hW hWc
    hWV zero_le_one hU hΦU K
  obtain ⟨C₂, hC₂, h3⟩ := exists_abs_boxForm_le (he := he) (u := u) hdir hn hv hv1 hV hΦ hWc hWV
  refine ⟨κ + |K| + C₁ * |D| + C₂ * (κ + 1), by positivity, fun r hr z τ hz hτ hm => ?_⟩
  have a1 : 0 ≤ C₁ * |D| := by positivity
  have a2 : 0 ≤ C₂ * (κ + 1) := by positivity
  have a3 := le_abs_self K
  have a4 := abs_nonneg K
  have hr0 : 0 < r := by linarith
  rcases W.eq_empty_or_nonempty with rfl | ⟨p₁, hp₁⟩
  · exact ⟨isThickCurve_of_forall_ball (by positivity) (lt_add_one _) (fun p hp => hp.elim)
      fun p L hL _ => (hL 0 (by simp)).elim, by simp; positivity, fun p hp => hp.elim⟩
  have hp₁U := hΦU (hWV (subset_closure hp₁))
  have hzs := (hz.isPathAt _ (abs_lt.2 hp₁U.1) _ hp₁U.2).smooth
  have h4 (p : ℂ × ℂ) (hp : p ∈ V₁) := h1 0 rfl r (by linarith) z hz hm (Φ p).1
    (le_neg.1 (hS1 p (subset_closure hp))) (Φ p).2 ⟨p, subset_closure hp, rfl⟩
  have hT := hK r (by linarith) z τ hzs hτ h4
  refine ⟨hT.of_le (by positivity) (by linarith), ?_, fun p hp x y hx =>
    (h3 z τ hzs hτ p hp x y hx).trans ?_⟩
  · refine (h2 r hr0 z τ hzs (fun p hp => (hT.norm_le p hp).trans_eq ?_)
      fun p hp => hT.eq_zero p hp).trans ?_
    · rw [div_pow, one_pow, Real.sq_sqrt hr0.le, div_div_eq_mul_div, div_one]
    · have h5 := mul_le_mul_of_nonneg_left (hm.trans (le_abs_self D)) hC₁
      linarith
  · have h5 := (h4 p (hWV₁ (subset_closure hp))).gradientNorm_alphaPath_le
    set G := gradientNorm he u (fun t => (z t).1) (alphaPath he u v z) (Φ p).1 (Φ p).2
    set N := ‖deriv (fun s => (z s).2 (Φ p).2) (Φ p).1‖
    set A := ‖imQ fun k => deriv (fun s => (z s).1 (Φ p).2 k) (Φ p).1‖
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg y)
    calc C₂ * (G * N + A) ≤ C₂ * (κ * √r * N + A) := by gcongr
      _ ≤ C₂ * (κ + 1) * (√r * N + A) := by
        have : 0 ≤ C₂ * (√r * N + κ * A) := by positivity
        linarith
      _ ≤ _ := by
        gcongr
        linarith

end SeibergWitten.LargeField

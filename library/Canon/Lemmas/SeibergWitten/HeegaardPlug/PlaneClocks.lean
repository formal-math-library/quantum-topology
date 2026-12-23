/-
Two clocks for the planes outside a plug.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageFamily
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlaneCoordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Rotations
import Canon.Lemmas.SeibergWitten.MovingPath.ClockDensity

/-!
# Clocks for the planes outside a plug

The planes outside a plug form a family with one complex parameter, the complex time. Two clocks
with small supports measure it. They are given by functions that are products in the coordinates of
the planes, and their products with normal fields along a plane are integrals over the plane.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_clocks`: clocks that measure the complex time.
* `SeibergWitten.HeegaardPlug.PlugField.curveIntegral_clockNormal`: their normal fields.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.DiscSurface SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real RealInnerProductSpace

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The determinant of the derivatives of two functions on the plane. -/
private def bracket (f g : ℂ → ℝ) (w : ℂ) : ℝ :=
  fderiv ℝ f w 1 * fderiv ℝ g w I - fderiv ℝ f w I * fderiv ℝ g w 1

private theorem contDiff_bracket {f g : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (bracket f g) := by
  have h1 {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℂ) : ContDiff ℝ ∞ fun w => fderiv ℝ f w a :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact ((h1 hf 1).mul (h1 hg I)).sub ((h1 hf I).mul (h1 hg 1))

private theorem bracket_eq_zero {f g : ℂ → ℝ} {w : ℂ} (hw : w ∉ tsupport f) :
    bracket f g w = 0 := by
  have h1 : fderiv ℝ f w = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.1 hw).fderiv_eq]
    exact fderiv_const_apply _
  simp [bracket, h1]

/-- The quotient of a function with small support and a function that has no zeros there. -/
private theorem isPlaneTest_div {N : Set ℂ} {f p : ℂ → ℝ} (hf : IsPlaneTest N f)
    (hp : ContDiff ℝ ∞ p) (h : ∀ w ∈ tsupport f, p w ≠ 0) : IsPlaneTest N fun w => f w / p w := by
  simp only [div_eq_mul_inv]
  refine ⟨contDiff_iff_contDiffAt.2 fun w => ?_, hf.hasCompactSupport.mul_right,
    (tsupport_mul_subset_left).trans hf.tsupport_subset⟩
  by_cases hw : w ∈ tsupport f
  · exact hf.contDiff.contDiffAt.mul (hp.contDiffAt.inv (h w hw))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hw] with x hx
    simp [hx]

/-- Three functions on the plane: `β` and `β'` with small supports and a linear function `ψ`. -/
private theorem exists_bracket {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h) {w₀ : ℂ}
    (hw₀ : fderiv ℝ h w₀ ≠ 0) {N : Set ℂ} (hN : N ∈ 𝓝 w₀) :
    ∃ (β β' : ℂ → ℝ) (ψ : ℂ →L[ℝ] ℝ), IsPlaneTest N β ∧ IsPlaneTest N β' ∧
      (∀ w, 0 ≤ β w * bracket h ψ w) ∧ ∫ w, β w * bracket h ψ w = 1 ∧
      (∀ w, β' w * bracket h ψ w = (h w₀ - h w) * bracket β ψ w) ∧
      ∫ w, (h w₀ - h w) * bracket β ψ w = 1 := by
  let ψ : ℂ →L[ℝ] ℝ := -(fderiv ℝ h w₀).comp (I • .id ℝ ℂ)
  have hψ (w : ℂ) : fderiv ℝ ψ w = ψ := ψ.fderiv
  have hψ1 : ψ 1 = -fderiv ℝ h w₀ I := by simp [ψ]
  have hψI : ψ I = fderiv ℝ h w₀ 1 := by simp [ψ]
  have hb := contDiff_bracket hh ψ.contDiff
  have h1 : 0 < bracket h ψ w₀ := by
    have h2 : bracket h ψ w₀ = fderiv ℝ h w₀ 1 ^ 2 + fderiv ℝ h w₀ I ^ 2 := by
      rw [bracket, hψ, hψ1, hψI]
      ring
    rw [h2]
    by_contra! h3
    refine hw₀ (ContinuousLinearMap.ext fun a => ?_)
    have h4 : fderiv ℝ h w₀ 1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ h w₀ I)]
    have h5 : fderiv ℝ h w₀ I = 0 := by nlinarith [sq_nonneg (fderiv ℝ h w₀ 1)]
    have h6 : a = a.re • (1 : ℂ) + a.im • I := by
      simp
    rw [h6, map_add, map_smul, map_smul, h4, h5]
    simp
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (inter_mem hN (hb.continuous.continuousAt.eventually_const_lt h1))
  let f : ContDiffBump w₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hf0 (w : ℂ) : 0 ≤ f w * bracket h ψ w := by
    by_cases hw : w ∈ closedBall w₀ r
    · exact mul_nonneg f.nonneg (hrN hw).2.le
    · rw [f.zero_of_le_dist (not_le.1 hw).le, zero_mul]
  have hfc : HasCompactSupport fun w => f w * bracket h ψ w := f.hasCompactSupport.mul_right
  have hfi : Integrable fun w => f w * bracket h ψ w :=
    (f.continuous.mul hb.continuous).integrable_of_hasCompactSupport hfc
  have hf1 : 0 < ∫ w, f w * bracket h ψ w := by
    refine (integral_pos_iff_support_of_nonneg hf0 hfi).2 ?_
    refine (isOpen_ball.measure_pos volume ⟨w₀, mem_ball_self (half_pos hr)⟩).trans_le
      (measure_mono fun w hw => ?_)
    have h3 : f w = 1 := f.one_of_mem_closedBall (ball_subset_closedBall hw)
    rw [Function.mem_support, h3, one_mul]
    exact (hrN (ball_subset_closedBall (ball_subset_ball (by linarith) hw))).2.ne'
  obtain ⟨k, hk, hk1⟩ : ∃ k > 0, k * ∫ w, f w * bracket h ψ w = 1 :=
    ⟨_, inv_pos.2 hf1, inv_mul_cancel₀ hf1.ne'⟩
  have hβ : ContDiff ℝ ∞ fun w => k * f w := contDiff_const.mul f.contDiff
  have hβc : HasCompactSupport fun w => k * f w := f.hasCompactSupport.mul_left
  have h2 : ∫ w, k * f w * bracket h ψ w = 1 := by
    simp only [mul_assoc]
    rw [integral_const_mul, hk1]
  have hβr : tsupport (fun w => k * f w) ⊆ N ∩ {w | 0 < bracket h ψ w} := by
    refine (closure_minimal (Function.support_subset_iff'.2 fun w hw => ?_)
      isClosed_closedBall).trans hrN
    rw [f.zero_of_le_dist (not_le.1 hw).le, mul_zero]
  obtain ⟨b, hb'⟩ : ∃ b, b = fun w => (h w₀ - h w) * bracket (fun w => k * f w) ψ w := ⟨_, rfl⟩
  have hbt : tsupport b ⊆ tsupport fun w => k * f w :=
    closure_minimal (fun w hw => by_contra fun h3 => hw ((congrFun hb' w).trans
      (mul_eq_zero_of_right _ (bracket_eq_zero h3)))) (isClosed_tsupport _)
  have hbN : IsPlaneTest N b := ⟨hb' ▸ (contDiff_const.sub hh).mul (contDiff_bracket hβ ψ.contDiff),
    hβc.of_isClosed_subset (isClosed_tsupport _) hbt, hbt.trans (hβr.trans inter_subset_left)⟩
  refine ⟨fun w => k * f w, fun w => b w / bracket h ψ w, ψ, ⟨hβ, hβc,
    hβr.trans inter_subset_left⟩, isPlaneTest_div hbN hb fun w hw => (hβr (hbt hw)).2.ne',
    fun w => ?_, h2, fun w => ?_, ?_⟩
  · rw [mul_assoc]
    exact mul_nonneg hk.le (hf0 w)
  · refine Eq.trans ?_ (congrFun hb' w)
    by_cases hw : w ∈ tsupport b
    · exact div_mul_cancel₀ _ (hβr (hbt hw)).2.ne'
    · simp [image_eq_zero_of_notMem_tsupport hw]
  obtain ⟨a, ha⟩ : ∃ a, a = h w₀ := ⟨_, rfl⟩
  rw [← ha]
  have hd (v : ℂ) : Continuous fun w => fderiv ℝ (fun w => k * f w) w v :=
    (hβ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdh (v : ℂ) : Continuous fun w => fderiv ℝ h w v :=
    (hh.continuous_fderiv (by simp)).clm_apply continuous_const
  have hac : Continuous fun w => a - h w := continuous_const.sub hh.continuous
  have hfd (w v : ℂ) : fderiv ℝ (fun w => a - h w) w v = -fderiv ℝ h w v := by
    rw [fderiv_const_sub]
    rfl
  have h3 (v : ℂ) : Integrable fun w => (a - h w) * fderiv ℝ (fun w => k * f w) w v :=
    (hac.mul (hd v)).integrable_of_hasCompactSupport (hβc.fderiv_apply (𝕜 := ℝ) v).mul_left
  have h4 (v : ℂ) : Integrable fun w => fderiv ℝ h w v * (k * f w) :=
    ((hdh v).mul hβ.continuous).integrable_of_hasCompactSupport hβc.mul_left
  have h5 (v : ℂ) : ∫ w, (a - h w) * fderiv ℝ (fun w => k * f w) w v =
      ∫ w, fderiv ℝ h w v * (k * f w) := by
    rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun w => a - h w)
      ((h4 v).neg.congr (.of_forall fun w => by simp [hfd])) (h3 v)
        ((hac.mul hβ.continuous).integrable_of_hasCompactSupport hβc.mul_left)
        (fun w _ => (hh.differentiable (by simp) w).const_sub a)
        fun w _ => hβ.differentiable (by simp) w, ← integral_neg]
    simp only [hfd, neg_mul, neg_neg]
  have h6 (w : ℂ) : (a - h w) * bracket (fun w => k * f w) ψ w =
      (a - h w) * fderiv ℝ (fun w => k * f w) w 1 * ψ I -
        (a - h w) * fderiv ℝ (fun w => k * f w) w I * ψ 1 := by
    rw [bracket, hψ]
    ring
  simp only [h6]
  rw [integral_sub ((h3 1).mul_const _) ((h3 I).mul_const _), integral_mul_const,
    integral_mul_const, h5, h5, ← integral_mul_const, ← integral_mul_const,
    ← integral_sub ((h4 1).mul_const _) ((h4 I).mul_const _), ← h2]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [bracket, hψ]
  ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)
  {σ₀ : ℂ}

/-- Functions near a point outside the plug that are products in the coordinates. -/
private theorem PlugField.exists_products [T2Space M] {β : Fin 3 → ℂ → ℝ}
    (hβ : ∀ i, ContDiff ℝ ∞ (β i)) {γ : Fin 3 → ℝ → ℝ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) {w₀ : ℂ}
    {s₀ ρ : ℝ} (hρ : 0 < ρ) (hs : closedBall (w₀, s₀) (3 * ρ) ⊆ F.back.source)
    (hβρ : ∀ i w, ρ < dist w w₀ → β i w = 0) (hγρ : ∀ i s, ρ < dist s s₀ → γ i s = 0)
    (ψ : ℂ →L[ℝ] ℝ) :
    ∃ (G : Fin 3 → M → ℝ) (k : M → ℝ), (∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (G i) ∧
        tsupport (G i) ⊆ F.back '' closedBall (w₀, s₀) ρ ∧
        ∀ q ∈ F.back.source, G i (F.back q) = β i q.1 * γ i q.2) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧ ∀ q ∈ closedBall (w₀, s₀) (2 * ρ), k (F.back q) = ψ q.1 := by
  have hb (r : ℝ) : IsCompact (closedBall (w₀, s₀) r) := isCompact_closedBall _ _
  have h1 (i : Fin 3) : ∃ G : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G ∧
      tsupport G ⊆ F.back '' closedBall (w₀, s₀) ρ ∧
        ∀ q ∈ F.back.source, G (F.back q) = β i q.1 * γ i q.2 := by
    have h2 : closedBall (w₀, s₀) ρ ⊆ F.back.source :=
      (closedBall_subset_closedBall (by linarith)).trans hs
    obtain ⟨G, hG, hG1, hG0⟩ := F.isSmoothChart_back.exists_contMDiff
      (g := fun q : ℂ × ℝ => β i q.1 * γ i q.2)
      (((hβ i).contMDiff.comp contMDiff_fst).mul
        ((hγ i).contMDiff.comp contMDiff_snd)).contMDiffOn
      (hb ρ) h2 fun q hq => by
        have h3 := hq.2
        rw [mem_closedBall, Prod.dist_eq, max_le_iff, not_and_or, not_le, not_le] at h3
        exact h3.elim (fun h => mul_eq_zero_of_left (hβρ i _ h) _)
          fun h => mul_eq_zero_of_right _ (hγρ i _ h)
    exact ⟨G, hG, closure_minimal (fun x hx => by_contra fun h => hx (hG0 x h))
      ((hb ρ).image_of_continuousOn (F.back.continuousOn.mono h2)).isClosed, hG1⟩
  choose G hG using h1
  let f : ContDiffBump (w₀, s₀) := ⟨2 * ρ, 3 * ρ, by linarith, by linarith⟩
  obtain ⟨k, hk, hk1, -⟩ := F.isSmoothChart_back.exists_contMDiff
    (g := fun q : ℂ × ℝ => f q * ψ q.1) (by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (f.contDiff.mul (ψ.contDiff.comp contDiff_fst)).contMDiff.contMDiffOn)
    (hb (3 * ρ)) hs fun q hq => by
      rw [f.zero_of_le_dist (not_le.1 hq.2).le, zero_mul]
  refine ⟨G, k, hG, hk, fun q hq => ?_⟩
  rw [hk1 q (hs (closedBall_subset_closedBall (by linarith) hq)), f.one_of_mem_closedBall hq,
    one_mul]

variable (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (hT : 6 < T)
include hσ₀ hT

/-- The density of a clock whose functions are products in the coordinates. -/
private theorem PlugField.clockDensity_planeMap {β : ℂ → ℝ} (hβ : ContDiff ℝ ∞ β) {γ : ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ γ) {ψ : ℂ →L[ℝ] ℝ} {G k : M → ℝ} {z : ℂ}
    (hG : ∀ q ∈ F.back.source, G (F.back q) = β q.1 * γ q.2)
    (hk : z ∈ tsupport β → ∀ᶠ q in 𝓝 (z, σ₀.im), k (F.back q) = ψ q.1) (w : ℝ → ℝ) :
    clockDensity (F.planeMap σ₀) w G k z = (w (σ₀.re - F.backHeight z) : ℂ) *
      (γ σ₀.im * bracket β ψ z + deriv γ σ₀.im * (β z * bracket F.backHeight ψ z) * I) := by
  have hz : (z, σ₀.im) ∈ F.back.source := (F.mem_back_source_of_mem hσ₀ hT z).1
  have hc : Tendsto (fun x : ℂ × ℂ => (x.1, (σ₀ + x.2).im)) (𝓝 (z, 0)) (𝓝 (z, σ₀.im)) := by
    have h1 : ContinuousAt (fun x : ℂ × ℂ => (x.1, (σ₀ + x.2).im)) (z, 0) := by fun_prop
    simpa [ContinuousAt] using h1
  have h1 : HasFDerivAt (fun x => (F.planeMap σ₀ x).1)
      (reCLM.comp (.snd ℝ ℂ ℂ) - (fderiv ℝ F.backHeight z).comp (.fst ℝ ℂ ℂ)) (z, 0) := by
    simp only [F.planeMap_eq]
    have h2 := ((F.contDiff_backHeight hT).differentiable (by simp) z).hasFDerivAt
    exact (((reCLM.hasFDerivAt (x := σ₀ + 0)).comp ((z, 0) : ℂ × ℂ)
      (hasFDerivAt_snd.const_add σ₀))).sub (h2.comp ((z, 0) : ℂ × ℂ) hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun x => G (F.planeMap σ₀ x).2) (γ σ₀.im • (fderiv ℝ β z).comp
      (.fst ℝ ℂ ℂ) + (deriv γ σ₀.im * β z) • imCLM.comp (.snd ℝ ℂ ℂ)) (z, 0) := by
    have h3 : HasFDerivAt (fun x : ℂ × ℂ => β x.1 * γ (σ₀ + x.2).im) (β z • (deriv γ σ₀.im •
        imCLM.comp (.snd ℝ ℂ ℂ)) + γ σ₀.im • (fderiv ℝ β z).comp (.fst ℝ ℂ ℂ)) (z, 0) := by
      have e1 : HasFDerivAt (fun x : ℂ × ℂ => β x.1) ((fderiv ℝ β z).comp (.fst ℝ ℂ ℂ)) (z, 0) :=
        (hβ.differentiable (by simp) z).hasFDerivAt.comp ((z, 0) : ℂ × ℂ) hasFDerivAt_fst
      have e2 : HasFDerivAt (fun x : ℂ × ℂ => (σ₀ + x.2).im) (imCLM.comp (.snd ℝ ℂ ℂ)) (z, 0) :=
        (imCLM.hasFDerivAt (x := σ₀ + 0)).comp ((z, 0) : ℂ × ℂ) (hasFDerivAt_snd.const_add σ₀)
      have e3 : HasDerivAt γ (deriv γ σ₀.im) (σ₀ + ((z, (0 : ℂ)) : ℂ × ℂ).2).im := by
        simpa using (hγ.differentiable (by simp) σ₀.im).hasDerivAt
      refine (e1.mul (HasDerivAt.comp_hasFDerivAt (f := fun x : ℂ × ℂ => (σ₀ + x.2).im) _ e3
        e2)).congr_fderiv ?_
      simp
    refine (h3.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · filter_upwards [hc.eventually (F.back.open_source.mem_nhds hz)] with x hx
      rw [F.planeMap_eq]
      exact hG _ hx
    · rw [smul_smul, mul_comm (β z), add_comm]
  have h3 (hz : z ∈ tsupport β) : fderiv ℝ (fun x => k (F.planeMap σ₀ x).2) (z, 0) =
      ψ.comp (.fst ℝ ℂ ℂ) := by
    have h4 : (fun x => k (F.planeMap σ₀ x).2) =ᶠ[𝓝 (z, 0)] fun x => ψ x.1 := by
      filter_upwards [hc.eventually (hk hz)] with x hx
      rw [F.planeMap_eq]
      exact hx
    rw [h4.fderiv_eq]
    exact (ψ.hasFDerivAt.comp ((z, 0) : ℂ × ℂ) hasFDerivAt_fst).fderiv
  have h4 (c : ℂ) : clockDeterminant (F.planeMap σ₀) G k z c = c.re * (γ σ₀.im * bracket β ψ z) +
      c.im * (deriv γ σ₀.im * (β z * bracket F.backHeight ψ z)) := by
    by_cases hz : z ∈ tsupport β
    · simp only [clockDeterminant, h1.fderiv, h2.fderiv, h3 hz, Matrix.det_fin_three, bracket,
        ψ.fderiv]
      simp
      ring
    · have h5 : fderiv ℝ β z = 0 := by
        rw [(notMem_tsupport_iff_eventuallyEq.1 hz).fderiv_eq]
        exact fderiv_const_apply _
      have h6 : β z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [clockDeterminant, h2.fderiv, Matrix.det_fin_three, bracket, h5, h6]
  rw [clockDensity, h4, h4]
  apply Complex.ext <;> simp [F.planeMap_eq]

/-- The integral of the two-form of such a clock over a plane. -/
private theorem PlugField.planeIntegral_eq {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {β : ℂ → ℝ} {γ : ℝ → ℝ}
    {ψ : ℂ →L[ℝ] ℝ} {G k : M → ℝ} (hkM : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hG : ∀ q ∈ F.back.source, G (F.back q) = β q.1 * γ q.2)
    (hk : ∀ z, β z * γ σ₀.im ≠ 0 → ∀ᶠ q in 𝓝 (z, σ₀.im), k (F.back q) = ψ q.1) (w : ℝ → ℝ) :
    F.planeIntegral he (fun t y => w t • gradientForm e G k y, 0) σ₀ =
      -∫ z, w (σ₀.re - F.backHeight z) * γ σ₀.im * (β z * bracket F.backHeight ψ z) := by
  have hN0 (z : ℂ) : (z, (0 : ℂ)) ∈
      {x : ℂ × ℂ | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} := by
    change (z, (σ₀ + 0).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ
    rw [add_zero]
    exact F.mem_back_source_of_mem hσ₀ hT z
  have hN := F.isComplexChart_planeMap (σ₀ := σ₀)
  have hΦ (z : ℂ) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun w => F.backMap (2 + I * σ₀, w)) z := by
    simp only [← F.planeMap_zero]
    exact ((hN.contMDiffOn.contMDiffAt (hN.isOpen.mem_nhds (hN0 z))).mdifferentiableAt
      (by simp)).comp z (f := fun w => (w, (0 : ℂ)))
        (differentiableAt_id.prodMk (differentiableAt_const (0 : ℂ))).mdifferentiableAt
  rw [planeIntegral, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  refine (PathForm.apply_gradientForm hkM he w (hΦ z) 1 I).trans ?_
  have hz : (z, σ₀.im) ∈ F.back.source := (F.mem_back_source_of_mem hσ₀ hT z).1
  have h1 : fderiv ℝ (fun w => (F.backMap (2 + I * σ₀, w)).1) z = -fderiv ℝ F.backHeight z := by
    simp only [F.backMap_eq]
    exact fderiv_const_sub _
  have h2 : G (F.backMap (2 + I * σ₀, z)).2 = β z * γ σ₀.im := by
    rw [F.backMap_eq]
    exact hG _ hz
  have h3 : (F.backMap (2 + I * σ₀, z)).1 = σ₀.re - F.backHeight z := by rw [F.backMap_eq]
  rw [h1, h2, h3]
  beta_reduce
  by_cases h0 : β z * γ σ₀.im = 0
  · have h4 : w (σ₀.re - F.backHeight z) * γ σ₀.im * (β z * bracket F.backHeight ψ z) =
        w (σ₀.re - F.backHeight z) * (β z * γ σ₀.im) * bracket F.backHeight ψ z := by ring
    rw [h4, h0]
    ring
  have h4 : fderiv ℝ (fun w => k (F.backMap (2 + I * σ₀, w)).2) z = ψ := by
    have h5 : (fun w => k (F.backMap (2 + I * σ₀, w)).2) =ᶠ[𝓝 z] ψ := by
      have h6 : ContinuousAt (fun w : ℂ => (w, σ₀.im)) z := by fun_prop
      filter_upwards [h6.eventually (hk z h0)] with w hw
      rw [F.backMap_eq]
      exact hw
    rw [h5.fderiv_eq, ψ.fderiv]
  rw [h4, bracket, ψ.fderiv]
  simp
  ring

/-- **The product of a clock with a normal field** along a plane outside the plug. -/
theorem PlugField.curveIntegral_clockNormal [T2Space M] [CompactSpace M] [MeasurableSpace M]
    [BorelSpace M] {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℝ × M)}
    {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) {G k : M → ℝ} (hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) {O : Set (ℝ × M)} (hO : IsOpen O)
    (hwO : tsupport w ×ˢ tsupport G ⊆ O) (hσO : ∀ p ∈ O, σ p.1 p.2 = 0 → p ∈ F.plane σ₀)
    (h0 : ∀ p ∈ F.plane σ₀ ∩ O, p ∈ interior Ω ∧ σ p.1 p.2 = 0 ∧
      ∀ᶠ x in 𝓝 p, v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2)
    (hf : HasCompactSupport (clockDensity (F.planeMap σ₀) w G k)) {η : ℝ → M → ℍ[ℝ]}
    (hη : Continuous fun p : ℝ × M => η p.1 p.2) {h : ℂ → ℂ}
    (hηh : ∀ z ∈ tsupport (clockDensity (F.planeMap σ₀) w G k),
      let p := F.backMap (2 + I * σ₀, z)
      η p.1 p.2 = derivMap e σ p ((h z).re + (h z).im • imQ (F.field p.2))) :
    curveIntegral e σ foot
        (fun t y => ⟪clockNormal he u v σ w (gradientForm e G k) t y, η t y⟫) =
      ∫ z, ⟪clockDensity (F.planeMap σ₀) w G k z, h z⟫ := by
  have hΦ := F.isBox_planeMap (σ₀ := σ₀)
  have hN := F.isComplexChart_planeMap (σ₀ := σ₀)
  set N : Set (ℂ × ℂ) := {x | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ}
  have hN0 (z : ℂ) : (z, 0) ∈ N := by
    change (z, (σ₀ + 0).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ
    rw [add_zero]
    exact F.mem_back_source_of_mem hσ₀ hT z
  have hpl (z : ℂ) : F.planeMap σ₀ (z, 0) ∈ F.plane σ₀ := by
    rw [F.planeMap_zero, plane_eq_range hT hσ₀]
    exact mem_range_self z
  let O' := interior {x : ℝ × M | v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2}
  have hN' : IsComplexChart he v (N ∩ F.planeMap σ₀ ⁻¹' O') (F.planeMap σ₀)
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    refine ⟨hN.contMDiffOn.continuousOn.isOpen_inter_preimage hN.isOpen isOpen_interior,
      hN.contMDiffOn.mono inter_subset_left, contDiffOn_const, fun x hx a => ?_⟩
    obtain ⟨h2, h3⟩ := interior_subset hx.2
    rw [EmbeddedContact.Flat.leftMul_congr (he := F.isFrame) h3 h2]
    exact hN.leftMul_apply x hx.1 a
  have hc : Continuous fun z : ℂ => F.planeMap σ₀ (z, 0) :=
    (hN.contMDiffOn.continuousOn.comp_continuous (by fun_prop) hN0 :)
  -- the support of the density
  have h1 (z : ℂ) (hz : clockDensity (F.planeMap σ₀) w G k z ≠ 0) :
      F.planeMap σ₀ (z, 0) ∈ tsupport w ×ˢ tsupport G :=
    mem_tsupport_of_clockDensity_ne_zero
      (hN.contMDiffOn.continuousOn.continuousAt (hN.isOpen.mem_nhds (hN0 z))) hz
  have h2 : tsupport (clockDensity (F.planeMap σ₀) w G k) ⊆
      (fun z : ℂ => F.planeMap σ₀ (z, 0)) ⁻¹' O :=
    (closure_minimal h1 (((isClosed_tsupport w).prod (isClosed_tsupport G)).preimage hc)).trans
      (preimage_mono hwO)
  have hE {z : ℂ} (hz : F.planeMap σ₀ (z, 0) ∈ O) := h0 _ ⟨hpl z, hz⟩
  refine MovingPath.curveIntegral_clockNormal hS hN' hG hk w hw hwc (hO.preimage hc)
    (fun z hz => ⟨⟨hN0 z, mem_interior_iff_mem_nhds.2 (hE hz).2.2⟩, by simp,
      boxQuaternion_injective (hΦ.injective_boxDeriv _ (hN0 z))⟩)
    (fun z _ z' _ h => congrArg Prod.fst (hΦ.injOn (hN0 z) (hN0 z') h))
    (fun z hz => ⟨(hE hz).1, (hE hz).2.1⟩) hf h2 (fun t y ht h => ?_) hη fun z hz => ?_
  · obtain ⟨h3, h4⟩ := mem_tsupport_of_clockNormal_ne_zero h
    have h5 : (t, y) ∈ O := hwO ⟨subset_tsupport w h3, tsupport_gradientForm_subset e G k h4⟩
    obtain ⟨z, hz⟩ := (plane_eq_range hT hσ₀).le (hσO _ h5 ht)
    have hz' : F.planeMap σ₀ (z, 0) = (t, y) := (F.planeMap_zero z).trans hz
    exact ⟨z, by rwa [mem_preimage, hz'], hz'⟩
  · have h3 := (hE (h2 hz)).2.2.self_of_nhds.2
    have h4 : boxQuaternion he (F.planeMap σ₀) (z, 0) (0, h z) =
        (h z).re + (h z).im • imQ (F.field (F.back (z, σ₀.im))) := by
      refine Eq.trans (injective_tangentVector he (p := F.planeMap σ₀ (z, 0)) ?_)
        (F.boxQuaternion_planeMap hσ₀ hT z (h z))
      refine (tangentVector_boxQuaternion _ _ _).trans
        ((tangentVector_boxQuaternion (he := F.isFrame) _ _ _).symm.trans ?_)
      simp only [tangentVector, h3]
      rfl
    have h5 := hηh z hz
    rw [← F.planeMap_zero] at h5
    rw [h4]
    refine h5.trans ?_
    rw [F.planeMap_eq, add_zero]

/-- **Two clocks for the planes outside the plug**, near the plane `σ₀`: their values on a plane are
its complex time, up to a constant, and their densities on the plane `σ₀` are complex linear. A
third clock with values between zero and one is one on the planes very near the plane `σ₀` and zero
away from it. -/
theorem PlugField.exists_clocks [T2Space M] {w₀ : ℂ} (hw₀ : fderiv ℝ F.backHeight w₀ ≠ 0)
    {O : Set (ℝ × M)} (hO : O ∈ 𝓝 (F.backMap (2 + I * σ₀, w₀))) :
    ∃ (w : Fin 3 → ℝ → ℝ) (G : Fin 3 → M → ℝ) (k : M → ℝ) (ε : ℝ), ε ∈ Ioo 0 1 ∧
      (∀ i, ContDiff ℝ ∞ (w i) ∧ HasCompactSupport (w i) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (G i) ∧
        tsupport (w i) ×ˢ tsupport (G i) ⊆ O) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k ∧
      (∀ i, IsPlaneTest univ (clockDensity (F.planeMap σ₀) (w i) (G i) k)) ∧
      ∫ z, clockDensity (F.planeMap σ₀) (w 0) (G 0) k z = 1 ∧
      (∀ z, clockDensity (F.planeMap σ₀) (w 1) (G 1) k z =
        I * clockDensity (F.planeMap σ₀) (w 0) (G 0) k z) ∧
      ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        let V (i : Fin 3) σ :=
          -F.planeIntegral he (fun t y => w i t • gradientForm e (G i) k y, 0) σ
        ∀ σ : ℂ, σ.im ∈ Ioo (5 / 2) (T + 1 / 2) → V 2 σ ∈ Icc 0 1 ∧
          (V 2 σ ≠ 0 → ‖σ - σ₀‖ < ε) ∧ (‖σ - σ₀‖ ≤ ε / 8 → V 2 σ = 1) ∧
            (‖σ - σ₀‖ ≤ ε → V 0 σ - V 0 σ₀ = (σ - σ₀).re ∧ V 1 σ - V 1 σ₀ = (σ - σ₀).im) := by
  set s₀ := σ₀.im
  set t₀ := σ₀.re - F.backHeight w₀ with ht₀
  have hz₀ : (w₀, s₀) ∈ F.back.source := (F.mem_back_source_of_mem hσ₀ hT w₀).1
  have hh := F.contDiff_backHeight hT
  -- the sizes
  obtain ⟨ρ, hρ, hρ1, hρs, hρO⟩ : ∃ ρ > 0, ρ ≤ 1 ∧ closedBall (w₀, s₀) (3 * ρ) ⊆ F.back.source ∧
      ∀ t, |t - t₀| ≤ ρ → ∀ q ∈ closedBall (w₀, s₀) ρ, (t, F.back q) ∈ O := by
    have h1 : ContinuousAt (fun p : ℝ × ℂ × ℝ => (p.1, F.back p.2)) (t₀, w₀, s₀) :=
      continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (F.back.continuousAt hz₀)
        continuousAt_snd)
    have h2 := h1.preimage_mem_nhds (F.backMap_eq σ₀ w₀ ▸ hO)
    obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h2
    obtain ⟨r', hr', h4⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (F.back.open_source.mem_nhds hz₀)
    refine ⟨min 1 (min r (r' / 3)), by positivity, min_le_left _ _,
      (closedBall_subset_closedBall ?_).trans h4, fun t ht q hq => h3 (a := (t, q)) ?_⟩
    · linarith [(min_le_right 1 (min r (r' / 3))).trans (min_le_right _ _)]
    · have h5 := (min_le_right 1 (min r (r' / 3))).trans (min_le_left _ _)
      rw [mem_closedBall, Prod.dist_eq, max_le_iff]
      exact ⟨ht.trans h5, (mem_closedBall.1 hq).trans h5⟩
  obtain ⟨ε, hε⟩ : ∃ ε, ε = ρ / 4 := ⟨_, rfl⟩
  have hε0 : 0 < ε := hε ▸ by positivity
  have hN : {z | |F.backHeight z - F.backHeight w₀| < ε / 8} ∩ ball w₀ ρ ∈ 𝓝 w₀ :=
    inter_mem ((by fun_prop : Continuous fun z => |F.backHeight z - F.backHeight w₀|).continuousAt
      |>.eventually_lt_const (by simpa using hε0)) (ball_mem_nhds _ hρ)
  obtain ⟨β, β', ψ, hβ, hβ', hβ0, hβ1, hβq, hβa⟩ := exists_bracket hh hw₀ hN
  let β₃ : Fin 3 → ℂ → ℝ := ![β, β', β]
  have hβ₃ : ∀ i, IsPlaneTest _ (β₃ i) :=
    Fin.forall_fin_succ.2 ⟨hβ, Fin.forall_fin_succ.2 ⟨hβ', Fin.forall_fin_one.2 hβ⟩⟩
  let κ : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let κ' : ContDiffBump (0 : ℝ) := ⟨ε / 4, ε / 3, by positivity, by linarith⟩
  let w : Fin 3 → ℝ → ℝ :=
    ![fun t => (t - t₀) * κ (t - t₀), fun t => κ (t - t₀), fun t => κ' (t - t₀)]
  let γ : Fin 3 → ℝ → ℝ :=
    ![fun s => κ (s - s₀), fun s => (s - s₀) * κ (s - s₀), fun s => κ' (s - s₀)]
  have hκ {x : ℝ} (hx : |x| ≤ ρ / 2) : κ x = 1 :=
    κ.one_of_mem_closedBall (by simpa using hx)
  have hκ0 {x : ℝ} (hx : ρ < |x|) : κ x = 0 := κ.zero_of_le_dist (by simpa using hx.le)
  have hκ' {x : ℝ} (hx : |x| ≤ ε / 4) : κ' x = 1 :=
    κ'.one_of_mem_closedBall (by simpa using hx)
  have hκ'0 {x : ℝ} (hx : ε / 3 ≤ |x|) : κ' x = 0 := κ'.zero_of_le_dist (by simpa using hx)
  have hγ : ∀ i, ContDiff ℝ ∞ (γ i) ∧ ∀ s, ρ < dist s s₀ → γ i s = 0 := by
    have h1 (s : ℝ) (hs : ρ < dist s s₀) : κ (s - s₀) = 0 := hκ0 hs
    have h2 (s : ℝ) (hs : ρ < dist s s₀) : κ' (s - s₀) = 0 := hκ'0 (by
      rw [Real.dist_eq] at hs
      linarith)
    have hs : ContDiff ℝ ∞ fun s => s - s₀ := contDiff_id.sub contDiff_const
    refine Fin.forall_fin_succ.2 ⟨⟨κ.contDiff.comp hs, h1⟩, Fin.forall_fin_succ.2
      ⟨⟨hs.mul (κ.contDiff.comp hs), fun s hs => mul_eq_zero_of_right _ (h1 s hs)⟩,
        Fin.forall_fin_one.2 ⟨κ'.contDiff.comp hs, h2⟩⟩⟩
  have hw : ∀ i, ContDiff ℝ ∞ (w i) ∧ ∀ t, ρ < |t - t₀| → w i t = 0 := by
    have hs : ContDiff ℝ ∞ fun t => t - t₀ := contDiff_id.sub contDiff_const
    exact Fin.forall_fin_succ.2 ⟨⟨hs.mul (κ.contDiff.comp hs), fun t ht =>
      mul_eq_zero_of_right _ (hκ0 ht)⟩, Fin.forall_fin_succ.2 ⟨⟨κ.contDiff.comp hs, fun t ht =>
        hκ0 ht⟩, Fin.forall_fin_one.2 ⟨κ'.contDiff.comp hs, fun t ht => hκ'0 (by linarith)⟩⟩⟩
  obtain ⟨G, k, hG, hk, hkψ⟩ := F.exists_products (fun i => (hβ₃ i).contDiff) (fun i => (hγ i).1)
    hρ hρs (fun i z hz => image_eq_zero_of_notMem_tsupport fun h =>
      hz.not_gt ((hβ₃ i).tsupport_subset h).2) (fun i => (hγ i).2) ψ
  have hev : ∀ᶠ s in 𝓝 s₀, κ (s - s₀) = 1 :=
    eventually_of_mem (closedBall_mem_nhds s₀ (half_pos hρ)) fun s hs => hκ hs
  have hγ0 : γ 0 s₀ = 1 ∧ deriv (γ 0) s₀ = 0 := by
    have h1 : γ 0 =ᶠ[𝓝 s₀] fun _ => 1 := hev
    exact ⟨h1.self_of_nhds, by rw [h1.deriv_eq, deriv_const]⟩
  have hγ1 : γ 1 s₀ = 0 ∧ deriv (γ 1) s₀ = 1 := by
    have h1 : γ 1 =ᶠ[𝓝 s₀] fun s => s - s₀ :=
      hev.mono fun s hs => (congrArg ((s - s₀) * ·) hs).trans (mul_one _)
    exact ⟨h1.self_of_nhds.trans (sub_self s₀), by
      rw [h1.deriv_eq]
      exact ((hasDerivAt_id s₀).sub_const s₀).deriv⟩
  -- the densities
  have hβt {i : Fin 3} {z : ℂ} (hz : z ∈ tsupport (β₃ i)) :
      |F.backHeight z - F.backHeight w₀| < ε / 8 ∧ dist z w₀ < ρ := (hβ₃ i).tsupport_subset hz
  have hkz {z : ℂ} {s : ℝ} (hz : dist z w₀ < 2 * ρ) (hs : dist s s₀ < 2 * ρ) :
      ∀ᶠ q in 𝓝 (z, s), k (F.back q) = ψ q.1 := by
    have h1 : (z, s) ∈ ball (w₀, s₀) (2 * ρ) := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hz, hs⟩
    exact eventually_of_mem (isOpen_ball.mem_nhds h1) fun q hq => hkψ q (ball_subset_closedBall hq)
  have hd (i : Fin 3) (z : ℂ) := F.clockDensity_planeMap hσ₀ hT (hβ₃ i).contDiff (hγ i).1
    (hG i).2.2 (fun hz => hkz (z := z) ((hβt hz).2.trans (by linarith))
      ((dist_self s₀).trans_lt (by positivity))) (w i)
  have hwt (i : Fin 3) : tsupport (w i) ⊆ closedBall t₀ ρ :=
    closure_minimal (fun t ht => not_lt.1 fun h => ht ((hw i).2 t h)) isClosed_closedBall
  have hψ (i : Fin 3) := contDiff_bracket (hβ₃ i).contDiff ψ.contDiff
  have hhψ := contDiff_bracket hh ψ.contDiff
  have ht₁ (z : ℂ) : σ₀.re - F.backHeight z - t₀ = F.backHeight w₀ - F.backHeight z := by
    rw [ht₀]
    ring
  have hκ₁ {i : Fin 3} {z : ℂ} (hz : z ∈ tsupport (β₃ i)) :
      κ (σ₀.re - F.backHeight z - t₀) = 1 := by
    rw [ht₁, hκ (by rw [abs_sub_comm]; linarith [(hβt hz).1])]
  have hd0 (z : ℂ) : clockDensity (F.planeMap σ₀) (w 0) (G 0) k z =
      ((F.backHeight w₀ - F.backHeight z) * bracket β ψ z : ℝ) := by
    rw [hd]
    by_cases hz : z ∈ tsupport (β₃ 0)
    · have h3 : w 0 (σ₀.re - F.backHeight z) = F.backHeight w₀ - F.backHeight z := by
        change (σ₀.re - F.backHeight z - t₀) * κ (σ₀.re - F.backHeight z - t₀) = _
        rw [hκ₁ hz, mul_one, ht₁]
      rw [h3, hγ0.1, hγ0.2]
      change _ * ((1 : ℝ) * (bracket β ψ z : ℂ) + _) = _
      push_cast
      ring
    · have h1 : bracket β ψ z = 0 := bracket_eq_zero hz
      rw [image_eq_zero_of_notMem_tsupport hz, bracket_eq_zero hz, h1]
      simp
  have hd1 (z : ℂ) : clockDensity (F.planeMap σ₀) (w 1) (G 1) k z =
      ((F.backHeight w₀ - F.backHeight z) * bracket β ψ z : ℝ) * I := by
    rw [hd, ← hβq]
    by_cases hz : z ∈ tsupport (β₃ 1)
    · have h3 : w 1 (σ₀.re - F.backHeight z) = 1 := hκ₁ hz
      rw [h3, hγ1.1, hγ1.2]
      change _ * (_ + _ * ((β' z : ℂ) * _) * I) = _
      push_cast
      ring
    · have h1 : β' z = 0 := image_eq_zero_of_notMem_tsupport hz
      rw [image_eq_zero_of_notMem_tsupport hz, bracket_eq_zero hz, h1]
      simp
  refine ⟨w, G, k, ε, ⟨hε0, by linarith⟩, fun i => ⟨(hw i).1, ?_, (hG i).1, ?_⟩, hk, fun i => ?_,
    ?_, fun z => by rw [hd0, hd1, mul_comm], fun {e} he => ?_⟩
  · exact .of_isClosed_subset (isCompact_closedBall t₀ ρ) (isClosed_tsupport _) (hwt i)
  · rintro ⟨t, y⟩ ⟨ht, hy⟩
    obtain ⟨q, hq, rfl⟩ := (hG i).2.1 hy
    exact hρO t (hwt i ht) q hq
  · have h1 : ContDiff ℝ ∞ (clockDensity (F.planeMap σ₀) (w i) (G i) k) := by
      rw [funext (hd i)]
      have h2 := (hw i).1
      exact (ofRealCLM.contDiff.comp (h2.comp (contDiff_const.sub hh))).mul
        ((contDiff_const.mul (ofRealCLM.contDiff.comp (hψ i))).add
          ((contDiff_const.mul ((ofRealCLM.contDiff.comp (hβ₃ i).contDiff).mul
            (ofRealCLM.contDiff.comp hhψ))).mul contDiff_const))
    refine ⟨h1, (hβ₃ i).hasCompactSupport.mono' fun z hz => ?_, subset_univ _⟩
    by_contra h2
    exact hz (by rw [hd, bracket_eq_zero h2, image_eq_zero_of_notMem_tsupport h2]; simp)
  · simp only [hd0]
    rw [integral_complex_ofReal, hβa, ofReal_one]
  · let B (i : Fin 3) (z : ℂ) : ℝ := β₃ i z * bracket F.backHeight ψ z
    have hBi (i : Fin 3) {f : ℂ → ℝ} (hf : Continuous f) : Integrable fun z => f z * B i z :=
      (hf.mul ((hβ₃ i).contDiff.continuous.mul hhψ.continuous)).integrable_of_hasCompactSupport
        (hβ₃ i).hasCompactSupport.mul_right.mul_left
    have hB0 {i : Fin 3} {z : ℂ} (hz : B i z ≠ 0) : z ∈ tsupport (β₃ i) :=
      subset_tsupport (β₃ i) (left_ne_zero_of_mul hz)
    have hB1 : ∀ i, ∫ z, B i z = 1 := Fin.forall_fin_succ.2 ⟨hβ1, Fin.forall_fin_succ.2
      ⟨(integral_congr_ae (.of_forall hβq)).trans hβa, Fin.forall_fin_one.2 hβ1⟩⟩
    have hV (i : Fin 3) {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) :
        -F.planeIntegral he (fun t y => w i t • gradientForm e (G i) k y, 0) σ =
          ∫ z, w i (σ.re - F.backHeight z) * γ i σ.im * B i z := by
      refine neg_eq_iff_eq_neg.2 (F.planeIntegral_eq hσ hT he hk (hG i).2.2 (fun z hz => hkz ?_ ?_)
        (w i))
      · exact (hβt (subset_tsupport (β₃ i) (left_ne_zero_of_mul hz))).2.trans (by linarith)
      · exact (not_lt.1 fun h => right_ne_zero_of_mul hz ((hγ i).2 _ h)).trans_lt (by linarith)
    have hV2 {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) :
        -F.planeIntegral he (fun t y => w 2 t • gradientForm e (G 2) k y, 0) σ =
          ∫ z, κ' (σ.re - F.backHeight z - t₀) * κ' (σ.im - s₀) * B 2 z := hV 2 hσ
    have ht (σ z : ℂ) : σ.re - F.backHeight z - t₀ =
        (σ - σ₀).re - (F.backHeight z - F.backHeight w₀) := by
      rw [ht₀, sub_re]
      ring
    have hκz {i : Fin 3} {σ z : ℂ} (hσ : ‖σ - σ₀‖ ≤ ε) (hz : B i z ≠ 0) :
        κ (σ.re - F.backHeight z - t₀) = 1 ∧ κ (σ.im - s₀) = 1 := by
      refine ⟨hκ ?_, hκ ?_⟩
      · rw [ht]
        have h1 := abs_re_le_norm (σ - σ₀)
        have h2 := abs_sub (σ - σ₀).re (F.backHeight z - F.backHeight w₀)
        linarith [(hβt (hB0 hz)).1]
      · have h1 := abs_im_le_norm (σ - σ₀)
        rw [sub_im] at h1
        linarith
    have hV0 {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) (hσε : ‖σ - σ₀‖ ≤ ε) :
        -F.planeIntegral he (fun t y => w 0 t • gradientForm e (G 0) k y, 0) σ =
          (σ - σ₀).re - ∫ z, (F.backHeight z - F.backHeight w₀) * B 0 z := by
      have h1 : ∫ z, (σ - σ₀).re * B 0 z = (σ - σ₀).re := by
        rw [integral_const_mul, hB1, mul_one]
      have h2 : Integrable fun z => (F.backHeight z - F.backHeight w₀) * B 0 z :=
        hBi 0 (hh.continuous.sub continuous_const)
      rw [hV 0 hσ, ← h1, ← integral_sub (hBi 0 continuous_const) h2]
      refine integral_congr_ae (.of_forall fun z => ?_)
      by_cases hz : B 0 z = 0
      · simp [hz]
      change (σ.re - F.backHeight z - t₀) * κ (σ.re - F.backHeight z - t₀) * κ (σ.im - s₀) *
        B 0 z = _
      rw [(hκz hσε hz).1, (hκz hσε hz).2, ht]
      ring
    have hV1 {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) (hσε : ‖σ - σ₀‖ ≤ ε) :
        -F.planeIntegral he (fun t y => w 1 t • gradientForm e (G 1) k y, 0) σ = (σ - σ₀).im := by
      have h1 : ∫ z, (σ - σ₀).im * B 1 z = (σ - σ₀).im := by
        rw [integral_const_mul, hB1, mul_one]
      rw [hV 1 hσ, ← h1]
      refine integral_congr_ae (.of_forall fun z => ?_)
      by_cases hz : B 1 z = 0
      · simp [hz]
      change κ (σ.re - F.backHeight z - t₀) * ((σ.im - s₀) * κ (σ.im - s₀)) * B 1 z = _
      rw [(hκz hσε hz).1, (hκz hσε hz).2]
      simp only [sub_im, s₀]
      ring
    have hκc : Continuous κ' := κ'.continuous
    refine fun σ hσ => ⟨⟨le_of_le_of_eq (integral_nonneg fun z => ?_) (hV2 hσ).symm,
      (hV2 hσ).trans_le (le_of_le_of_eq (integral_mono (hBi 2 (by fun_prop))
        (by simpa using hBi 2 continuous_const (f := fun _ => 1)) fun z => ?_) (hB1 2))⟩,
      fun h => ?_, fun hσε => (hV2 hσ).trans (.trans (integral_congr_ae (.of_forall fun z => ?_))
        (hB1 2)), fun hσε => ⟨?_, ?_⟩⟩
    · exact mul_nonneg (mul_nonneg κ'.nonneg κ'.nonneg) (hβ0 z)
    · exact mul_le_of_le_one_left (hβ0 z) (mul_le_one₀ κ'.le_one κ'.nonneg κ'.le_one)
    · by_contra! h1
      refine h ((hV2 hσ).trans (integral_eq_zero_of_ae (.of_forall fun z => ?_)))
      by_cases hz : B 2 z = 0
      · exact mul_eq_zero_of_right _ hz
      refine mul_eq_zero_of_left ?_ _
      obtain h2 | h2 := le_or_gt (ε / 3) |σ.im - s₀|
      · exact mul_eq_zero_of_right _ (hκ'0 h2)
      · refine mul_eq_zero_of_left (hκ'0 ?_) _
        rw [ht]
        have h3 := norm_le_abs_re_add_abs_im (σ - σ₀)
        have h4 := abs_sub_abs_le_abs_sub (σ - σ₀).re (F.backHeight z - F.backHeight w₀)
        rw [sub_im] at h3
        linarith [(hβt (hB0 hz)).1]
    · by_cases hz : B 2 z = 0
      · exact (mul_eq_zero_of_right _ hz).trans hz.symm
      · have h1 := (abs_re_le_norm (σ - σ₀)).trans hσε
        have h2 := (abs_im_le_norm (σ - σ₀)).trans hσε
        have h3 := abs_sub (σ - σ₀).re (F.backHeight z - F.backHeight w₀)
        rw [sub_im] at h2
        beta_reduce
        rw [ht, hκ' (by linarith [(hβt (hB0 hz)).1]), hκ' (by linarith), one_mul, one_mul]
    · exact (congrArg₂ _ (hV0 hσ hσε) (hV0 hσ₀ (by simpa using hε0.le))).trans (by simp)
    · exact (congrArg₂ _ (hV1 hσ hσε) (hV1 hσ₀ (by simpa using hε0.le))).trans (by simp)

end SeibergWitten.HeegaardPlug

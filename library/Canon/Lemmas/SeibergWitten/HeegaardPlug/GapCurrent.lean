/-
Currents in the gap between the pages and the region outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.MovingPath.ComplexTime

/-!
# Currents in the gap

Between the pages of the plug and the region outside it there are no coordinates, but the field does
not move, and there is a complex time. If a positive current vanishes on one side of the gap, and
near the short orbit, then it vanishes in the gap.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.vanishesOn_sector`
-/

open Complex Filter Manifold Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The derivatives of `exp (-1 / x)`. -/
private theorem deriv_expNegInvGlue :
    deriv expNegInvGlue = (fun x => x⁻¹ ^ 2 * expNegInvGlue x) ∧
      deriv (deriv expNegInvGlue) = fun x => x⁻¹ ^ 3 * (x⁻¹ - 2) * expNegInvGlue x := by
  have h1 : deriv expNegInvGlue = fun x => x⁻¹ ^ 2 * expNegInvGlue x := funext fun x => by
    simpa using (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x).deriv
  refine ⟨h1, funext fun x => ?_⟩
  rw [h1]
  have h2 := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (.X ^ 2) x).deriv
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.derivative_X_pow, Polynomial.eval_C] at h2
  rw [h2]
  push_cast
  ring

/-- A function that is zero on one side of a point and convex near this point. -/
private theorem exists_convex {σ : ℝ} (hσ : σ ^ 2 = 1) (t₀ : ℝ) {T : ℝ} (hT : 0 < T) :
    ∃ b : ℝ → ℝ, ContDiff ℝ ∞ b ∧ (∀ t, b t = 0 ↔ σ * (t - t₀) ≤ 0) ∧ ∀ t, |t - t₀| ≤ T →
      0 ≤ b t ∧ b t ≤ deriv (deriv b) t ∧ deriv b t ^ 2 ≤ 2 * b t * deriv (deriv b) t := by
  let K := (4 * (1 + T) ^ 2)⁻¹
  have hK : 0 < K := by positivity
  let l (t : ℝ) : ℝ := K * σ * (t - t₀)
  have hl (t : ℝ) : HasDerivAt l (K * σ) t := by
    simpa using ((hasDerivAt_id t).sub_const t₀).const_mul (K * σ)
  have hG : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hG' : ContDiff ℝ ∞ (deriv expNegInvGlue) := (contDiff_infty_iff_deriv.1 hG).2
  have h1 : deriv (expNegInvGlue ∘ l) = fun t => deriv expNegInvGlue (l t) * (K * σ) :=
    funext fun t => (((hG.differentiable (by simp)) _).hasDerivAt.comp t (hl t)).deriv
  have h2 (t : ℝ) : deriv (deriv (expNegInvGlue ∘ l)) t =
      deriv (deriv expNegInvGlue) (l t) * (K * σ) * (K * σ) := by
    rw [h1]
    exact ((((hG'.differentiable (by simp)) _).hasDerivAt.comp t (hl t)).mul_const _).deriv
  refine ⟨expNegInvGlue ∘ l, hG.comp (by fun_prop), fun t => ?_, fun t ht => ?_⟩
  · rw [Function.comp_apply, expNegInvGlue.zero_iff_nonpos]
    simp only [l, mul_assoc]
    exact ⟨fun h => by_contra fun h' => h.not_gt (mul_pos hK (not_le.1 h')),
      mul_nonpos_of_nonneg_of_nonpos hK.le⟩
  rw [h2, h1, deriv_expNegInvGlue.2, deriv_expNegInvGlue.1]
  have h3 := expNegInvGlue.nonneg (l t)
  simp only [Function.comp_apply]
  have h4 : K * σ * (K * σ) = K ^ 2 := by rw [← sq, mul_pow, hσ, mul_one]
  obtain h5 | h5 := le_or_gt (l t) 0
  · simp [expNegInvGlue.zero_of_nonpos h5]
  have hKT : K * (1 + T) ^ 2 = 1 / 4 := by
    simp only [K]
    field_simp
  obtain ⟨s, hs⟩ : ∃ s, s = σ * (t - t₀) := ⟨_, rfl⟩
  have hls : l t = K * s := (mul_assoc _ _ _).trans (by rw [hs])
  have hs0 : 0 < s := pos_of_mul_pos_right (hls ▸ h5) hK.le
  have hsT : s ^ 2 ≤ T ^ 2 := by
    rw [hs, mul_pow, hσ, one_mul]
    exact sq_le_sq' (neg_le_of_abs_le ht) (le_of_abs_le ht)
  have h6 : 4 * l t ≤ 1 := by nlinarith [abs_le_of_sq_le_sq' hsT hT.le]
  have h7 : 4 * l t ^ 2 ≤ K := by
    have h8 : 4 * (K * s ^ 2) ≤ 1 := by nlinarith
    rw [hls]
    nlinarith
  set G := expNegInvGlue (l t)
  obtain ⟨u, hu⟩ : ∃ u, u = (l t)⁻¹ := ⟨_, rfl⟩
  have hu4 : 4 ≤ u := by
    rw [hu, le_inv_comm₀ (by norm_num) h5]
    linarith
  have hKu : 4 ≤ K * u ^ 2 := by
    rw [hu, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact h7
  rw [← hu]
  have hu0 : 0 ≤ u ^ 3 := by positivity
  refine ⟨h3, ?_, ?_⟩
  · have h8 : 1 ≤ K ^ 2 * (u ^ 3 * (u - 2)) := by
      have h9 : 0 ≤ K ^ 2 * (u ^ 3 * (u - 4)) := by
        have := sub_nonneg.2 hu4
        positivity
      nlinarith
    calc G ≤ K ^ 2 * (u ^ 3 * (u - 2)) * G := le_mul_of_one_le_left h3 h8
      _ = u ^ 3 * (u - 2) * G * (K * σ) * (K * σ) := by
        linear_combination -(u ^ 3 * (u - 2) * G) * h4
  · have h9 : 0 ≤ K ^ 2 * G ^ 2 * (u ^ 3 * (u - 4)) := by
      have := sub_nonneg.2 hu4
      positivity
    linear_combination h9 + (u ^ 4 * G ^ 2 - 2 * G ^ 2 * u ^ 3 * (u - 2)) * h4

/-- The complex time `w` of the points with a given exponential, near the time `m`. -/
private def logTime (T m : ℝ) (z : ℂ) : ℂ :=
  T / (2 * π) * log (z / exp (2 * π / T * (m * I))) + m * I

private theorem logTime_exp {T m : ℝ} (hT : 0 < T) {w : ℂ} (hw : |w.im - m| < T / 2) :
    exp (2 * π / T * w) / exp (2 * π / T * (m * I)) ∈ slitPlane ∧
      logTime T m (exp (2 * π / T * w)) = w := by
  have h1 : exp (2 * π / T * w) / exp (2 * π / T * (m * I)) = exp (2 * π / T * (w - m * I)) := by
    rw [← Complex.exp_sub, mul_sub]
  have h2 : (2 * π / T * (w - m * I)).im = 2 * π / T * (w.im - m) := by
    have h3 : (2 * π / T * (w - m * I) : ℂ) = ((2 * π / T : ℝ) : ℂ) * (w - m * I) := by
      push_cast
      rfl
    rw [h3, im_ofReal_mul]
    simp
  have h3 : |(2 * π / T * (w - m * I)).im| < π := by
    rw [h2, abs_mul, abs_of_pos (by positivity)]
    calc 2 * π / T * |w.im - m| < 2 * π / T * (T / 2) := by gcongr
      _ = π := by field_simp
  have h4 := abs_lt.1 h3
  have h5 := log_exp h4.1 h4.2.le
  rw [logTime, h1, h5]
  refine ⟨mem_slitPlane_iff_arg.2 ⟨?_, exp_ne_zero _⟩, ?_⟩
  · rw [← log_im, h5]
    exact h4.2.ne
  · have h6 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
    have h7 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    field_simp
    ring

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

namespace PlugField

/-- The points with complex times whose imaginary parts are between `α` and `β`. -/
private def sector (F : PlugField o ι a b c thin T L) (α β : ℝ) : Set M :=
  {x | ∃ h : ℝ, ∃ t ∈ Ioo α β, F.winding x = exp (2 * π / T * (h + t * I))}

variable (F : PlugField o ι a b c thin T L) {α β : ℝ}

private theorem mem_sector_iff {x : M} :
    x ∈ F.sector α β ↔ ∃ w : ℂ, w.im ∈ Ioo α β ∧ F.winding x = exp (2 * π / T * w) := by
  refine ⟨fun ⟨h, t, ht, hx⟩ => ⟨h + t * I, by simpa using ht, hx⟩, fun ⟨w, hw, hx⟩ =>
    ⟨w.re, w.im, hw, ?_⟩⟩
  rw [hx, re_add_im]

private theorem isOpen_sector (hT : 0 < T) : IsOpen (F.sector α β) := by
  have h0 : (2 * π / T : ℂ) ≠ 0 := by
    exact div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))
      (ofReal_ne_zero.2 hT.ne')
  have h1 : F.sector α β = F.winding ⁻¹' ((fun w => exp (2 * π / T * w)) '' (im ⁻¹' Ioo α β)) := by
    ext x
    rw [F.mem_sector_iff]
    exact exists_congr fun w => and_congr_right fun _ => eq_comm
  rw [h1]
  exact ((isOpenMap_exp.comp (Homeomorph.mulLeft₀ _ h0).isOpenMap) _
    (isOpen_Ioo.preimage continuous_im)).preimage F.contMDiff_winding.continuous

/-- The complex time of a point. -/
private def complexTime (m : ℝ) (x : M) : ℂ := logTime T m (F.winding x)

private theorem complexTime_mem (hT : 0 < T) (hαβ : β < α + T) {x : M} (hx : x ∈ F.sector α β) :
    (F.complexTime ((α + β) / 2) x).im ∈ Ioo α β ∧
      F.winding x = exp (2 * π / T * F.complexTime ((α + β) / 2) x) ∧
        F.winding x / exp (2 * π / T * (((α + β) / 2 : ℝ) * I)) ∈ slitPlane := by
  obtain ⟨w, hw, h1⟩ := F.mem_sector_iff.1 hx
  have h2 := logTime_exp hT (m := (α + β) / 2) (w := w)
    (abs_lt.2 ⟨by linarith [hw.1, hw.2], by linarith [hw.1, hw.2]⟩)
  rw [← h1] at h2
  have h3 : F.complexTime ((α + β) / 2) x = w := h2.2
  rw [h3]
  exact ⟨hw, h1, h2.1⟩

private theorem isComplexTime (hT : 0 < T) (hαβ : β < α + T)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (h0 : ∀ x ∈ F.sector α β, x ∉ F.handles ∧ ∀ k, e k x = F.frame k x) :
    IsComplexTime e F.field F.form (F.sector α β) (F.complexTime ((α + β) / 2)) := by
  have hs : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F.complexTime ((α + β) / 2)) (F.sector α β) := by
    intro x hx
    have h1 := (F.complexTime_mem hT hαβ hx).2.2
    have h2 : ContDiffAt ℂ ∞ (logTime T ((α + β) / 2)) (F.winding x) :=
      (contDiffAt_const.mul (ContDiffAt.comp (f := fun z => z / exp (2 * π / T * _)) _
        (contDiffAt_log h1) (contDiffAt_id.div_const _))).add contDiffAt_const
    exact ((h2.restrict_scalars ℝ).contMDiffAt.comp x (F.contMDiff_winding x)).contMDiffWithinAt
  refine ⟨F.isOpen_sector hT, hs, fun x hx => F.dotProduct_self x (h0 x hx).1, fun x hx => ?_,
    fun x hx v => ?_⟩
  · rw [← curlField_eq_of_extDeriv_apply F.extDeriv_apply]
    exact funext fun k => by rw [curlField, curlField, (h0 x hx).2, (h0 x hx).2]
  · set H := F.complexTime ((α + β) / 2)
    have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) H x :=
      (hs.contMDiffAt ((F.isOpen_sector hT).mem_nhds hx)).mdifferentiableAt (by simp)
    have h2 (k : Fin 3) : frameDeriv e k F.winding x =
        2 * π / T * F.winding x * frameDeriv e k H x := by
      have h3 : HasDerivAt (fun z : ℂ => exp (2 * π / T * z)) (exp (2 * π / T * H x) * (2 * π / T))
          (H x) := by
        simpa using ((hasDerivAt_id (H x)).const_mul (2 * π / T : ℂ)).cexp
      have h4 : F.winding =ᶠ[𝓝 x] fun y => exp (2 * π / T * H y) := by
        filter_upwards [(F.isOpen_sector hT).mem_nhds hx] with y hy
        exact (F.complexTime_mem hT hαβ hy).2.1
      have h5 := h3.hasFDerivAt.restrictScalars ℝ
      rw [frameDeriv_eq_of_eventuallyEq h4,
        FrameHodge.frameDeriv_comp_fderiv h1 h5.differentiableAt, h5.fderiv, h4.eq_of_nhds]
      simp
      ring
    let l : TangentSpace (𝓡 3) x →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) F.winding x
    have h3 (a : Fin 3 → ℝ) : l (F.vector a x) =
        2 * π / T * F.winding x * ∑ k, a k * frameDeriv e k H x := by
      rw [ExactField.vector, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, ← (h0 x hx).2 k, show l (e k x) = _ from h2 k, real_smul]
      ring
    have h4 : l (F.vector (F.field x ⨯₃ v) x) = I * l (F.vector v x) +
      2 * π / T * (F.field x ⬝ᵥ v) * F.winding x := F.mfderiv_winding x (h0 x hx).1 v
    have h5 : 2 * π / T * F.winding x ≠ 0 := by
      rw [(F.complexTime_mem hT hαβ hx).2.1]
      exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero))
        (ofReal_ne_zero.2 hT.ne')) (exp_ne_zero _)
    rw [h3, h3] at h4
    refine mul_left_cancel₀ h5 (h4.trans ?_)
    ring

/-- **The gap**: a positive current for the field of the plug that vanishes at the last times of a
sector, or at its first times, and near the short orbit, vanishes in the whole sector. -/
theorem vanishesOn_sector [T2Space M] [CompactSpace M] (hT : 0 < T)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {w : ℝ → M → Fin 3 → ℝ}
    {Λ : PathForm M →ₗ[ℝ] ℝ} (hΛ : IsPositiveCurrent e w Λ) {α β γ ρ : ℝ} (hαβ : β < α + T)
    (hγ : γ ∈ Ioo α β) (hρ : 0 < ρ) :
    let Q (s t : ℝ) : Set M :=
      {x | ∃ h : ℝ, ∃ t' ∈ Ioo s t, F.winding x = exp (2 * π / T * (h + t' * I))}
    (∀ x ∈ Q α β, x ∉ F.handles ∧ ∀ᶠ y in 𝓝 x, (∀ k, e k y = F.frame k y) ∧
      ∀ s, w s y = F.field y) →
    VanishesOn w Λ (univ ×ˢ Q γ β) ∨ VanishesOn w Λ (univ ×ˢ Q α γ) →
    VanishesOn w Λ (univ ×ˢ (Q α β ∩ {x | ‖F.winding x‖ < ρ})) →
      VanishesOn w Λ (univ ×ˢ Q α β) := by
  intro Q h0 h1 h2
  have h3 := F.isComplexTime hT hαβ fun x hx => ⟨(h0 x hx).1, (h0 x hx).2.self_of_nhds.1⟩
  have h4 (x : M) (hx : x ∈ F.sector α β) := F.complexTime_mem hT hαβ hx
  set H := F.complexTime ((α + β) / 2)
  have h5 : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x ∈ F.sector α β, 0 < σ * ((H x).im - γ) →
      ∃ V ∈ 𝓝 x, VanishesOn w Λ (univ ×ˢ V) := by
    obtain h1 | h1 := h1
    · refine ⟨1, .inl rfl, fun x hx hxγ => ⟨_, (F.isOpen_sector hT).mem_nhds ?_, h1⟩⟩
      exact F.mem_sector_iff.2 ⟨H x, ⟨by linarith, (h4 x hx).1.2⟩, (h4 x hx).2.1⟩
    · refine ⟨-1, .inr rfl, fun x hx hxγ => ⟨_, (F.isOpen_sector hT).mem_nhds ?_, h1⟩⟩
      exact F.mem_sector_iff.2 ⟨H x, ⟨(h4 x hx).1.1, by linarith⟩, (h4 x hx).2.1⟩
  obtain ⟨σ, hσ, h5⟩ := h5
  have h6 (x : M) (hx : x ∈ F.sector α β) (hxρ : ‖F.winding x‖ < ρ) :
      ∃ V ∈ 𝓝 x, VanishesOn w Λ (univ ×ˢ V) :=
    ⟨_, ((F.isOpen_sector hT).inter (isOpen_lt F.contMDiff_winding.continuous.norm
      continuous_const)).mem_nhds ⟨hx, hxρ⟩, h2⟩
  suffices h7 : ∀ x ∈ F.sector α β, ∃ V ∈ 𝓝 x, VanishesOn w Λ (univ ×ˢ V) from
    vanishesOn_of_forall fun p hp => by
      obtain ⟨V, hV, h8⟩ := h7 p.2 hp.2
      exact ⟨univ ×ˢ V, prod_mem_nhds univ_mem hV, h8.mono inter_subset_right⟩
  intro x hx
  obtain h7 | h7 := lt_or_ge 0 (σ * ((H x).im - γ))
  · exact h5 x hx h7
  obtain h8 | h8 := lt_or_ge ‖F.winding x‖ ρ
  · exact h6 x hx h8
  -- a time before which the weight is zero
  obtain ⟨t₁, ht₁, h9⟩ : ∃ t₁ ∈ Ioo α β, 0 < σ * ((H x).im - t₁) := by
    obtain ⟨h9, h10⟩ := (h4 x hx).1
    obtain rfl | rfl := hσ
    · exact ⟨(α + (H x).im) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
    · exact ⟨((H x).im + β) / 2, ⟨by linarith, by linarith⟩, by linarith⟩
  have hσ2 : σ ^ 2 = 1 := by obtain rfl | rfl := hσ <;> norm_num
  obtain ⟨b, hb, hb0, hb1⟩ := exists_convex hσ2 t₁ hT
  -- the points at which the one-form is not cut off
  let J : Set ℝ := (σ * ·) '' Icc (σ * t₁) (σ * γ)
  have hJ {t : ℝ} (h1 : σ * t₁ ≤ σ * t) (h2 : σ * t ≤ σ * γ) : t ∈ J :=
    ⟨σ * t, ⟨h1, h2⟩, by simp only [← mul_assoc, ← sq, hσ2, one_mul]⟩
  have hJ' : J ⊆ Ioo α β := by
    rintro _ ⟨t, ht, rfl⟩
    obtain rfl | rfl := hσ <;> constructor <;> dsimp only <;>
      linarith [ht.1, ht.2, ht₁.1, ht₁.2, hγ.1, hγ.2]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn
    F.contMDiff_winding.continuous.continuousOn
  let E : Set ℂ := Icc (T / (2 * π) * Real.log ρ) (T / (2 * π) * Real.log B) ×ℂ J
  have hE : IsCompact E := isCompact_Icc.reProdIm (isCompact_Icc.image (continuous_const_mul σ))
  have hC {y : M} (hy : y ∈ F.sector α β) (hyρ : ρ ≤ ‖F.winding y‖) (hyJ : (H y).im ∈ J) :
      y ∈ F.winding ⁻¹' ((fun w => exp (2 * π / T * w)) '' E) := by
    have h1 : (H y).re = T / (2 * π) * Real.log ‖F.winding y‖ := by
      have h2 : (2 * π / T * H y : ℂ).re = 2 * π / T * (H y).re := by
        rw [← re_ofReal_mul]
        push_cast
        rfl
      rw [(h4 y hy).2.1, norm_exp, Real.log_exp, h2]
      field_simp
    refine ⟨H y, ⟨?_, hyJ⟩, (h4 y hy).2.1.symm⟩
    rw [mem_preimage, h1]
    have h2 : 0 ≤ T / (2 * π) := by positivity
    exact ⟨mul_le_mul_of_nonneg_left (Real.log_le_log hρ hyρ) h2,
      mul_le_mul_of_nonneg_left (Real.log_le_log (hρ.trans_le hyρ) (hB y trivial)) h2⟩
  refine h3.exists_vanishesOn he F.contMDiff.continuous F.isSmoothForm hΛ
    (fun y hy => (h0 y hy).2.self_of_nhds.2) hb (fun y hy => hb1 _ ?_)
    ((hE.image (by fun_prop)).isClosed.preimage F.contMDiff_winding.continuous) ?_ (fun y hy => ?_)
    (hC hx h8 (hJ ?_ ?_)) ?_
  · have h1 := (h4 y hy).1
    exact abs_le.2 ⟨by linarith [h1.1, ht₁.2], by linarith [h1.2, ht₁.1]⟩
  · rintro y ⟨w, hw, hwy⟩
    exact F.mem_sector_iff.2 ⟨w, hJ' hw.2, hwy.symm⟩
  · obtain h1 | h1 := lt_or_ge ‖F.winding y‖ ρ
    · exact .inr (h6 y hy.1 h1)
    obtain h2 | h2 := lt_or_ge 0 (σ * ((H y).im - γ))
    · exact .inr (h5 y hy.1 h2)
    left
    have h10 : σ * ((H y).im - t₁) < 0 := by
      by_contra! h10
      exact hy.2 (hC hy.1 h1 (hJ (by linarith) (by linarith)))
    have h11 : Continuous fun t => σ * (t - t₁) := by fun_prop
    filter_upwards [h11.continuousAt.eventually_lt_const h10] with t ht using (hb0 t).2 ht.le
  · linarith
  · linarith
  · exact fun h1 => h9.not_ge ((hb0 _).1 h1)

end PlugField

end SeibergWitten.HeegaardPlug

/-
The planes outside a plug in coordinates.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PagePlane
import Canon.Lemmas.SeibergWitten.MovingPath.FormValue
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartExists
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeBox
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartChange
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion

/-!
# Coordinates on the planes outside a plug

The planes outside a plug are holomorphic curves, and the complex time is a coordinate across them.
So the linearised equation along them is the equation of Cauchy and Riemann. At late times they are
graphs over the short orbit.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.planeMap`: the complex time and the place on a plane.
* `SeibergWitten.HeegaardPlug.PlugField.planeIntegral`: integrals over the planes.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_graph_plane`: planes at late times.
* `SeibergWitten.HeegaardPlug.PlugField.exists_isSurfaceChart_plane`: coordinates along a plane.
* `SeibergWitten.HeegaardPlug.PlugField.exists_le_plane`: planes and the lines of the field.
-/

open Complex EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A holomorphic function near a simple zero. -/
private theorem exists_le_of_deriv_ne_zero {η : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : AnalyticOnNhd ℂ η (ball 0 δ)) (h0 : η 0 = 0) (h1 : deriv η 0 ≠ 0) :
    ∃ c > 0, ∃ δ₁ > 0, δ₁ ≤ δ ∧ ∀ q, q ≠ 0 → ‖q‖ < δ₁ →
      ‖η q‖ ≤ 1 ∧ c * ‖q‖ ≤ ‖η q‖ ∧ ‖η q‖ ≤ 4 * ‖q‖ * ‖deriv η q‖ := by
  have ha := h 0 (mem_ball_self hδ)
  have hc : 0 < ‖deriv η 0‖ := norm_pos_iff.2 h1
  have h2 := (hasDerivAt_iff_tendsto_slope_zero.1 ha.differentiableAt.hasDerivAt).norm
  have h3 := ha.deriv.continuousAt.norm
  have h4 : Tendsto (fun q => ‖η q‖) (𝓝 0) (𝓝 0) := by
    simpa [h0] using ha.continuousAt.norm.tendsto
  obtain ⟨δ₁, hδ₁, h5⟩ := Metric.eventually_nhds_iff_ball.1
    ((eventually_nhdsWithin_iff.1 ((h2.eventually_const_lt (half_lt_self hc)).and
      (h2.eventually_lt_const (lt_two_mul_self hc)))).and
        ((h3.eventually_const_lt (half_lt_self hc)).and (h4.eventually_le_const one_pos)))
  refine ⟨‖deriv η 0‖ / 2, half_pos hc, min δ₁ δ, lt_min hδ₁ hδ, min_le_right _ _,
    fun q hq0 hq => ?_⟩
  obtain ⟨h6, h7, h8⟩ := h5 q (mem_ball_zero_iff.2 (hq.trans_le (min_le_left _ _)))
  obtain ⟨h9, h10⟩ := h6 hq0
  have hq1 := norm_pos_iff.2 hq0
  rw [h0, sub_zero, zero_add, norm_smul, norm_inv] at h9 h10
  rw [← div_eq_inv_mul] at h9 h10
  rw [lt_div_iff₀ hq1] at h9
  rw [div_lt_iff₀ hq1] at h10
  refine ⟨h8, h9.le, h10.le.trans ?_⟩
  nlinarith

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} (F : PlugField o ι a b c thin T L)
  {σ₀ : ℂ}

/-- **At late times** a plane outside the plug is a graph over the short orbit. -/
theorem PlugField.exists_graph_plane [CompactSpace M] (hT : 6 < T) (hTi : Irrational T) {r : ℝ}
    (hr : 0 < r) :
    ∃ (S₀ : ℝ) (α : ℂ → ℂ), ContDiff ℝ ∞ α ∧ (∀ z, α (z + F.short.period * I) = α z) ∧
      (∀ z : ℂ, S₀ < z.re → 0 < ‖α z‖ ∧ ‖α z‖ < r ∧ ‖fderiv ℝ α z‖ < r) ∧
      ∀ p : ℝ × M, S₀ < p.1 → (p ∈ F.plane σ₀ ↔ ∃ s, F.short (s, α ⟨p.1, s⟩) = p.2) := by
  obtain ⟨k, hk, hF⟩ := F.exists_winding_tubeMap hT hTi
  obtain ⟨m, hm⟩ := F.short_rotation
  obtain ⟨ε, hε, hsh⟩ := F.exists_forall_mem_short F.short.radius_pos le_rfl
  set ν := F.short.rotation 0 with hν
  let l : ℂ →L[ℝ] ℂ := (ν * I : ℂ) • ofRealCLM.comp imCLM - (2 * π / T : ℂ) • .id ℝ ℂ
  have hl (z : ℂ) : l z = z.im * ν * I - 2 * π / T * z := by
    change ν * I * z.im - 2 * π / T * z = _
    ring
  let α (z : ℂ) : ℂ := k * exp (2 * π / T * σ₀) * exp (l z)
  have hαn (z : ℂ) : ‖α z‖ = ‖k‖ * Real.exp (2 * π / T * (σ₀.re - z.re)) := by
    have h1 : (2 * π / T : ℂ) = ((2 * π / T : ℝ) : ℂ) := by push_cast; rfl
    rw [norm_mul, norm_mul, norm_exp, norm_exp, mul_assoc, ← Real.exp_add, hl, h1]
    congr 2
    simp
    ring
  have hα' (z : ℂ) : fderiv ℝ α z = α z • l := by
    refine ((l.hasFDerivAt (x := z)).cexp.const_mul (k * exp (2 * π / T * σ₀))).fderiv.trans ?_
    rw [smul_smul]
  have hpl (z w : ℂ) (hw : ‖w‖ < F.short.radius) :
      (z.re, F.short (z.im, w)) ∈ F.plane σ₀ ↔ α z = w := by
    have h1 : exp (z.im * ν * I) * (exp (-(z.im * ν * I)) * w) = w := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have h2 := hF z (exp (-(z.im * ν * I)) * w) (by
      have h3 := norm_exp_rotation (-z.im) ν w
      push_cast at h3
      rwa [← neg_mul, ← neg_mul, h3])
    rw [tubeMap_eq, h1] at h2
    have h3 : exp (2 * π * z / T) = exp (2 * π / T * z) := by
      congr 1
      ring
    have h4 : exp (2 * π * z.re / T) = exp (2 * π / T * z.re) := by
      congr 1
      ring
    rw [h3, h4] at h2
    change exp (2 * π / T * z.re) * F.winding (F.short (z.im, w)) = exp (2 * π / T * σ₀) ↔ _
    rw [h2, div_eq_iff hk]
    change _ ↔ k * exp (2 * π / T * σ₀) * exp (l z) = w
    rw [hl, exp_sub, exp_neg]
    have h5 := exp_ne_zero (z.im * ν * I)
    have h6 := exp_ne_zero (2 * π / T * z)
    constructor
    · intro h7
      field_simp at h7 ⊢
      linear_combination -h7
    · intro h7
      rw [← h7]
      field_simp
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, ∀ t > S₀, Real.exp (2 * π / T * (σ₀.re - t)) < ε ∧
      ‖k‖ * Real.exp (2 * π / T * (σ₀.re - t)) * (1 + ‖l‖) < min r F.short.radius := by
    have h1 : Tendsto (fun t : ℝ => Real.exp (2 * π / T * (σ₀.re - t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_atBot_add_const_left _ _
        tendsto_neg_atTop_atBot).const_mul_atBot (by positivity))
    have h2 := (h1.const_mul ‖k‖).mul_const (1 + ‖l‖)
    rw [mul_zero, zero_mul] at h2
    obtain ⟨S₀, h3⟩ := eventually_atTop.1 ((h1.eventually_lt_const hε).and
      (h2.eventually_lt_const (lt_min hr F.short.radius_pos)))
    exact ⟨S₀, fun t ht => h3 t ht.le⟩
  have h1 (z : ℂ) (hz : S₀ < z.re) : ‖α z‖ * (1 + ‖l‖) < min r F.short.radius :=
    hαn z ▸ (hS₀ _ hz).2
  have h2 (z : ℂ) (hz : S₀ < z.re) : ‖α z‖ < min r F.short.radius :=
    (le_mul_of_one_le_right (norm_nonneg _) (by simp)).trans_lt (h1 z hz)
  refine ⟨S₀, α, contDiff_const.mul l.contDiff.cexp, fun z => ?_, fun z hz => ⟨?_,
    (h2 z hz).trans_le (min_le_left _ _), ?_⟩, fun p hp => ⟨fun h => ?_, ?_⟩⟩
  · refine congrArg (k * exp (2 * π / T * σ₀) * ·) (exp_eq_exp_iff_exists_int.2 ⟨m, ?_⟩)
    rw [hl, hl, F.short_period, hν, hm]
    simp
    ring
  · rw [hαn]
    positivity
  · rw [hα', norm_smul]
    refine lt_of_le_of_lt ?_ ((h1 z hz).trans_le (min_le_left _ _))
    gcongr
    simp
  · obtain ⟨⟨s, w⟩, hw, hsw⟩ := hsh p.2 (by
      rw [mem_plane_iff.1 h, norm_exp_time]
      exact (hS₀ _ hp).1)
    have h3 := (hpl ⟨p.1, s⟩ w hw).1 (by rwa [hsw])
    exact ⟨s, by rw [h3, hsw]⟩
  · rintro ⟨s, hs⟩
    have h3 := (hpl ⟨p.1, s⟩ _ ((h2 ⟨p.1, s⟩ hp).trans_le (min_le_right _ _))).2 rfl
    rwa [hs] at h3

/-- The integral of a two-form over the plane with the complex time `σ`. -/
def PlugField.planeIntegral {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (θ : MovingPath.PathForm M)
    (σ : ℂ) : ℝ :=
  ∫ w, θ.apply he (F.backMap (2 + I * σ, w))
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w => F.backMap (2 + I * σ, w)) w (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w => F.backMap (2 + I * σ, w)) w I)

/-- The point outside the plug with the complex time `σ₀ + x.2` and the place `x.1` on its page. -/
def PlugField.planeMap (σ₀ : ℂ) (x : ℂ × ℂ) : ℝ × M := F.backMap (2 + I * (σ₀ + x.2), x.1)

theorem PlugField.planeMap_zero (w : ℂ) : F.planeMap σ₀ (w, 0) = F.backMap (2 + I * σ₀, w) := by
  rw [planeMap, add_zero]

theorem PlugField.planeMap_eq (x : ℂ × ℂ) : F.planeMap σ₀ x =
    ((σ₀ + x.2).re - F.backHeight x.1, F.back (x.1, (σ₀ + x.2).im)) := F.backMap_eq _ _

/-- The coordinates of `planeMap`. -/
theorem PlugField.isBox_planeMap : IsBox (leftMul F.isFrame F.field)
    {x : ℂ × ℂ | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} (F.planeMap σ₀)
    fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  let A : ℂ × ℂ →L[ℝ] ℂ × ℂ := (I • ContinuousLinearMap.snd ℝ ℂ ℂ).prod (.fst ℝ ℂ ℂ)
  have hA (x : ℂ × ℂ) : HasFDerivAt (fun x : ℂ × ℂ => (2 + I * (σ₀ + x.2), x.1)) A x :=
    ((((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).const_add σ₀).const_mul I).const_add 2).prodMk
      hasFDerivAt_fst
  have hc : ContDiff ℝ ∞ fun x : ℂ × ℂ => (2 + I * (σ₀ + x.2), x.1) := by fun_prop
  have hm (x : ℂ × ℂ) : (2 : ℝ) - (2 + I * (σ₀ + x.2)).re = (σ₀ + x.2).im := by simp
  have hW : {x : ℂ × ℂ | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} =
      (fun x : ℂ × ℂ => (2 + I * (σ₀ + x.2), x.1)) ⁻¹'
        {x | (x.2, 2 - x.1.re) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} :=
    ext fun x => by simp only [mem_ofPred_eq, mem_preimage, hm]
  rw [hW]
  refine F.isBox_backMap.comp F.isOpen_backBox (F.isOpen_backBox.preimage hc.continuous)
    hc.contDiffOn (fun x _ y _ h => ?_) (fun x hx => hx) (fun x _ y z h => ?_) contDiffOn_const
    fun x _ a => ?_
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h2 (add_left_cancel (mul_left_cancel₀ I_ne_zero (add_left_cancel h1)))
  · rw [(hA x).fderiv] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h2 (mul_left_cancel₀ I_ne_zero h1)
  · rw [(hA x).fderiv]
    exact Prod.ext (mul_left_comm _ _ _) rfl

theorem PlugField.isComplexChart_planeMap : IsComplexChart F.isFrame (fun _ => F.field)
    {x : ℂ × ℂ | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} (F.planeMap σ₀)
    fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have hΦ := F.isBox_planeMap (σ₀ := σ₀)
  have hW : IsOpen {x : ℂ × ℂ | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} :=
    (F.back.isOpen_inter_preimage F.isClosed_handles.isOpen_compl).preimage (by fun_prop)
  refine ⟨hW, hΦ.contMDiffOn, contDiffOn_const, fun x hx a => ?_⟩
  have h1 := (hΦ.contMDiffOn.contMDiffAt (hW.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [← boxDeriv_eq_mfderiv h1, ← boxDeriv_eq_mfderiv h1]
  exact (hΦ.boxDeriv_apply x hx a).symm

variable (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2))
include hσ₀

/-- The points outside the plug with the complex time `σ₀` are not in the handles. -/
theorem PlugField.mem_back_source_of_mem (hT : 6 < T) (w : ℂ) :
    (w, σ₀.im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ := by
  have h1 : (w, σ₀.im) ∈ F.back.source := by
    rw [F.back_source]
    exact ⟨⟨by linarith [hσ₀.1], hσ₀.2⟩, fun h => absurd h (not_le.2 hσ₀.1)⟩
  refine ⟨h1, fun h => ?_⟩
  obtain ⟨t, ht, h2⟩ := F.winding_handles _ h
  have h3 := (F.winding_back _ h1).symm.trans h2
  have h4 : σ₀.im = t := eq_of_exp_eq (by linarith) (abs_lt.2 ⟨by linarith [hσ₀.1, ht.2],
    by linarith [hσ₀.2, ht.1]⟩) (h3.trans (by rw [ofReal_zero, zero_add]) :
      exp (2 * π / T * (F.backHeight w + σ₀.im * I)) = exp (2 * π / T * ((0 : ℝ) + t * I)))
  linarith [hσ₀.1, ht.2]

/-- The complex time is a coordinate across the planes. -/
theorem PlugField.boxQuaternion_planeMap (hT : 6 < T) (w b : ℂ) :
    boxQuaternion F.isFrame (F.planeMap σ₀) (w, 0) (0, b) =
      b.re + b.im • imQ (F.field (F.back (w, σ₀.im))) := by
  have h0 := (F.mem_back_source_of_mem hσ₀ hT w).1
  have h1 : (2 : ℝ) - (2 + I * (σ₀ + 0)).re = σ₀.im := by simp
  rw [← h1] at h0 ⊢
  have h2 := F.isProductAt_back _ h0
  have h3 : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.back
      (w, 2 - (2 + I * (σ₀ + 0)).re) :=
    (F.isSmoothChart_back.contMDiffOn.contMDiffAt
      (F.back.open_source.mem_nhds h0)).mdifferentiableAt (by simp)
  have h4 : HasFDerivAt (fun x : ℂ × ℂ => 2 + I * (σ₀ + x.2)) _ (w, 0) :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := (w, (0 : ℂ)))).const_add σ₀).const_mul I |>.const_add 2
  have h5 : boxDeriv (F.planeMap σ₀) (w, 0) = _ := boxDeriv_eq ((hasMFDerivAt_discMap
    (ζ := 2 + I * (σ₀ + 0)) (h2.contMDiffAt.mdifferentiableAt (by simp)) h3).comp (w, 0)
      (h4.hasMFDerivAt.prodMk (ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt))
  refine injective_tangentVector F.isFrame ((tangentVector_boxQuaternion (F.planeMap σ₀) _ _).trans
    ((DFunLike.congr_fun h5 (0, b)).trans ?_))
  let D : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.back (w, 2 - (2 + I * (σ₀ + 0)).re)
  let A : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F.backHeight w
  refine Prod.ext ?_ ?_
  · change (I * b).im - A 0 = _
    simp [tangentVector, imQ_re]
  · change D (0, -(I * b).re) = _
    have h6 : ((0 : ℂ), -(I * b).re) = b.im • ((0 : ℂ), (1 : ℝ)) := by simp
    have h7 : D (0, 1) = _ := h2.mfderiv_apply.trans (Fin.sum_univ_three _)
    have h8 (x y z : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℝ) :
        b.im • (k 0 • x + k 1 • y + k 2 • z) =
          (b.re + b.im • imQ k : ℍ[ℝ]).imI • x + (b.re + b.im • imQ k : ℍ[ℝ]).imJ • y +
            (b.re + b.im • imQ k : ℍ[ℝ]).imK • z := by
      simp [imQ_imI, imQ_imJ, imQ_imK, smul_smul]
    rw [h6, map_smul, h7]
    exact h8 _ _ _ _

/-- **The coordinates of a plane.** The linearised equation along it is that of Cauchy and
Riemann. -/
theorem PlugField.exists_isSurfaceChart_plane (hT : 6 < T) (R : ℝ) : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ},
      (∀ w ∈ ball 0 R, ∀ᶠ x in 𝓝 (F.backMap (2 + I * σ₀, w)),
        v x.1 x.2 = F.field x.2 ∧ ∀ k, e k x.2 = F.frame k x.2) →
      IsSurfaceChart he v K (ball 0 R) (fun w => F.backMap (2 + I * σ₀, w))
        (fun w => reCLM.smulRight 1 + imCLM.smulRight (imQ (F.field (F.back (w, σ₀.im)))))
        (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ) fun _ => 0 := by
  have hG := F.isComplexChart_planeMap (σ₀ := σ₀)
  have hΦ := F.isBox_planeMap (σ₀ := σ₀)
  set W : Set (ℂ × ℂ) := {x | (x.1, (σ₀ + x.2).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ}
  have hW0 (w : ℂ) : (w, 0) ∈ W := by
    change (w, (σ₀ + 0).im) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ
    rw [add_zero]
    exact F.mem_back_source_of_mem hσ₀ hT w
  have hQ : IsCompact ((fun w : ℂ => (w, (0 : ℂ))) '' closedBall 0 R) :=
    (isCompact_closedBall 0 R).image (by fun_prop)
  have hQW : (fun w : ℂ => (w, (0 : ℂ))) '' closedBall 0 R ⊆ W :=
    image_subset_iff.2 fun w _ => hW0 w
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_le_boxQuaternion (he := F.isFrame) hΦ hG.isOpen hQ hQW
  obtain ⟨K₂, hK₂⟩ := hQ.exists_bound_of_continuousOn (f := boxQuaternion F.isFrame (F.planeMap σ₀))
    ((continuousOn_boxQuaternion (he := F.isFrame) hG.isOpen hΦ.contMDiffOn).mono hQW)
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, fun {e he v} hv => ?_⟩
  have h1 := hG.isSurfaceChart (K := max 1 (max K₁ K₂)) (U := ball 0 R) isOpen_ball
    (fun w _ => hW0 w) (fun w _ w' _ h => congrArg Prod.fst (hΦ.injOn (hW0 w) (hW0 w') h))
    fun w hw a => ?_
  · refine IsSurfaceChart.congr_field (v := fun _ => F.field) (he := F.isFrame) (h1.congr
      fun w _ => ⟨(F.planeMap_zero w).symm, ?_, ?_, ?_, ?_⟩) hv
    · ext1 b
      refine Eq.trans ?_ (F.boxQuaternion_planeMap hσ₀ hT w b).symm
      simp [Algebra.smul_def]
    · ext1 b
      simp [curveLead]
    · ext1 b
      simp [curveTurn]
    · ext1 b
      simp [curveTerm]
  · have h3 := mem_image_of_mem (fun w : ℂ => (w, (0 : ℂ))) (ball_subset_closedBall hw)
    exact ⟨(hK₁ _ h3 a).trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
      (ContinuousLinearMap.le_of_opNorm_le _ (hK₂ _ h3) a).trans
        (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))⟩

/-- Far out the planes and the lines of the field stay apart. -/
private theorem PlugField.exists_le_far [CompactSpace M] (hct : closedBall 0 2 ⊆ c.target)
    (hT : 6 < T) (hTi : Irrational T) : ∃ k > 0, ∃ R : ℝ, ∀ w b : ℂ, R < ‖w‖ → ∀ h : ℍ[ℝ],
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w => F.backMap (2 + I * σ₀, w)) w (1 : ℂ) =
        tangentVector F.frame (F.backMap (2 + I * σ₀, w)) h →
      k ≤ (1 + ‖w‖) ^ 3 * ‖h + b.re + b.im • imQ (F.field (F.back (w, σ₀.im)))‖ ^ 2 := by
  obtain ⟨η, k, δ, hk, hδ, hδ1, hη, hη0, hη', -, hηF⟩ := F.exists_backMap_eq_tubeMap hct hT hTi
  obtain ⟨c₁, hc₁, δ₁, hδ₁, hδδ, hηb⟩ := exists_le_of_deriv_ne_zero hδ hη hη0 hη'
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine ⟨‖k‖ ^ 2 * c₁ / (16 * T ^ 2), by positivity, δ₁⁻¹, fun w b hw h hh => ?_⟩
  have hw1 : 0 < ‖w‖ := (inv_pos.2 hδ₁).trans hw
  have hw0 : w ≠ 0 := norm_pos_iff.1 hw1
  obtain ⟨q, hq⟩ : ∃ q, q = w⁻¹ := ⟨_, rfl⟩
  have hq0 : q ≠ 0 := hq ▸ inv_ne_zero hw0
  have hq1 : ‖q‖ < δ₁ := by
    rw [hq, norm_inv]
    exact inv_lt_of_inv_lt₀ hδ₁ hw
  obtain ⟨h1, h2, h3⟩ := hηb q hq0 hq1
  have hηq : η q ≠ 0 := norm_pos_iff.1 ((mul_pos hc₁ (norm_pos_iff.2 hq0)).trans_le h2)
  -- the time along the short orbit
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, exp (-(2 * π * Z₀)) = exp (-(2 * π * σ₀)) * η q := by
    refine ⟨-log (exp (-(2 * π * σ₀)) * η q) / (2 * π), ?_⟩
    rw [mul_div_cancel₀ _ hπ, neg_neg, exp_log (mul_ne_zero (exp_ne_zero _) hηq)]
  let Z (x : ℂ) : ℂ := Z₀ - log (η x⁻¹ / η q) / (2 * π)
  let u (x : ℂ) : ℂ := k * exp (2 * π * (σ₀ - Z x) / T)
  have hZw : Z w = Z₀ := by
    simp [Z, ← hq, hηq]
  have hηa := (hη q (mem_ball_zero_iff.2 (hq1.trans_le hδδ))).differentiableAt
  have hinv : ContinuousAt (fun x : ℂ => x⁻¹) w := continuousAt_inv₀ hw0
  obtain ⟨Z', hZ'⟩ : ∃ Z', Z' = q ^ 2 * deriv η q / (2 * π * η q) := ⟨_, rfl⟩
  have hZ : HasDerivAt Z Z' w := by
    have e1 : HasDerivAt η (deriv η q) w⁻¹ := hq ▸ hηa.hasDerivAt
    have e2 := (((e1.comp w (hasDerivAt_inv hw0)).div_const (η q)).clog (by
      simp [← hq, hηq])).div_const (2 * π : ℂ)
    refine (e2.const_sub Z₀).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [← hq, hZ', ← inv_pow, ← hq]
    field_simp
  have hu : HasDerivAt u (-(2 * π / T) * Z' * u w) w := by
    refine ((((hZ.const_sub σ₀).const_mul (2 * π : ℂ)).div_const (T : ℂ)).cexp.const_mul
      k).congr_deriv ?_
    simp only [u]
    ring
  have hev : ∀ᶠ x in 𝓝 w, ‖u x‖ < F.short.radius / 2 ∧
      F.backMap (2 + I * σ₀, x) = F.tubeMap (I * Z x, u x) := by
    have e1 : ContinuousAt (fun x => η x⁻¹) w :=
      ContinuousAt.comp (g := η) (hq ▸ hηa.continuousAt) hinv
    filter_upwards [isOpen_ne.mem_nhds hw0, hinv.norm.eventually_lt_const
      (show ‖w⁻¹‖ < δ from hq ▸ hq1.trans_le hδδ), e1.eventually_ne (hq ▸ hηq)] with x hx hx1 hx2
    have e2 := hηF σ₀ (Z x) x⁻¹ ⟨by linarith [hσ₀.1], hσ₀.2⟩ (inv_ne_zero hx) hx1 (by
      have e3 : -(2 * π * Z x) = -(2 * π * Z₀) + log (η x⁻¹ / η q) := by
        simp only [Z]
        field_simp
        ring
      rw [e3, exp_add, hZ₀, exp_log (div_ne_zero hx2 hηq)]
      field_simp)
    rwa [inv_inv] at e2
  -- the derivative in the tube
  let m : ℂ →L[ℝ] ℂ := (F.short.rotation 0 * I : ℂ) • ofRealCLM.comp imCLM
  let p (x : ℂ) : ℂ × ℂ := (Z x, exp (m (Z x)) * u x)
  have hp : HasFDerivAt p _ w := hZ.complexToReal_fderiv.prodMk
    (((m.hasFDerivAt.comp w hZ.complexToReal_fderiv).cexp).mul hu.complexToReal_fderiv)
  have hFp : (fun x => F.backMap (2 + I * σ₀, x)) =ᶠ[𝓝 w] fun x => F.short.lineBox (p x) := by
    filter_upwards [hev] with x hx
    have e1 : m (Z x) = (Z x).im * F.short.rotation 0 * I := by
      change F.short.rotation 0 * I * ((Z x).im : ℂ) = _
      ring
    rw [hx.2, tubeMap_eq, ← e1]
    rfl
  have hm (z : ℂ) : ‖exp (m z)‖ = 1 := by
    have e1 := norm_exp_ofReal_mul_I (F.short.rotation 0 * z.im)
    have e2 : m z = (F.short.rotation 0 * z.im : ℝ) * I := by
      change F.short.rotation 0 * I * (z.im : ℂ) = _
      push_cast
      ring
    rwa [e2]
  have hpr : ‖(p w).2‖ < F.short.radius := by
    rw [norm_mul, hm, one_mul]
    exact hev.self_of_nhds.1.trans (half_lt_self F.short.radius_pos)
  have hlb : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F.short.lineBox (p w) :=
    ((LinearTube.isBox_lineBox (he := F.isFrame) F.field_short (p w).1.im).contMDiffOn.contMDiffAt
      (((isOpen_lt continuous_snd.norm continuous_const).inter
        (isOpen_lt ((continuous_im.comp continuous_fst).sub continuous_const).abs
          continuous_const)).mem_nhds
            ⟨hpr, by simpa using half_pos F.short.period_pos⟩)).mdifferentiableAt (by simp)
  have hh' : h = boxQuaternion F.isFrame F.short.lineBox (p w) (fderiv ℝ p w 1) := by
    let A : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun w => F.backMap (2 + I * σ₀, w)) w
    let V (P : ℝ × M) : ℝ × EuclideanSpace ℝ (Fin 3) := tangentVector F.frame P h
    have e1 : A 1 = V (F.short.lineBox (p w)) := hh.trans (congrArg V hFp.self_of_nhds)
    have e2 := ((hlb.hasMFDerivAt.comp w
      hp.differentiableAt.hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq hFp).mfderiv
    have e3 : A 1 = boxDeriv F.short.lineBox (p w) (fderiv ℝ p w 1) :=
      (congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L 1) e2).trans
        (boxDeriv_eq_mfderiv hlb _).symm
    refine injective_tangentVector F.isFrame (e1.symm.trans (e3.trans ?_))
    exact (tangentVector_boxQuaternion (he := F.isFrame) _ _ _).symm
  rw [LinearTube.boxQuaternion_lineBox hpr] at hh'
  set N : ℂ := (fderiv ℝ p w 1).2 - (fderiv ℝ p w 1).1.im *
    flow (F.short.rotation (p w).1.im) (F.short.shear (p w).1.im) (p w).2
  have hN : N = exp (m (Z w)) * (-(2 * π / T) * Z' * u w) := by
    obtain ⟨j, hj⟩ := F.short_rotation
    have e1 : m Z' = F.short.rotation 0 * I * (Z'.im : ℂ) := rfl
    simp only [N, hp.fderiv, flow, F.short_shear, (hj _).trans (hj 0).symm]
    simp [p, e1]
    ring
  have hv : F.field (F.back (w, σ₀.im)) = ![1, 0, 0] := by
    have e1 := (congrArg Prod.snd (F.backMap_eq σ₀ w)).symm.trans
      (congrArg Prod.snd hFp.self_of_nhds)
    exact (congrArg F.field e1).trans (F.field_short _ hpr)
  have hN2 : ‖N‖ ^ 2 ≤ ‖h + b.re + b.im • imQ (F.field (F.back (w, σ₀.im)))‖ ^ 2 := by
    have e1 : h.imJ = N.re := congrArg (fun q : ℍ[ℝ] => q.imJ) hh'
    have e2 : h.imK = N.im := congrArg (fun q : ℍ[ℝ] => q.imK) hh'
    rw [hv, pow_two ‖(_ : ℍ[ℝ])‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
      Complex.sq_norm, normSq_apply]
    simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, e1, e2]
    nlinarith [sq_nonneg (h.re + b.re), sq_nonneg (h.imI + b.im)]
  -- the size of the derivative
  have hq2 : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have hZn : ‖q‖ ≤ 8 * π * ‖Z'‖ := by
    have e1 : ‖Z'‖ = ‖q‖ ^ 2 * ‖deriv η q‖ / (2 * π * ‖η q‖) := by
      rw [hZ', norm_div, norm_mul, norm_pow, norm_mul]
      congr
      simp [abs_of_pos Real.pi_pos]
    have e2 : 0 < ‖η q‖ := norm_pos_iff.2 hηq
    rw [e1, mul_div_assoc', le_div_iff₀ (by positivity)]
    have e3 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * π * ‖q‖)
    linarith
  have hun : ‖k‖ ^ 2 * ‖η q‖ ≤ ‖u w‖ ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * π * (σ₀.re - Z₀.re) := ⟨_, rfl⟩
    have e1 : η q = exp (2 * π * (σ₀ - Z₀)) := by
      refine mul_left_cancel₀ (exp_ne_zero (-(2 * π * σ₀))) (hZ₀.symm.trans ?_)
      rw [← exp_add]
      congr 1
      ring
    have e2 : ‖η q‖ = Real.exp t := by
      rw [e1, norm_exp, ht]
      simp
    have e3 : ‖u w‖ = ‖k‖ * Real.exp (t / T) := by
      simp only [u, hZw]
      rw [norm_mul, norm_exp, ht]
      congr 2
      have e4 : (2 * π * (σ₀ - Z₀) / T : ℂ) = ((2 * π / T : ℝ) : ℂ) * (σ₀ - Z₀) := by
        push_cast
        ring
      rw [e4, re_ofReal_mul, sub_re]
      ring
    rw [e2, Real.exp_le_one_iff] at h1
    rw [e3, e2, mul_pow, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    have e5 : ((2 : ℕ) : ℝ) * (t / T) = t * (2 / T) := by
      push_cast
      ring
    have e6 : 2 / T ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    rw [e5]
    nlinarith
  have hNn : ‖N‖ ^ 2 = (2 * π / T) ^ 2 * (‖Z'‖ ^ 2 * ‖u w‖ ^ 2) := by
    have e1 : ‖(2 * π / T : ℂ)‖ = 2 * π / T := by
      have e2 : (2 * π / T : ℂ) = ((2 * π / T : ℝ) : ℂ) := by push_cast; rfl
      rw [e2, norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hN, norm_mul, hm, one_mul, norm_mul, norm_mul, norm_neg, e1]
    ring
  have hwq : 1 ≤ (1 + ‖w‖) * ‖q‖ := by
    have e1 : ‖w‖ * ‖q‖ = 1 := by rw [hq, norm_inv, mul_inv_cancel₀ hw1.ne']
    linarith
  calc ‖k‖ ^ 2 * c₁ / (16 * T ^ 2)
      ≤ ((1 + ‖w‖) * ‖q‖) ^ 3 * (‖k‖ ^ 2 * c₁ / (16 * T ^ 2)) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hwq)
    _ = (1 + ‖w‖) ^ 3 * ((2 * π / T) ^ 2 * ((‖q‖ / (8 * π)) ^ 2 * (‖k‖ ^ 2 * (c₁ * ‖q‖)))) := by
        field_simp
        ring
    _ ≤ (1 + ‖w‖) ^ 3 * ((2 * π / T) ^ 2 * (‖Z'‖ ^ 2 * ‖u w‖ ^ 2)) := by
        gcongr
        · exact (div_le_iff₀' (by positivity)).2 hZn
        · exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hun
    _ = (1 + ‖w‖) ^ 3 * ‖N‖ ^ 2 := by rw [hNn]
    _ ≤ _ := mul_le_mul_of_nonneg_left hN2 (by positivity)

/-- **The planes and the directions along the orbits** stay apart, up to a power of the distance. -/
theorem PlugField.exists_le_plane [CompactSpace M] (hct : closedBall 0 2 ⊆ c.target)
    (hT : 6 < T) (hTi : Irrational T) : ∃ k > 0, ∀ w b : ℂ, ∀ h : ℍ[ℝ],
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun w => F.backMap (2 + I * σ₀, w)) w (1 : ℂ) =
        tangentVector F.frame (F.backMap (2 + I * σ₀, w)) h →
      k ≤ (1 + ‖w‖) ^ 3 * ‖h + b.re + b.im • imQ (F.field (F.back (w, σ₀.im)))‖ ^ 2 := by
  obtain ⟨k, hk, R, h1⟩ := F.exists_le_far hσ₀ hct hT hTi
  obtain ⟨K, hK, h2⟩ := F.exists_isSurfaceChart_plane hσ₀ hT (R + 1)
  have h3 := h2 (e := F.frame) (he := F.isFrame) (v := fun _ => F.field)
    fun w _ => .of_forall fun x => ⟨rfl, fun _ => rfl⟩
  have hK0 : 0 < K := one_pos.trans_le hK
  refine ⟨min k (K ^ 2)⁻¹, by positivity, fun w b h hh => ?_⟩
  obtain hw | hw := lt_or_ge R ‖w‖
  · exact (min_le_left _ _).trans (h1 w b hw h hh)
  have h4 := (h3.norm_le w (mem_ball_zero_iff.2 (by linarith)) 1 b h hh).1
  have h5 : h + (reCLM.smulRight (1 : ℍ[ℝ]) + imCLM.smulRight (imQ (F.field
      (F.back (w, σ₀.im))))) b = h + b.re + b.im • imQ (F.field (F.back (w, σ₀.im))) := by
    simp [Algebra.smul_def, add_assoc]
  rw [h5] at h4
  set x := ‖h + b.re + b.im • imQ (F.field (F.back (w, σ₀.im)))‖
  have h6 : 1 ≤ K * x := (by simp [Prod.norm_mk] : 1 ≤ ‖((1 : ℂ), b)‖).trans h4
  refine (min_le_right _ _).trans ?_
  have h7 : (K ^ 2)⁻¹ ≤ x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [one_le_pow₀ h6 (n := 2)]
  exact h7.trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg w])))

end SeibergWitten.HeegaardPlug

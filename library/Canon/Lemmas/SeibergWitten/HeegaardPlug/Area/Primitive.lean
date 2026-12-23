/-
One-forms without periods along the curves of a Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.Stab.AppendPointSmooth
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Local
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Turn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basic

/-!
# One-forms without periods

* `SeibergWitten.HeegaardPlug.IsPrimitive`: one-forms without periods along given curves that are a
  multiple of the standard one near the base point.
* `SeibergWitten.HeegaardPlug.IsPrimitive.isAreaPrimitive`: if its differential is positive off a
  disc, such a one-form is the primitive of an area form.
* `SeibergWitten.HeegaardPlug.exists_isPrimitive`: one with a nonnegative differential.
-/

open Filter Set Topology Metric FloerAnalysis.CPT HeegaardFloer Complex
open FurtherProofs.TautFoliation (arcIntegral)
open scoped Manifold ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The determinant of a linear map of the plane. -/
theorem planeDet_eq_det (D : ℂ →L[ℝ] ℂ) : planeDet D = D.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeDet]
  ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The smooth one-form `lam` has no periods along the curves of `Γ`, and near the disc `‖c‖ ≤ 1` it
is `t` times half the imaginary part of `q̄ dq` for `q = 1 / c`. -/
structure IsPrimitive (Γ : Set (Circle → S)) (c : OpenPartialHomeomorph S ℂ) (t : ℝ)
    (lam : S → ℂ →L[ℝ] ℝ) : Prop where
  isSmoothForm : IsSmoothForm lam
  formPullback_apply (w : ℂ) (hw : 1 < ‖w‖) (hw' : ‖w‖ < 2) (v : ℂ) :
    formPullback lam c.symm w v = t * (-(v / w).im / (2 * ‖w‖ ^ 2))
  arcIntegral_eq_zero (γ : Circle → S) (hγ : γ ∈ Γ) : arcIntegral γ (toForm lam) 0 (2 * π) = 0

variable {Γ : Set (Circle → S)} {c : OpenPartialHomeomorph S ℂ} {s t : ℝ}
  {lam mu : S → ℂ →L[ℝ] ℝ}

variable [RiemannSurface S]

/-- Sums of such one-forms. -/
theorem IsPrimitive.add (hΓ : ∀ γ ∈ Γ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ))
    (h : IsPrimitive Γ c s lam) (h' : IsPrimitive Γ c t mu) :
    IsPrimitive Γ c (s + t) (lam + mu) where
  isSmoothForm := fun e he => ((h.isSmoothForm e he).add (h'.isSmoothForm e he)).congr fun _ _ =>
    formPullback_add _ _
  formPullback_apply := fun w hw hw' v => by
    rw [formPullback_add, add_apply, h.formPullback_apply w hw hw', h'.formPullback_apply w hw hw',
      add_mul]
  arcIntegral_eq_zero := fun γ hγ => by
    have hi := fun {lam : S → ℂ →L[ℝ] ℝ} (h : IsSmoothForm lam) =>
      (FurtherProofs.TautFoliation.continuous_velocity (hΓ γ hγ)
        (isSmoothForm_toForm h)).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * π)
    refine (intervalIntegral.integral_add (hi h.isSmoothForm) (hi h'.isSmoothForm)).trans ?_
    exact (congrArg₂ (· + ·) (h.arcIntegral_eq_zero γ hγ) (h'.arcIntegral_eq_zero γ hγ)).trans
      (add_zero 0)

omit [RiemannSurface S] in
/-- Multiples of such one-forms. -/
theorem IsPrimitive.smul (h : IsPrimitive Γ c t lam) (s : ℝ) :
    IsPrimitive Γ c (s * t) (s • lam) where
  isSmoothForm := fun e he => ((h.isSmoothForm e he).const_smul s).congr fun _ _ =>
    formPullback_smul _ _ _
  formPullback_apply := fun w hw hw' v => by
    rw [formPullback_smul, smul_apply, h.formPullback_apply w hw hw', smul_eq_mul, mul_assoc]
  arcIntegral_eq_zero := fun γ hγ => by
    refine (intervalIntegral.integral_const_mul s _).trans ?_
    exact (congrArg (s * ·) (h.arcIntegral_eq_zero γ hγ)).trans (mul_zero s)

/-- A holomorphic chart preserves the orientation. -/
theorem planeDet_funJac_pos (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {p : S}
    (hp : p ∈ c.source) : 0 < planeDet (funJac c p) := by
  have hq := mem_chart_source ℂ p
  obtain ⟨h1, h2⟩ := SymmetricProductSpace.differentiableAt_and_deriv_ne_zero_of_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) hc hq hp
  have hp' : (chartAt ℂ p).symm (chartAt ℂ p p) ∈ c.source := by rwa [(chartAt ℂ p).left_inv hq]
  have h3 := funJac_comp_mapJac (FloerAnalysis.mem_maximalAtlas_real hc)
    ((contMDiffAt_chart_symm (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, ℂ)) (n := ∞) p)
      (mem_chart_target ℂ p)).mdifferentiableAt (by simp)) hp'
  rw [FloerAnalysis.mapJac_chartAt_symm_self, ContinuousLinearMap.comp_id,
    (chartAt ℂ p).left_inv hq, h1.fderiv_restrictScalars ℝ] at h3
  rw [h3, planeDet_eq_det]
  exact FloerAnalysis.det_restrictScalars_pos _ h2

/-- So does its inverse. -/
theorem planeDet_mapJac_pos (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w : ℂ}
    (hw : w ∈ c.target) : 0 < planeDet (mapJac c.symm w) := by
  have h1 := congrArg planeDet (mapJac_comp_funJac (FloerAnalysis.mem_maximalAtlas_real hc)
    (c.map_target hw))
  rw [planeDet_comp, planeDet_id, c.right_inv hw] at h1
  exact pos_of_mul_pos_left (h1 ▸ one_pos) (planeDet_funJac_pos hc (c.map_target hw)).le

/-- The differential of such a one-form near the base point. -/
theorem IsPrimitive.curl_mul (h : IsPrimitive Γ c t lam)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target) {w : ℂ}
    (hw : 1 < ‖w‖) (hw' : ‖w‖ < 2) :
    curl lam (c.symm w) * planeDet (mapJac c.symm w) = t / normSq w ^ 2 := by
  have h0 : 0 < normSq w := normSq_pos.2 fun h => by simp [h] at hw; linarith
  refine (planarCurl_formPullback_symm h.isSmoothForm (FloerAnalysis.mem_maximalAtlas_real hc)
    (hct (mem_closedBall_zero_iff.2 hw'.le))).symm.trans ?_
  have h1 : formPullback lam c.symm =ᶠ[𝓝 w] turnForm fun s => t * (1 / (2 * s ^ 2)) := by
    filter_upwards [continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hw hw')] with v hv
    ext1 u
    rw [h.formPullback_apply v hv.1 hv.2, ← turnForm_apply (g := fun s => 1 / (2 * s ^ 2)) rfl]
    simp [turnForm]
    ring
  have h2 : HasDerivAt (fun s : ℝ => t * (1 / (2 * s ^ 2))) (-t / normSq w ^ 3) (normSq w) := by
    have h3 := ((((hasDerivAt_pow 2 (normSq w)).const_mul 2).inv (by positivity)).const_mul t)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => by simp)
    field_simp
    ring
  rw [planarCurl_congr h1, planarCurl_turnForm h2]
  field_simp
  ring

/-- A one-form without periods whose differential is positive off a small disc is the primitive of
an area form. -/
theorem IsPrimitive.isAreaPrimitive {d : ℕ} {a b : Fin d → Circle → S}
    (h : IsPrimitive (range a ∪ range b) c t lam) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S)
    (hct : closedBall 0 2 ⊆ c.target) (hpos : ∀ p ∉ c.symm '' ball 0 (3 / 2), 0 < curl lam p) :
    IsAreaPrimitive a b c (toForm (t⁻¹ • lam)) := by
  have hnear : ∀ {t lam}, IsPrimitive (range a ∪ range b) c t lam → ∀ {w : ℂ}, 1 < ‖w‖ → ‖w‖ < 2 →
      (0 < curl lam (c.symm w) ↔ 0 < t) := fun h w hw hw' => by
    have h0 : 0 < normSq w := normSq_pos.2 fun h => by simp [h] at hw; linarith
    rw [← mul_pos_iff_of_pos_right (planeDet_mapJac_pos hc
      (hct (mem_closedBall_zero_iff.2 hw'.le))), h.curl_mul hc hct hw hw']
    exact div_pos_iff_of_pos_right (by positivity)
  have ht : 0 < t := by
    have hn : ‖(7 / 4 : ℂ)‖ = 7 / 4 := by norm_num
    refine (hnear h (w := 7 / 4) (by rw [hn]; norm_num) (by rw [hn]; norm_num)).1
      (hpos _ fun ⟨w, hw, he⟩ => ?_)
    have hw' := mem_ball_zero_iff.1 hw
    rw [c.symm.injOn (hct (mem_closedBall_zero_iff.2 (by linarith)))
      (hct (mem_closedBall_zero_iff.2 (by rw [hn]; norm_num))) he, hn] at hw'
    norm_num at hw'
  have h1 := h.smul t⁻¹
  rw [inv_mul_cancel₀ ht.ne'] at h1
  refine ⟨isSmoothForm_toForm h1.isSmoothForm, fun p hp v hv => ?_, fun w hw hw' v => ?_,
    fun i => h1.arcIntegral_eq_zero _ (.inl ⟨i, rfl⟩),
    fun i => h1.arcIntegral_eq_zero _ (.inr ⟨i, rfl⟩)⟩
  · have h2 : 0 < curl (t⁻¹ • lam) p := by
      by_cases hp' : p ∈ c.symm '' ball 0 (3 / 2)
      · obtain ⟨w, hw, rfl⟩ := hp'
        have hw' := mem_ball_zero_iff.1 hw
        refine (hnear h1 ?_ (by linarith)).2 one_pos
        exact not_le.1 fun h => hp ⟨w, mem_closedBall_zero_iff.2 h, rfl⟩
      · rw [curl_smul h.isSmoothForm]
        exact mul_pos (inv_pos.2 ht) (hpos p hp')
    rw [extDeriv_toForm h1.isSmoothForm]
    refine mul_pos h2 ((normSq_pos.2 hv).trans_eq ?_)
    refine Eq.trans ?_ (Manifold.ScalePlane.areaTwoForm_apply v (I * v)).symm
    simp [normSq_apply]
  · refine (h1.formPullback_apply w hw hw' v).trans (one_mul _)

/-- The differentials of the one-forms without periods. -/
def exactForms (hΓ : ∀ γ ∈ Γ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ))
    (c : OpenPartialHomeomorph S ℂ) : Submodule ℝ (S → ℝ) where
  carrier := {k | ∃ t lam, IsPrimitive Γ c t lam ∧ curl lam = k}
  zero_mem' := by
    have h0 : IsSmoothForm (0 : S → ℂ →L[ℝ] ℝ) := fun e _ =>
      (contDiffOn_const (c := (0 : ℂ →L[ℝ] ℝ))).congr fun _ _ => ContinuousLinearMap.zero_comp _
    have h1 : curl (0 : S → ℂ →L[ℝ] ℝ) = 0 := by
      have := curl_smul h0 0
      rwa [zero_smul, zero_smul] at this
    refine ⟨0, 0, ⟨h0, fun w _ _ v => by simp [formPullback], fun γ _ => ?_⟩, h1⟩
    exact intervalIntegral.integral_zero
  add_mem' := by
    rintro _ _ ⟨s, lam, h, rfl⟩ ⟨t, mu, h', rfl⟩
    exact ⟨_, _, h.add hΓ h', curl_add h.isSmoothForm h'.isSmoothForm⟩
  smul_mem' := by
    rintro r _ ⟨t, lam, h, rfl⟩
    exact ⟨_, _, h.smul r, curl_smul h.isSmoothForm r⟩

/-- A one-form of compact support in a chart that does not meet the disc. -/
theorem isPrimitive_localForm {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ S) {K : Set ℂ} (hK : IsCompact K)
    (hKt : K ⊆ φ.target) {L : ℂ → ℂ →L[ℝ] ℝ} (hL : ContDiff ℝ ∞ L)
    (hL0 : ∀ w ∉ K, L w = 0) (hd : Disjoint (φ.symm '' K) (c.symm '' closedBall 0 2))
    (hp : ∀ γ ∈ Γ, arcIntegral γ (toForm (localForm φ L)) 0 (2 * π) = 0) :
    IsPrimitive Γ c 0 (localForm φ L) := by
  refine ⟨isSmoothForm_localForm hφ hK hKt hL hL0, fun w hw hw' v => ?_, hp⟩
  have h1 : c.symm w ∉ φ.symm '' K := fun h =>
    disjoint_left.1 hd h ⟨w, mem_closedBall_zero_iff.2 hw'.le, rfl⟩
  simp [formPullback, localForm_eq_zero hL0 h1]

/-- The primitive of the area form near the base point, cut off. -/
theorem exists_isPrimitive (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {R : ℝ} (hR : 2 < R)
    (hRt : closedBall 0 R ⊆ c.target)
    (hΓ : ∀ γ ∈ Γ, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ))
    (hΓR : ∀ γ ∈ Γ, Disjoint (range γ) (c.symm '' closedBall 0 R)) :
    ∃ lam, IsPrimitive Γ c 1 lam ∧ (∀ p ∉ c.symm '' ball 0 (3 / 2), 0 ≤ curl lam p) ∧
      ∀ w, 3 / 2 ≤ ‖w‖ → ‖w‖ < R → 0 < curl lam (c.symm w) := by
  have hc' := FloerAnalysis.mem_maximalAtlas_real hc
  obtain ⟨g, g', hg, hgd, hg1, hg0, hg2, hg3⟩ := exists_cutoff (T := R ^ 2) (by nlinarith)
  have hK : IsCompact (closedBall (0 : ℂ) R) := isCompact_closedBall _ _
  have hM := contDiff_turnForm hg
  have hM0 : ∀ w ∉ closedBall (0 : ℂ) R, turnForm g w = 0 := fun w hw => by
    have h1 : R < ‖w‖ := by simpa using hw
    have h2 : g (normSq w) = 0 := hg0 _ (by rw [normSq_eq_norm_sq]; gcongr)
    simp [turnForm, h2]
  have hcurl : curl (localForm c (turnForm g)) = localDensity c fun w =>
      -2 * (g (normSq w) + normSq w * g' (normSq w)) := by
    rw [curl_localForm hc' hK hRt hM hM0]
    exact congrArg _ (funext fun w => planarCurl_turnForm (hgd _))
  refine ⟨localForm c (turnForm g), ⟨isSmoothForm_localForm hc' hK hRt hM hM0,
    fun w hw hw' v => ?_, fun γ hγ => ?_⟩, fun p hp => ?_, fun w hw hw' => ?_⟩
  · have hwt : w ∈ c.target := hRt (mem_closedBall_zero_iff.2 (by linarith))
    have h1 : c ∘ c.symm =ᶠ[𝓝 w] id :=
      eventually_of_mem (c.open_target.mem_nhds hwt) fun v hv => c.right_inv hv
    have h2 : 1 < normSq w := by rw [normSq_eq_norm_sq]; nlinarith
    have h3 : normSq w < 4 := by rw [normSq_eq_norm_sq]; nlinarith
    rw [formPullback_localForm hc' ((contMDiffAt_chart_symm hc' hwt).mdifferentiableAt (by simp))
      (c.map_target hwt), h1.fderiv_eq, fderiv_id, ContinuousLinearMap.comp_id,
      c.right_inv hwt, turnForm_apply (hg1 _ h2.le h3.le), one_mul]
  · refine arcIntegral_localForm_eq_zero (P := 0) (l := 0) hc' (hΓ γ hγ) hK hRt hM hM0
      (differentiable_const (0 : ℝ)) (fun _ _ => rfl) fun p hp hpγ => ⟨rfl, fun v _ => ?_⟩
    rw [hM0 _ fun h => disjoint_left.1 (hΓR γ hγ) hpγ ⟨_, h, c.left_inv hp⟩]
    simp
  · by_cases hps : p ∈ c.source
    · have h1 : 3 / 2 ≤ ‖c p‖ := not_lt.1 fun h =>
        hp ⟨c p, mem_ball_zero_iff.2 h, c.left_inv hps⟩
      have h2 : 1 < normSq (c p) := by rw [normSq_eq_norm_sq]; nlinarith
      rw [hcurl, localDensity, indicator_of_mem hps]
      exact mul_nonneg (by linarith [hg2 _ h2]) (planeDet_funJac_pos hc hps).le
    · rw [hcurl, localDensity, indicator_of_notMem hps]
  · have hwt : w ∈ c.target := hRt (mem_closedBall_zero_iff.2 hw'.le)
    have h2 : 1 < normSq w := by rw [normSq_eq_norm_sq]; nlinarith
    have h3 : normSq w < R ^ 2 := by rw [normSq_eq_norm_sq]; gcongr
    rw [hcurl, localDensity, indicator_of_mem (c.map_target hwt), c.right_inv hwt]
    exact mul_pos (by linarith [hg3 _ h2 h3]) (planeDet_funJac_pos hc (c.map_target hwt))

end SeibergWitten.HeegaardPlug

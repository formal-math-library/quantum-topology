import Canon.Lemmas.Port.Topology.JacobianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Separation.Basic

/-!
# The degree obstruction in a real vector space

A continuous self-map of a finite-dimensional real vector space that is the identity outside a
compact set has degree one. We use the following consequences: such a map has a zero, and if
outside the origin it has none and near the origin it is linear, that linear map has positive
determinant.
-/

noncomputable section

open MeasureTheory Filter Metric Set Function
open scoped Topology ContDiff

namespace Port

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Jacobian of a map acting on each coordinate is the product of the derivatives. -/
lemma det_fderiv_comp_apply {B : ℝ → ℝ} (hB : Differentiable ℝ B) (v : ι → ℝ) :
    (fderiv ℝ (fun w i ↦ B (w i)) v).det = ∏ i, deriv B (v i) := by
  rw [det_fderiv_eq_det_gradientMatrix (by fun_prop), ← Matrix.det_diagonal]
  congr 1
  ext i k
  have h := ((hB (v i)).hasDerivAt.comp_hasFDerivAt v (hasFDerivAt_apply (𝕜 := ℝ) i v)).fderiv
  simp only [gradientMatrix]
  rw [show (fun y : ι → ℝ ↦ B (y i)) = B ∘ (fun y ↦ y i) from rfl, h]
  rcases eq_or_ne i k with rfl | hik
  · simp
  · simp [hik]

/-- A map fixed at infinity without zeros off a closed set has positive Jacobian somewhere near it. -/
lemma exists_mem_det_fderiv_pos {G : (ι → ℝ) → ι → ℝ} (hG : Continuous G)
    (hid : ∀ᶠ x in cocompact (ι → ℝ), G x = x) {A U : Set (ι → ℝ)} (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hsmooth : ContDiffOn ℝ ∞ G U) (hne : ∀ x, x ∉ A → G x ≠ 0) :
    ∃ x ∈ U, 0 < (fderiv ℝ G x).det := by
  by_contra! hneg
  obtain ⟨R, hR⟩ := (Filter.hasBasis_cocompact.eventually_iff.1 hid).imp fun K hK ↦ hK
  obtain ⟨hRc, hR⟩ := hR
  obtain ⟨r, hr⟩ := hRc.isBounded.subset_ball (0 : ι → ℝ)
  obtain ⟨V, hV, hAV, hVU⟩ := normal_exists_closure_subset hA hU hAU
  have hbig : ∀ x, r < ‖x‖ → G x = x := fun x hx ↦ hR fun hxK ↦ by
    have := mem_ball_zero_iff.1 (hr hxK); linarith
  -- a lower bound for `‖G‖` off `V`
  set r₂ := max r 0 + 2 with hr₂
  obtain ⟨c, hc, hclow⟩ : ∃ c > 0, ∀ x, x ∉ V → ‖x‖ ≤ r₂ → c ≤ ‖G x‖ := by
    rcases (closedBall (0 : ι → ℝ) r₂ \ V).eq_empty_or_nonempty with he | hne'
    · refine ⟨1, one_pos, fun x hx hxr ↦ ?_⟩
      have : x ∈ closedBall (0 : ι → ℝ) r₂ \ V := ⟨mem_closedBall_zero_iff.2 hxr, hx⟩
      simp [he] at this
    · obtain ⟨x₀, hx₀, hmin⟩ := ((isCompact_closedBall (0 : ι → ℝ) r₂).diff hV).exists_isMinOn
        hne' hG.norm.continuousOn
      exact ⟨‖G x₀‖, norm_pos_iff.2 (hne x₀ fun h ↦ hx₀.2 (hAV h)),
        fun x hx hxr ↦ hmin ⟨mem_closedBall_zero_iff.2 hxr, hx⟩⟩
  set c' := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  have hfU : ContDiffOn ℝ ∞ G (U ∪ {x | r₂ - 1 < ‖x‖}) := by
    rintro x (hx | hx)
    · exact (hsmooth.contDiffAt (hU.mem_nhds hx)).contDiffWithinAt
    · refine (contDiffAt_id.congr_of_eventuallyEq ?_).contDiffWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
      exact hbig y (by linarith [le_max_left r 0, show r₂ - 1 < ‖y‖ from hy])
  have hopen : IsOpen (U ∪ {x : ι → ℝ | r₂ - 1 < ‖x‖}) :=
    hU.union (isOpen_lt continuous_const continuous_norm)
  obtain ⟨g, hg, happrox, heq, -⟩ := hG.exists_contDiff_approx_and_eqOn ⊤
    (ε := fun _ ↦ c' / 2) continuous_const (fun _ ↦ half_pos hc'0)
    (S := closure V ∪ {x | r₂ ≤ ‖x‖})
    (isClosed_closure.union (isClosed_le continuous_const continuous_norm))
    (hopen.mem_nhdsSet.2 (union_subset_union hVU fun x (hx : r₂ ≤ ‖x‖) ↦ by
      show r₂ - 1 < ‖x‖
      linarith)) hfU
  -- a ramp in each coordinate
  set δ := c' / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  set B : ℝ → ℝ := fun t ↦ Real.smoothTransition ((t + δ) / (2 * δ)) with hBdef
  have hB : ContDiff ℝ ∞ B := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hBd : Differentiable ℝ B := hB.differentiable (by simp)
  have hB0 : ∀ t, 0 ≤ deriv B t := fun t ↦
    (Real.smoothTransition.monotone.comp fun a b hab ↦ by
      show (a + δ) / (2 * δ) ≤ (b + δ) / (2 * δ)
      gcongr).deriv_nonneg
  have hBout : ∀ t, δ < |t| → deriv B t = 0 := by
    intro t ht
    rcases lt_abs.1 ht with h | h
    · have : B =ᶠ[𝓝 t] fun _ ↦ 1 := by
        filter_upwards [eventually_gt_nhds h] with s hs
        exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by positivity)]; linarith)
      rw [this.deriv_eq, deriv_const]
    · have : B =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds (show t < -δ by linarith)] with s hs
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
      rw [this.deriv_eq, deriv_const]
  obtain ⟨t₀, ht₀⟩ : ∃ t, deriv B t ≠ 0 := by
    by_contra! h
    have := is_const_of_deriv_eq_zero hBd h (-δ) δ
    simp [B, show (δ + δ) / (2 * δ) = 1 by field_simp; ring] at this
  set φ : (ι → ℝ) → ℝ := fun v ↦ ∏ i, deriv B (v i) with hφ
  have hφ0 : ∀ v, 0 ≤ φ v := fun v ↦ Finset.prod_nonneg fun i _ ↦ hB0 _
  have hφout : ∀ v, δ < ‖v‖ → φ v = 0 := by
    intro v hv
    obtain ⟨i, hi⟩ : ∃ i, δ < |v i| := by
      by_contra! h
      exact absurd ((pi_norm_le_iff_of_nonneg hδ0.le).2 h) (not_le.2 hv)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hBout _ hi)
  have hφc : Continuous φ := continuous_finsetProd _ fun i _ ↦
    (hB.continuous_deriv (by simp)).comp (continuous_apply i)
  have hφsupp : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall 0 δ)
    fun v hv ↦ hφout v (by simpa using hv)
  have hpos : 0 < ∫ v, φ v :=
    hφc.integral_pos_of_hasCompactSupport_nonneg_nonzero hφsupp hφ0 (x := fun _ ↦ t₀)
      (Finset.prod_ne_zero_iff.2 fun _ _ ↦ ht₀)
  let ψ : (ι → ℝ) → ι → ℝ := fun w i ↦ B (w i)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_pi.2 fun i ↦ hB.comp (contDiff_apply ℝ ℝ i)
  have hψdet : ∀ v, (fderiv ℝ ψ v).det = φ v := fun v ↦ det_fderiv_comp_apply hBd v
  have hdet : ∀ x, (fderiv ℝ (ψ ∘ g) x).det = φ (g x) * (fderiv ℝ g x).det := by
    intro x
    rw [fderiv_comp x (hψ.differentiable (by simp) _) (hg.differentiable (by simp) _),
      ← hψdet, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  have hle : ∀ x, (fderiv ℝ (ψ ∘ g) x).det ≤ 0 := by
    intro x
    rw [hdet]
    by_cases hx : x ∈ V
    · have hev : g =ᶠ[𝓝 x] G := by
        filter_upwards [hV.mem_nhds hx] with y hy using heq (Or.inl (subset_closure hy))
      rw [hev.fderiv_eq]
      exact mul_nonpos_of_nonneg_of_nonpos (hφ0 _) (hneg x (hVU (subset_closure hx)))
    · rw [hφout, zero_mul]
      by_cases hxr : ‖x‖ ≤ r₂
      · have h1 := hclow x hx hxr
        have h2 := happrox x
        rw [dist_eq_norm] at h2
        have h3 := norm_sub_norm_le (G x) (g x)
        rw [norm_sub_rev] at h3
        linarith [min_le_left c 1]
      · have : g x = x := (heq (Or.inr (not_le.1 hxr).le)).trans
          (hbig x (by linarith [not_le.1 hxr, le_max_left r 0]))
        rw [this]
        linarith [min_le_right c 1, le_max_right r 0, not_le.1 hxr]
  have hH : HasCompactSupport (ψ ∘ g - ψ) := by
    refine HasCompactSupport.intro (isCompact_closedBall 0 r₂) fun x hx ↦ ?_
    have hxr : r₂ < ‖x‖ := by simpa using hx
    have : g x = x := (heq (Or.inr hxr.le)).trans (hbig x (by linarith [le_max_left r 0]))
    simp [this]
  have h0 := integral_det_fderiv_add_sub_eq_zero (H := ψ ∘ g - ψ)
    (hψ.of_le (WithTop.coe_le_coe.2 le_top))
    (((hψ.comp hg).sub hψ).of_le (WithTop.coe_le_coe.2 le_top)) hH
  rw [add_sub_cancel] at h0
  simp only [hψdet] at h0
  have hcont : Continuous fun x ↦ (fderiv ℝ (ψ ∘ g) x).det :=
    ContinuousLinearMap.continuous_det.comp ((hψ.comp hg).continuous_fderiv (by simp))
  have hint : Integrable fun x ↦ (fderiv ℝ (ψ ∘ g) x).det - φ x := by
    refine (hcont.sub hφc).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall 0 r₂) fun x hx ↦ ?_)
    have hxr : r₂ < ‖x‖ := by simpa using hx
    have : ψ ∘ g =ᶠ[𝓝 x] ψ := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hxr] with y hy
      simp [(heq (Or.inr (le_of_lt hy))).trans (hbig y (by linarith [le_max_left r 0, show r₂ < ‖y‖ from hy]))]
    simp [this.fderiv_eq, hψdet]
  have := integral_mono hint (hφc.integrable_of_hasCompactSupport hφsupp).neg
    fun x ↦ by simp only [Pi.neg_apply]; linarith [hle x]
  simp only [Pi.neg_apply, integral_neg, h0] at this
  linarith

end Pi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : E → E}

/-- A continuous map equal to the identity outside a compact set that is smooth with non-positive
Jacobian near its zeros does not exist. -/
theorem exists_mem_det_fderiv_pos_of_eventually_eq_id (hG : Continuous G)
    (hid : ∀ᶠ x in cocompact E, G x = x) {A U : Set E} (hA : IsClosed A) (hU : IsOpen U)
    (hAU : A ⊆ U) (hsmooth : ContDiffOn ℝ ∞ G U) (hne : ∀ x, x ∉ A → G x ≠ 0) :
    ∃ x ∈ U, 0 < (fderiv ℝ G x).det := by
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨y, hy, hpos⟩ := exists_mem_det_fderiv_pos (G := e ∘ G ∘ e.symm)
    (e.continuous.comp (hG.comp e.symm.continuous))
    ((e.symm.toHomeomorph.isClosedEmbedding.tendsto_cocompact.eventually hid).mono
      fun x hx ↦ by simpa using congrArg e hx)
    (hA.preimage e.symm.continuous) (hU.preimage e.symm.continuous) (preimage_mono hAU)
    (e.contDiff.comp_contDiffOn (hsmooth.comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _)))
    (fun x hx h ↦ hne _ hx (e.injective (by simpa using h)))
  refine ⟨e.symm y, hy, ?_⟩
  have hd : DifferentiableAt ℝ G (e.symm y) :=
    (hsmooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv] at hpos
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp] at hpos
  refine lt_of_lt_of_eq hpos ?_
  exact LinearMap.det_conj _ e.toLinearEquiv

/-- A continuous map that is the identity outside a compact set has a zero. -/
theorem exists_eq_zero_of_eventually_eq_id (hG : Continuous G)
    (hid : ∀ᶠ x in cocompact E, G x = x) : ∃ x, G x = 0 := by
  by_contra! h
  obtain ⟨x, hx, -⟩ := exists_mem_det_fderiv_pos_of_eventually_eq_id hG hid isClosed_empty
    isOpen_empty Subset.rfl contDiffOn_empty fun x _ ↦ h x
  exact hx

/-- If a continuous map is the identity outside a compact set, linear near the origin and nowhere
zero off the origin, then the linear map has positive determinant. -/
theorem det_pos_of_eventually_eq_id (hG : Continuous G) (hid : ∀ᶠ x in cocompact E, G x = x)
    {L : E →L[ℝ] E} (hL : G =ᶠ[𝓝 0] L) (hne : ∀ x, x ≠ 0 → G x ≠ 0) : 0 < L.det := by
  obtain ⟨U, hUsub, hU, h0⟩ := _root_.mem_nhds_iff.1 hL
  obtain ⟨x, hx, hpos⟩ := exists_mem_det_fderiv_pos_of_eventually_eq_id hG hid isClosed_singleton
    hU (singleton_subset_iff.2 h0) (L.contDiff.contDiffOn.congr fun x hx ↦ hUsub hx)
    fun x hx ↦ hne x hx
  rwa [Filter.EventuallyEq.fderiv_eq ((hU.mem_nhds hx |> eventually_of_mem) fun y hy ↦ hUsub hy),
    L.fderiv] at hpos

end Port

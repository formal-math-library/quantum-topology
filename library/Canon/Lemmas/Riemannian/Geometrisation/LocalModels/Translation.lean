/-
The translations along a split real factor are smooth.
-/
import Canon.Lemmas.Riemannian.Surgery.NonnegCurved.SmoothSplitting
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Translations along a split factor

If the distance of a Riemannian manifold splits off a real factor `b` with projection `P`, the
translations that add a constant to `b` and keep `P` form a smooth action of the real line
(`LocalModels.exists_smooth_translation`): for a short time they are the exponential map of a
multiple of the gradient of `b`.
-/

open Set Filter Bundle Metric Topology
open scoped ContDiff Manifold ENNReal

set_option maxSynthPendingDepth 3

namespace LocalModels

open Riemannian Riemannian.AdmitsCompleteMetricWithCurvatureIn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A function of vanishing Hessian is affine along radial geodesics. -/
theorem eq_add_fderiv_of_hess_eq_zero {G : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {f : E → ℝ}
    {p₀ p v : E} {r : ℝ} {Ex Lg : E × E → E} (hE : IsExpNear G U p₀ r Ex Lg) (hG : IsMetricOn G U)
    (hf : ContDiffOn ℝ ∞ f U)
    (hh : ∀ z ∈ U, ∀ u w, fderiv ℝ (fderiv ℝ f) z u w = fderiv ℝ f z (christoffel G z u w))
    (hp : p ∈ ball p₀ r) (hv : v ∈ ball (0 : E) r) :
    f (Ex (p, v)) = f p + fderiv ℝ f p v := by
  set c : ℝ → E := fun t => Ex (p, t • v) with hcdef
  have hc := hE.geodesic p hp v
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • v ∈ ball (0 : E) r := fun t ht => by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt hv
  have hc0 : c 0 = p := by simp [hcdef, hE.map_zero p hp]
  have hd0 : deriv c 0 = v := hE.deriv_zero p hp v
  have h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t => fderiv ℝ f (c t) (deriv c t)) 0 t := by
    intro t ht
    have hz := hc.mem t (hmem t ht)
    have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (c t)) (c t) :=
      (((hf.contDiffAt (hG.isOpen.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    refine ((hd2.comp_hasDerivAt t (hc.hasDerivAt t (hmem t ht))).clm_apply
      (hc.hasDerivAt_deriv t (hmem t ht))).congr_deriv ?_
    simp only [Function.comp_apply, map_neg]
    rw [hh _ hz]
    exact add_neg_cancel _
  have hconst := constant_of_has_deriv_right_zero
    (fun t ht => (h2 t ht).continuousAt.continuousWithinAt)
    fun t ht => (h2 t (Ico_subset_Icc_self ht)).hasDerivWithinAt
  have h3 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun t => f (c t) - t * fderiv ℝ f p v) 0 t := fun t ht => by
    have h1 := ((hf.contDiffAt (hG.isOpen.mem_nhds (hc.mem t (hmem t ht)))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hc.hasDerivAt t (hmem t ht))
    refine (h1.sub ((hasDerivAt_id t).mul_const (fderiv ℝ f p v))).congr_deriv ?_
    rw [one_mul, sub_eq_zero]
    have := hconst t ht
    rwa [hc0, hd0] at this
  have h4 := constant_of_has_deriv_right_zero
    (fun t ht => (h3 t ht).continuousAt.continuousWithinAt)
    (fun t ht => (h3 t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.2 zero_le_one)
  rw [one_mul, zero_mul, sub_zero, hc0, hcdef] at h4
  simp only [one_smul] at h4
  linarith

variable {Y : Type*} [MetricSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : Y => TangentSpace 𝓘(ℝ, E) x))
  {b : Y → ℝ} {P : Y → Y}

/-- **The translations along a split real factor are smooth.** -/
theorem exists_smooth_translation
    (hd : letI : RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      ∀ x y : Y, Manifold.riemannianEDist 𝓘(ℝ, E) x y = ENNReal.ofReal (dist x y))
    (hsq : ∀ x y, dist x y ^ 2 = (b x - b y) ^ 2 + dist (P x) (P y) ^ 2)
    (hsurj : ∀ x u, ∃ y, b y = u ∧ P y = P x) :
    ∃ T : ℝ → Y → Y, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (fun q : ℝ × Y => T q.1 q.2) ∧
      ∀ s y, b (T s y) = b y + s ∧ P (T s y) = P y := by
  let _ : RiemannianBundle (fun x : Y => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  choose T hTb hTP using fun (s : ℝ) (y : Y) => hsurj y (b y + s)
  refine ⟨T, ?_, fun s y => ⟨hTb s y, hTP s y⟩⟩
  have hext : ∀ {x y : Y}, b x = b y → P x = P y → x = y := fun {x y} h1 h2 => by
    rw [← dist_eq_zero, ← sq_eq_zero_iff, hsq, h1, h2]
    simp
  have hdist : ∀ s t y, dist (T s y) (T t y) = |s - t| := fun s t y => by
    refine (pow_left_inj₀ dist_nonneg (abs_nonneg _) two_ne_zero).1 ?_
    rw [hsq, hTb, hTb, hTP, hTP, dist_self, sq_abs]
    ring
  have hT0 : ∀ y, T 0 y = y := fun y => hext (by rw [hTb, add_zero]) (hTP 0 y)
  have hadd : ∀ s t y, T (s + t) y = T s (T t y) := fun s t y =>
    hext (by rw [hTb, hTb, hTb]; ring) (by rw [hTP, hTP, hTP])
  set F : ℝ × Y → Y := fun q => T q.1 q.2
  have local_ : ∀ z : Y, ∀ᶠ q in 𝓝 ((0 : ℝ), z),
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F q := by
    intro z
    set e := chartAt E z
    have he : e ∈ atlas E Y := chart_mem_atlas E _
    have hze : z ∈ e.source := mem_chart_source E _
    have hem : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Y := IsManifold.subset_maximalAtlas he
    have hG := isMetricOn_chartMetric g he
    set G := chartMetric g.inner e
    set f := b ∘ e.symm
    have hf : ContDiffOn ℝ ∞ f e.target := contMDiffOn_iff_contDiffOn.1
      ((contMDiff_of_splitting g hd hsq hsurj).comp_contMDiffOn
        (contMDiffOn_symm_of_mem_maximalAtlas hem))
    obtain ⟨r, Ex, Lg, hX⟩ := exists_isExpNear hG (e.map_source hze)
    let V : E → E := fun p => ContinuousLinearMap.inverse (G p) (fderiv ℝ f p)
    have hVs : ContDiffOn ℝ ∞ V (ball (e z) r) := fun p hp => by
      have hp' := hX.ball_subset hp
      exact (((hG.isInvertible hp').contDiffAt_map_inverse.comp p (hG.contDiffAt hp')).clm_apply
        ((hf.contDiffAt (e.open_target.mem_nhds hp')).fderiv_right (by simp))).contDiffWithinAt
    have hV : ∀ p ∈ ball (e z) r, G p (V p) (V p) = 1 ∧ fderiv ℝ f p (V p) = 1 := fun p hp => by
      have hp' := hX.ball_subset hp
      obtain ⟨-, S, hS1, hS, -⟩ := parallel_of_splitting g hd hsq hsurj he hp'
      have hVS : V p = S := by
        show ContinuousLinearMap.inverse (G p) _ = _
        rw [← show G p S = fderiv ℝ f p from ContinuousLinearMap.ext hS,
          (hG.isInvertible hp').inverse_apply_self]
      rw [hVS, ← hS, hS1]
      exact ⟨rfl, rfl⟩
    set O : Set (ℝ × E) := (univ ×ˢ ball (e z) r) ∩ (fun w : ℝ × E => w.1 • V w.2) ⁻¹' ball 0 r
    have hsV : ContinuousOn (fun w : ℝ × E => w.1 • V w.2) (univ ×ˢ ball (e z) r) :=
      continuousOn_fst.smul (hVs.continuousOn.comp continuousOn_snd fun w hw => hw.2)
    have hO : IsOpen O := hsV.isOpen_inter_preimage (isOpen_univ.prod isOpen_ball) isOpen_ball
    have key : ∀ w ∈ O, T w.1 (e.symm w.2) = e.symm (Ex (w.2, w.1 • V w.2)) := by
      rintro ⟨s, p⟩ ⟨⟨-, hp⟩, hw⟩
      have hp' := hX.ball_subset hp
      have hb : b (e.symm (Ex (p, s • V p))) = b (e.symm p) + s := by
        have := eq_add_fderiv_of_hess_eq_zero hX hG hf
          (fun y hy u v => (parallel_of_splitting g hd hsq hsurj he hy).1 u v) hp hw
        rw [map_smul, (hV p hp).2, smul_eq_mul, mul_one] at this
        exact this
      have hle := hX.riemannianEDist_exp_le g he hp hw
      dsimp only at hle ⊢
      rw [hd, ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] at hle
      simp only [map_smul, smul_apply, smul_eq_mul] at hle
      rw [(hV p hp).1, mul_one, Real.sqrt_mul_self_eq_abs] at hle
      refine hext (by rw [hTb, hb]) (dist_eq_zero.1 ?_)
      rw [hTP]
      have h1 := hsq (e.symm p) (e.symm (Ex (p, s • V p)))
      have h2 := pow_le_pow_left₀ dist_nonneg hle 2
      rw [hb, sub_add_cancel_left, neg_sq] at h1
      rw [sq_abs] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
    have hH : ContDiffOn ℝ ∞ (fun w : ℝ × E => Ex (w.2, w.1 • V w.2)) O :=
      hX.contDiffOn.comp (contDiffOn_snd.prodMk (contDiffOn_fst.smul
        (hVs.comp contDiffOn_snd fun w hw => hw.1.2))) fun w hw => ⟨hw.1.2, hw.2⟩
    have hN : {q : ℝ × Y | q.2 ∈ e.source ∧ (q.1, e q.2) ∈ O} ∈ 𝓝 ((0 : ℝ), z) :=
      inter_mem (continuous_snd.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hze))
        ((continuousAt_fst.prodMk (((e.continuousAt hze)).comp
          continuous_snd.continuousAt)).preimage_mem_nhds (hO.mem_nhds
            ⟨⟨mem_univ _, mem_ball_self hX.pos⟩, by simpa using hX.pos⟩))
    filter_upwards [eventually_mem_nhds_iff.2 hN] with q hq
    obtain ⟨hqs, hqO⟩ := mem_of_mem_nhds hq
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ × E) ∞
        (fun q : ℝ × Y => (q.1, e q.2)) q :=
      contMDiffAt_fst.prodMk_space
        ((contMDiffAt_of_mem_maximalAtlas hem hqs).comp q contMDiffAt_snd)
    refine (((contMDiffOn_symm_of_mem_maximalAtlas hem).contMDiffAt
      (e.open_target.mem_nhds (hX.mem hqO.1.2 hqO.2))).comp q
        (ContDiffAt.comp_contMDiffAt (f := fun q : ℝ × Y => (q.1, e q.2))
          (hH.contDiffAt (hO.mem_nhds hqO)) h1)).congr_of_eventuallyEq ?_
    filter_upwards [hq] with w hw
    show T w.1 w.2 = _
    simp only [Function.comp_apply]
    rw [← key _ hw.2, e.left_inv hw.1]
  rintro ⟨s, y⟩
  suffices h : {t | ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (t, y)} = univ from
    h.ge (mem_univ s)
  -- near each time both smoothness and its failure persist
  have step : ∀ t, ∃ η > 0, ∀ t₁ ∈ ball t η, ∀ t₂ ∈ ball t η,
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (t₁, y) →
      ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (t₂, y) := fun t => by
    obtain ⟨η, hη, hsub⟩ := Metric.eventually_nhds_iff.1 (local_ (T t y))
    refine ⟨η / 2, half_pos hη, fun t₁ h₁ t₂ h₂ hc => ?_⟩
    rw [mem_ball, Real.dist_eq] at h₁ h₂
    have hsm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (t₂ - t₁, T t₁ y) := hsub (by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero, hdist, max_lt_iff]
      exact ⟨by linarith [abs_sub_le t₂ t t₁, abs_sub_comm t t₁], by linarith⟩)
    have hF : F = F ∘ fun q : ℝ × Y => (q.1 - t₁, T t₁ q.2) := funext fun q => by
      simp only [F, Function.comp_apply, ← hadd, sub_add_cancel]
    rw [hF]
    exact hsm.comp (t₂, y) (((contDiff_id.sub contDiff_const).contMDiff.contMDiffAt.comp (t₂, y)
      contMDiffAt_fst).prodMk ((hc.comp y (contMDiffAt_const.prodMk contMDiffAt_id)).comp (t₂, y)
        contMDiffAt_snd))
  refine IsClopen.eq_univ ⟨isOpen_compl_iff.1 (Metric.isOpen_iff.2 fun t ht => ?_),
    Metric.isOpen_iff.2 fun t ht => ?_⟩ ⟨0, (local_ y).self_of_nhds⟩
  · obtain ⟨η, hη, h⟩ := step t
    exact ⟨η, hη, fun t₁ h₁ hc => ht (h t₁ h₁ t (mem_ball_self hη) hc)⟩
  · obtain ⟨η, hη, h⟩ := step t
    exact ⟨η, hη, fun t₁ h₁ => h t (mem_ball_self hη) t₁ h₁ ht⟩

end LocalModels

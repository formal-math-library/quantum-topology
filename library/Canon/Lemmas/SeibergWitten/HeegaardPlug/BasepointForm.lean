/-
The one-form on the Heegaard surface near the basepoint.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageForm

/-!
# The one-form on the Heegaard surface near the basepoint

Near the basepoint the surface comes near the short orbit of the field of the plug, and the small
circles about the basepoint become the short orbit with the opposite direction. So the integral of
the one-form over these circles tends to minus the integral over the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.tendsto_formInChartB_pageForm`
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The logarithmic derivative near a simple zero. -/
theorem tendsto_deriv_mul_div {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (h0 : f x = 0)
    (h1 : deriv f x ≠ 0) : Tendsto (fun w => deriv f w * (w - x) / f w) (𝓝[≠] x) (𝓝 1) := by
  have h2 := hf.deriv.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
  have h3 := h2.div (hasDerivAt_iff_tendsto_slope.1 hf.differentiableAt.hasDerivAt) h1
  rw [div_self h1] at h3
  refine h3.congr fun w => ?_
  rw [Pi.div_apply, slope_def_field, h0, sub_zero, div_div_eq_mul_div]

namespace PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L}

/-- The one-form on the surface in a chart. -/
theorem formInChartB_pageForm [T1Space S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {z : S} {w : ℂ}
    (hw : w ∈ (chartAt ℂ z).target) (hz : (chartAt ℂ z).symm w ≠ c.symm 0) (v : ℂ) :
    formInChartB 𝓘(ℝ, ℂ) z F.pageForm w ![v] = F.form (F.page ((chartAt ℂ z).symm w, 3 / 2))
      fun _ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun w => F.page ((chartAt ℂ z).symm w, 3 / 2)) w v := by
  have hwe : w ∈ (extChartAt 𝓘(ℝ, ℂ) z).target := by simpa only [mfld_simps] using hw
  have h1 := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ))
    ((chartAt ℂ z).map_target hw)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (extChartAt 𝓘(ℝ, ℂ) z).symm w := by
    have h2 := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) hwe
    simpa only [mfld_simps, mdifferentiableWithinAt_univ] using h2
  have h3 := mfderiv_comp w ((eventually_contMDiffAt_page (F := F)
    hz).self_of_nhds.mdifferentiableAt (by simp)) h2
  have h4 : extChartAt 𝓘(ℝ, ℂ) z ((chartAt ℂ z).symm w) = w := (chartAt ℂ z).right_inv hw
  rw [h4] at h1
  simp only [mfld_simps, mfderivWithin_univ] at h1
  refine (pullback_apply (fun p => F.page (p, 3 / 2)) F.form _ _).trans
    (congrArg (F.form (F.page ((chartAt ℂ z).symm w, 3 / 2))) (funext fun i => ?_))
  rw [Subsingleton.elim i 0]
  refine Eq.trans ?_ (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v) h3).symm
  exact (congrArg (fun A : ℂ →L[ℝ] ℂ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun p => F.page (p, 3 / 2))
    ((chartAt ℂ z).symm w) (A v)) h1).symm

variable (F) in
/-- The one-form is bounded on the vectors across the short orbit. -/
theorem exists_abs_form_turn_le [CompactSpace M] : ∃ C, ∀ q : ℂ × ℝ, ‖q.1‖ < F.short.radius →
    ∀ u : ℂ, |F.form (F.short (F.turn q)) fun _ =>
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => F.short (F.turn q)) q (u, (0 : ℝ))| ≤ C * ‖u‖ := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ∑ k, |F.form x ![F.frame k x]| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_finsetSum Finset.univ fun k _ =>
      (F.continuous_form_frame k).abs)).bddAbove
    exact ⟨C, fun x => hC ⟨x, rfl⟩⟩
  refine ⟨C, fun q hq u => ?_⟩
  have hq' : ‖(F.turn q).2‖ < F.short.radius := by rwa [norm_turn]
  set e : ℂ := exp (q.2 * F.short.rotation 0 * I) * u
  have h1 : fderiv ℝ F.turn q (u, 0) = (0, e) := by
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => (q.2 : ℂ)) (ofRealCLM.comp (.snd ℝ ℂ ℝ)) q :=
      ofRealCLM.hasFDerivAt.comp q hasFDerivAt_snd
    have h3 : HasFDerivAt F.turn _ q := hasFDerivAt_snd.prodMk
      (((h2.mul_const (F.short.rotation 0 : ℂ)).mul_const I).cexp.mul hasFDerivAt_fst)
    rw [h3.fderiv]
    refine Prod.ext rfl ?_
    simp [e]
  have h2 := mfderiv_comp q
    ((F.short.isLocalDiffeomorphAt F.isFrame hq').contMDiffAt.mdifferentiableAt (by simp))
    (F.turnDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  have h3 : mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => F.short (F.turn q)) q (u, 0) =
      F.vector ![0, e.re, e.im] (F.short (F.turn q)) := by
    refine (congrArg (fun L => L (u, 0)) h2).trans ?_
    refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F.short (F.turn q))
      ((congrArg (fun L => L (u, 0)) mfderiv_eq_fderiv).trans h1)).trans ?_
    set A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F.short (F.turn q)
    have h4 : ((0 : ℝ), e) = e.re • ((0 : ℝ), (1 : ℂ)) + e.im • ((0 : ℝ), I) := by
      refine Prod.ext (by simp) ?_
      simp
    change A (0, e) = _
    rw [h4, map_add, map_smul, map_smul, show A (0, 1) = F.frame 1 _ from F.short.mfderiv_one _ hq',
      show A (0, I) = F.frame 2 _ from F.short.mfderiv_I _ hq']
    simp only [ExactField.vector, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, zero_smul, zero_add]
    rfl
  have h4 (k : Fin 3) : |(![0, e.re, e.im] : Fin 3 → ℝ) k| ≤ ‖u‖ := by
    have h5 : ‖e‖ = ‖u‖ := norm_exp_rotation _ _ _
    fin_cases k
    exacts [by simp, h5 ▸ abs_re_le_norm e, h5 ▸ abs_im_le_norm e]
  rw [h3, F.form_vector, mul_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans
      (mul_le_mul_of_nonneg_left (hC (F.short (F.turn q))) (norm_nonneg u))))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h4 k) (abs_nonneg _)

/-- The one-form on a surface near the short orbit. -/
theorem exists_abs_form_add_le {C : ℝ} (hC : ∀ q : ℂ × ℝ, ‖q.1‖ < F.short.radius →
    ∀ u : ℂ, |F.form (F.short (F.turn q)) fun _ =>
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => F.short (F.turn q)) q (u, (0 : ℝ))| ≤ C * ‖u‖)
    {E : ℂ → ℂ} {P : ℂ → M} {k σ w₀ : ℂ} (hE : DifferentiableAt ℂ E w₀) (h0 : E w₀ ≠ 0)
    (hP : ∀ᶠ w in 𝓝 w₀, ∀ Z, exp (-(2 * π * Z)) = exp (-(2 * π * σ)) * E w →
      ‖k * exp (2 * π * (σ - Z) / T)‖ < F.short.radius ∧
        P w = F.short (F.turn (k * exp (2 * π * (σ - Z) / T), Z.im))) (v : ℂ) :
    ∃ q : ℂ × ℝ, ‖q.1‖ < F.short.radius ∧ P w₀ = F.short (F.turn q) ∧
      |F.form (P w₀) (fun _ => mfderiv 𝓘(ℝ, ℂ) (𝓡 3) P w₀ v) +
        (deriv E w₀ * v / E w₀).im / (2 * π) * F.density (P w₀)| ≤
          C * ‖q.1 * (deriv E w₀ * v / E w₀ / T)‖ := by
  have hπ : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  set Z : ℂ → ℂ := fun w => σ - (log (E w₀) + log (E w / E w₀)) / (2 * π)
  have hEc : ContinuousAt E w₀ := hE.continuousAt
  have hZ : ∀ᶠ w in 𝓝 w₀, exp (-(2 * π * Z w)) = exp (-(2 * π * σ)) * E w := by
    filter_upwards [hEc.eventually_ne h0] with w hw
    have h1 : -(2 * π * Z w) = -(2 * π * σ) + (log (E w₀) + log (E w / E w₀)) := by
      simp only [Z]
      field_simp
      ring
    rw [h1, exp_add, exp_add, exp_log h0, exp_log (div_ne_zero hw h0), mul_div_cancel₀ _ h0]
  set e : ℂ := deriv E w₀ / E w₀
  have hZd : HasDerivAt Z (-(e / (2 * π))) w₀ := by
    have h1 : HasDerivAt (fun w => log (E w / E w₀)) (deriv E w₀ / E w₀ / (E w₀ / E w₀)) w₀ :=
      (hE.hasDerivAt.div_const _).clog (by rw [div_self h0]; exact one_mem_slitPlane)
    rw [div_self h0, div_one] at h1
    exact ((h1.const_add _).div_const _).const_sub _
  set V : ℂ → ℂ := fun w => k * exp (2 * π * (σ - Z w) / T)
  have hVd : HasDerivAt V (V w₀ * (e / T)) w₀ := by
    have h1 := (((hZd.const_sub σ).const_mul (2 * π : ℂ)).div_const (T : ℂ)).cexp.const_mul k
    refine h1.congr_deriv ?_
    simp only [V]
    field_simp
  set q : ℂ → ℂ × ℝ := fun w => (V w, (Z w).im)
  have hq : HasFDerivAt q _ w₀ := (hVd.hasFDerivAt.restrictScalars ℝ).prodMk
    (imCLM.hasFDerivAt.comp w₀ (hZd.hasFDerivAt.restrictScalars ℝ))
  have h1 : P =ᶠ[𝓝 w₀] fun w => F.short (F.turn (q w)) := by
    filter_upwards [hP, hZ] with w h1 h2 using (h1 _ h2).2
  have hq1 : ‖(q w₀).1‖ < F.short.radius := (hP.self_of_nhds _ hZ.self_of_nhds).1
  refine ⟨q w₀, hq1, h1.self_of_nhds, ?_⟩
  have h2 := ((F.isLocalDiffeomorphAt_turn hq1).contMDiffAt.mdifferentiableAt
    (by simp)).hasMFDerivAt.comp w₀ hq.hasMFDerivAt
  set A : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => F.short (F.turn q)) (q w₀)
  have h3 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) P w₀ v =
      A (V w₀ * (deriv E w₀ * v / E w₀ / T), -((deriv E w₀ * v / E w₀).im / (2 * π))) := by
    refine (congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      (h2.congr_of_eventuallyEq h1).mfderiv).trans (congrArg A (Prod.ext ?_ ?_))
    · change v * (V w₀ * (e / T)) = _
      ring
    · change (v * -(e / (2 * π))).im = _
      have h4 : v * -(e / (2 * π)) = -((deriv E w₀ * v / E w₀) / (2 * π : ℝ)) := by
        push_cast
        ring
      rw [h4, neg_im, div_ofReal_im]
  set τ := (deriv E w₀ * v / E w₀).im / (2 * π)
  set u := V w₀ * (deriv E w₀ * v / E w₀ / T)
  have h4 : A (u, -τ) = A (u, 0) + (-τ) • A (0, 1) := by
    rw [← map_smul, ← map_add]
    exact congrArg A (Prod.ext (by simp) (by simp))
  have h5 (x : M) (hx : x = F.short (F.turn (q w₀))) :
      (F.form x fun _ => A (u, -τ)) + τ * F.density x =
        F.form (F.short (F.turn (q w₀))) fun _ => A (u, 0) := by
    subst hx
    set Λ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (ContinuousAlternatingMap.ofSubsingleton ℝ (EuclideanSpace ℝ (Fin 3)) ℝ (0 : Fin 1)).symm
        (F.form (F.short (F.turn (q w₀))))
    have h6 : F.density (F.short (F.turn (q w₀))) = Λ (A (0, 1)) :=
      congrArg Λ (F.mfderiv_turn hq1).symm
    change Λ (A (u, -τ)) + _ = Λ (A (u, 0))
    rw [h6, h4, map_add, map_smul, smul_eq_mul]
    ring
  refine le_trans (le_of_eq (congrArg abs ?_)) (hC (q w₀) hq1 u)
  refine Eq.trans ?_ (h5 _ h1.self_of_nhds)
  exact congrArg (fun y => F.form (P w₀) (fun _ => y) + τ * F.density (P w₀)) h3

/-- The value of the one-form on the field near the short orbit. -/
theorem tendsto_density [CompactSpace M] (hF : ∀ t, F.density (F.short (t, 0)) = 1) {X : Type*}
    {l : Filter X} {P : X → M} (hP : Tendsto (fun x => F.winding (P x)) l (𝓝 0)) :
    Tendsto (fun x => F.density (P x)) l (𝓝 1) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h1 : IsCompact {x | ε ≤ dist (F.density x) 1} :=
    (isClosed_le continuous_const (F.continuous_density.dist continuous_const)).isCompact
  obtain ⟨δ, hδ, h2⟩ := h1.exists_forall_le' (F.contMDiff_winding.continuous.norm.continuousOn)
    (a := 0) fun x hx => norm_pos_iff.2 fun h => by
      obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h
      rw [mem_ofPred_eq, hF, dist_self] at hx
      exact hε.not_ge hx
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.1 hP).eventually_lt_const hδ] with x hx
  exact not_le.1 fun h => hx.not_ge (h2 _ h)

/-- Near the basepoint the lines come near the short orbit. -/
theorem tendsto_winding_page (hT : 6 < T) {t : ℝ} (ht : t ∈ Ioo (1 : ℝ) 2) :
    Tendsto (fun p => F.winding (F.page (p, t))) (𝓝[≠] c.symm 0) (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.2 ((Real.tendsto_exp_atBot.comp
    (F.tendsto_height.const_mul_atBot (r := 2 * π / T) (by positivity))).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [F.winding_page _ (mem_page_source_of_mem_Ioo (q := (p, t)) hp ht), norm_exp_time]
  rfl

/-- **The one-form on the surface near the basepoint.** -/
theorem tendsto_formInChartB_pageForm [CompactSpace M] [RiemannSurface S]
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T)
    (hTi : Irrational T) (hF : ∀ t, F.density (F.short (t, 0)) = 1) {z : S} (hz : c.symm 0 = z) :
    Tendsto (fun w => formInChartB 𝓘(ℝ, ℂ) z F.pageForm w ![I * (w - chartAt ℂ z z)])
      (𝓝[≠] (chartAt ℂ z z)) (𝓝 (-(2 * π)⁻¹)) := by
  subst hz
  obtain ⟨η, k, δ, -, hδ, hδ1, hη, hη0, hη1, -, hback⟩ := F.exists_backMap_eq_tubeMap hct hT hTi
  obtain ⟨C, hC⟩ := F.exists_abs_form_turn_le
  obtain ⟨l, hl, hwind⟩ := F.exists_winding_turn hT hTi
  set z := c.symm 0
  set φ := chartAt ℂ z
  have h0 : (0 : ℂ) ∈ c.target := hct (mem_closedBall_self zero_le_two)
  have hzc : z ∈ c.source := c.map_target h0
  have hcz : c z = 0 := c.right_inv h0
  have hφz : φ.symm (φ z) = z := φ.left_inv (mem_chart_source ℂ z)
  have hφt : φ z ∈ φ.target := mem_chart_target ℂ z
  -- the coordinate at the basepoint
  set U : Set ℂ := φ.target ∩ φ.symm ⁻¹' c.source
  have hU : IsOpen U := φ.isOpen_inter_preimage_symm c.open_source
  have hzU : φ z ∈ U := ⟨hφt, by rwa [mem_preimage, hφz]⟩
  set Q : ℂ → ℂ := fun w => c (φ.symm w)
  have hQz : Q (φ z) = 0 := by simp only [Q, hφz, hcz]
  have hQ (w : ℂ) (hw : w ∈ U) : AnalyticAt ℂ Q w :=
    ((contMDiffAt_of_mem_maximalAtlas hc hw.2).comp w (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas z) hw.1)).contDiffAt.analyticAt
  have hQi : InjOn Q U := fun w hw w' hw' h => φ.symm.injOn hw.1 hw'.1 (c.injOn hw.2 hw'.2 h)
  have hQ1 : deriv Q (φ z) ≠ 0 := StableMappingClass.Moduli.deriv_ne_zero_of_injOn hU
    (fun w hw => (hQ w hw).differentiableAt.differentiableWithinAt) hQi hzU
  -- the exponential of the time along the short orbit
  set E : ℂ → ℂ := η ∘ Q
  have hE : AnalyticAt ℂ E (φ z) := (hη _ (hQz ▸ mem_ball_self hδ)).comp (hQ _ hzU)
  have hE0 : E (φ z) = 0 := by simp only [E, Function.comp_apply, hQz, hη0]
  have hE1 : deriv E (φ z) ≠ 0 := by
    rw [deriv_comp _ (hη _ (hQz ▸ mem_ball_self hδ)).differentiableAt (hQ _ hzU).differentiableAt,
      hQz]
    exact mul_ne_zero hη1 hQ1
  set e : ℂ → ℂ := fun w => deriv E w * (w - φ z) / E w
  have he : Tendsto e (𝓝[≠] (φ z)) (𝓝 1) := tendsto_deriv_mul_div hE hE0 hE1
  set P : ℂ → M := fun w => F.page (φ.symm w, 3 / 2)
  have hP : Tendsto (fun w => F.winding (P w)) (𝓝[≠] (φ z)) (𝓝 0) := by
    refine (F.tendsto_winding_page hT (t := 3 / 2) ⟨by norm_num, by norm_num⟩).comp
      (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have h1 := (φ.continuousAt_symm hφt).tendsto
      rw [hφz] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_target.mem_nhds hφt)]
        with w hw hwt h
      exact hw (by rw [← φ.right_inv hwt, show φ.symm w = z from h]; rfl)
  have h1 : ∀ᶠ w in 𝓝[≠] (φ z), w ∈ U ∧ w ≠ φ z ∧ ‖Q w‖ < δ := by
    have h1 : ‖Q (φ z)‖ < δ := by rwa [hQz, norm_zero]
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hzU), self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((hQ _ hzU).continuousAt.norm.eventually_lt_const h1)] with w h1 h2 h3 using ⟨h1, h2, h3⟩
  have h2 : ∀ᶠ w in 𝓝[≠] (φ z), |formInChartB 𝓘(ℝ, ℂ) z F.pageForm w ![I * (w - φ z)] +
      (I * e w).im / (2 * π) * F.density (P w)| ≤ C * (‖l‖ * ‖F.winding (P w)‖ * ‖e w / T‖) := by
    filter_upwards [h1, eventually_eventually_nhdsWithin.2 h1,
      hE.differentiableAt.hasDerivAt.eventually_ne hE1,
      nhdsWithin_le_nhds (hE.eventually_analyticAt.mono fun _ h => h.differentiableAt)]
      with w hw1 hw2 hw3 hw4
    rw [isOpen_compl_singleton.nhdsWithin_eq hw1.2.1] at hw2
    have h2 : ∀ᶠ w in 𝓝 w, ∀ Z : ℂ, exp (-(2 * π * Z)) =
        exp (-(2 * π * ((3 / 2 : ℝ) * I))) * E w →
          ‖k * exp (2 * π * ((3 / 2 : ℝ) * I - Z) / T)‖ < F.short.radius ∧
            P w = F.short (F.turn (k * exp (2 * π * ((3 / 2 : ℝ) * I - Z) / T), Z.im)) := by
      filter_upwards [hw2] with w hw Z hZ
      have hq0 : Q w ≠ 0 := fun h => hw.2.1 (hQi hw.1 hzU (h.trans hQz.symm))
      have hσ : ((3 / 2 : ℝ) * I : ℂ).im = 3 / 2 := by rw [im_ofReal_mul, I_im, mul_one]
      obtain ⟨h2, h3⟩ := hback ((3 / 2 : ℝ) * I) Z (Q w)
        (by rw [hσ]; exact ⟨by norm_num, by linarith⟩) hq0 hw.2.2 hZ
      refine ⟨h2.trans (half_lt_self F.short.radius_pos), ?_⟩
      have h4 := F.page_eq_back (Q w) hq0 (hw.2.2.trans hδ1) (3 / 2) ⟨by norm_num, by norm_num⟩
      rw [c.left_inv hw.1.2] at h4
      rw [backMap_eq, tubeMap_eq, hσ] at h3
      exact h4.trans (congrArg Prod.snd h3)
    obtain ⟨q, hq, hPq, h⟩ := exists_abs_form_add_le hC hw4 hw3 h2 (I * (w - φ z))
    have h5 : deriv E w * (I * (w - φ z)) / E w = I * e w := by
      simp only [e]
      ring
    have h6 : ‖q.1‖ = ‖l‖ * ‖F.winding (P w)‖ := by
      have h6 := norm_exp_time (T := T) 0 q.2
      rw [ofReal_zero, zero_add, mul_zero, Real.exp_zero] at h6
      rw [hPq, hwind q hq, norm_div, norm_mul, h6, one_mul,
        mul_div_cancel₀ _ (norm_ne_zero_iff.2 hl)]
    rw [h5, norm_mul, h6, mul_div_assoc, norm_mul, norm_I, one_mul] at h
    rw [formInChartB_pageForm hw1.1.1 fun h => hw1.2.1 (by rw [← φ.right_inv hw1.1.1, h])]
    exact h
  have h3 : Tendsto (fun w => C * (‖l‖ * ‖F.winding (P w)‖ * ‖e w / T‖)) (𝓝[≠] (φ z)) (𝓝 0) := by
    have h3 := (((hP.norm.const_mul ‖l‖).mul (he.div_const (T : ℂ)).norm).const_mul C)
    simpa using h3
  have h4 : Tendsto (fun w => (I * e w).im / (2 * π) * F.density (P w)) (𝓝[≠] (φ z))
      (𝓝 (2 * π)⁻¹) := by
    have h4 := (((continuous_im.tendsto _).comp (he.const_mul I)).div_const (2 * π)).mul
      (tendsto_density hF hP)
    simpa using h4
  have h5 := (squeeze_zero_norm' h2 h3).sub h4
  rw [zero_sub] at h5
  exact h5.congr fun w => add_sub_cancel_right _ _

end PlugField

end SeibergWitten.HeegaardPlug

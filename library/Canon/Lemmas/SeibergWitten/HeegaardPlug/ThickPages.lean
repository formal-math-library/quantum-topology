/-
The pages of a plug are not thin near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PunctureSheet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetSurface
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisChartLimit
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatCurvature

/-!
# The pages are not thin

The lines through the Heegaard surface are far from each other, also near the short orbit, where the
pages end: a motion across the lines has at least the speed of the point on the surface, up to a
constant.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_norm_le_pageMap`
-/

open Complex EmbeddedContact Filter FloerAnalysis Manifold Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexLine SeibergWitten.VortexPosition
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- The pages are not thin near the short orbit. -/
private theorem PlugField.exists_eventually_norm_le [CompactSpace M]
    (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T) {φ : OpenPartialHomeomorph S ℂ}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {w₀ : ℂ} (hw₀ : w₀ ∈ φ.target)
    (h0 : φ.symm w₀ = c.symm 0) : ∃ C : ℝ, ∀ᶠ w in 𝓝[≠] w₀, ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 →
      ∀ x : ℂ × ℂ, ‖x.2‖ ≤
        C * ‖boxQuaternion F.isFrame (fun x => F.pageMap (x.1, φ.symm x.2)) (ζ, w) x‖ := by
  obtain ⟨η, k, δ, hk, hδ, -, hη, hη0, hη1, hF⟩ := F.exists_pageMap_eq_short hD
  obtain ⟨n, hn⟩ := F.short_rotation
  have hT : 6 < T := hD.lt
  have hc0 : (0 : ℂ) ∈ c.target := hD.closedBall_subset (mem_closedBall_self zero_le_two)
  have hp : φ.symm w₀ ∈ c.source := h0 ▸ c.map_target hc0
  -- the function that gives the distance from the short orbit
  let f : ℂ → ℂ := η ∘ (c ∘ φ.symm)
  have hc₁ : AnalyticAt ℂ (c ∘ φ.symm) w₀ := by
    have h1 := (ChartChange.contDiffOn hφ hD.mem_maximalAtlas).contDiffAt
      ((φ.symm ≫ₕ c).open_source.mem_nhds (ChartChange.apply_mem_source (φ.map_target hw₀) hp))
    rw [φ.right_inv hw₀] at h1
    exact h1.analyticAt
  have hc₂ := ChartChange.deriv_ne_zero hφ hD.mem_maximalAtlas (φ.map_target hw₀) hp
  rw [φ.right_inv hw₀] at hc₂
  have hc₃ : (c ∘ φ.symm) w₀ = 0 := (congrArg c h0).trans (c.right_inv hc0)
  have hf : AnalyticAt ℂ f w₀ := AnalyticAt.comp (by rwa [hc₃]) hc₁
  have hf₁ : deriv f w₀ ≠ 0 := by
    have h1 : HasDerivAt f _ w₀ := HasDerivAt.comp w₀ (h₂ := η)
      (by rw [hc₃]; exact hη.differentiableAt.hasDerivAt) hc₁.differentiableAt.hasDerivAt
    rw [h1.deriv]
    exact mul_ne_zero hη1 hc₂
  have hf₂ : f w₀ = 0 := (congrArg η hc₃).trans hη0
  have h1 : ∀ᶠ w in 𝓝 w₀, DifferentiableAt ℂ f w ∧ ‖f w‖ < 1 ∧
      ‖deriv f w₀‖ / 2 < ‖deriv f w‖ :=
    (hf.eventually_analyticAt.mono fun w hw => hw.differentiableAt).and
      ((hf.continuousAt.norm.eventually_lt_const (by simp [hf₂])).and
        (hf.deriv.continuousAt.norm.eventually_const_lt (half_lt_self (norm_pos_iff.2 hf₁))))
  have h2 : ∀ᶠ w in 𝓝[≠] w₀, ∀ᶠ w in 𝓝 w,
      (φ.symm w ∈ c.source ∧ ‖c (φ.symm w)‖ < δ) ∧ c (φ.symm w) ≠ 0 ∧ f w ≠ 0 := by
    have h3 : ∀ᶠ w in 𝓝 w₀, φ.symm w ∈ c.source ∧ ‖c (φ.symm w)‖ < δ :=
      ((φ.continuousAt_symm hw₀).eventually_mem (c.open_source.mem_nhds hp)).and
        (hc₁.continuousAt.norm.eventually_lt_const
          (show ‖(c ∘ φ.symm) w₀‖ < δ by rwa [hc₃, norm_zero]))
    filter_upwards [eventually_eventually_nhdsWithin.2 ((h3.filter_mono nhdsWithin_le_nhds).and
      ((hc₁.differentiableAt.hasDerivAt.eventually_ne hc₂).and
        (hf.differentiableAt.hasDerivAt.eventually_ne hf₁))), self_mem_nhdsWithin] with w hw hw'
    rwa [isOpen_compl_singleton.nhdsWithin_eq hw'] at hw
  refine ⟨2 * T / (‖k‖ * ‖deriv f w₀‖), ?_⟩
  filter_upwards [nhdsWithin_le_nhds h1, h2] with w ⟨h3, h4, h5⟩ h6 ζ hζ x
  -- coordinates along the short orbit
  have hfw : f w ≠ 0 := h6.self_of_nhds.2.2
  obtain ⟨l, hl, hl₁, hl₂⟩ : ∃ l : ℂ → ℂ, HasDerivAt l (deriv f w / f w) w ∧
      (∀ w', f w' ≠ 0 → exp (l w') = f w') ∧ l w = log (f w) := by
    refine ⟨fun w' => log (f w' / f w) + log (f w), ?_, fun w' hw' => ?_, by simp [hfw]⟩
    · have h7 := ((h3.hasDerivAt.div_const (f w)).clog (by simp [hfw])).add_const (log (f w))
      rwa [div_self hfw, div_one] at h7
    · rw [exp_add, exp_log (div_ne_zero hw' hfw), exp_log hfw, div_mul_cancel₀ _ hfw]
  let Z (x : ℂ × ℂ) : ℂ := I * (2 - x.1) - l x.2 / (2 * π)
  let Θ (x : ℂ × ℂ) : ℂ × ℂ := (Z x, k * exp (l x.2 / T))
  have hl' : HasFDerivAt (fun x : ℂ × ℂ => l x.2)
      ((deriv f w / f w) • ContinuousLinearMap.snd ℂ ℂ ℂ) (ζ, w) :=
    hl.comp_hasFDerivAt (f := Prod.snd) (ζ, w) hasFDerivAt_snd
  have hZ : DifferentiableAt ℂ Z (ζ, w) :=
    (by fun_prop : DifferentiableAt ℂ (fun x : ℂ × ℂ => I * (2 - x.1)) (ζ, w)).sub
      (hl'.differentiableAt.mul_const _)
  have hΘ : HasFDerivAt (𝕜 := ℝ) Θ _ (ζ, w) :=
    (hZ.hasFDerivAt.prodMk ((hl'.mul_const (T : ℂ)⁻¹).cexp.const_mul k)).restrictScalars ℝ
  have h7 : ∀ᶠ x in 𝓝 (ζ, w), ‖(Θ x).2‖ < F.short.radius ∧ F.pageMap (x.1, φ.symm x.2) =
      F.short.flatBox (F.short.rotation 0) (Θ x) := by
    have h8 : ∀ᶠ x in 𝓝 (ζ, w), x.1.re ∈ Ioo 0 1 :=
      (continuous_re.comp continuous_fst).continuousAt.eventually_mem (Ioo_mem_nhds hζ.1 hζ.2)
    filter_upwards [h8, continuousAt_snd.eventually h6] with x hx ⟨⟨h9, h10⟩, h11, h12⟩
    have h13 := hF x.1 (c (φ.symm x.2)) (Z x) ⟨by linarith [hx.1], by linarith [hx.2]⟩ h11 h10 (by
      have h14 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      change _ = _ * f x.2
      rw [← hl₁ _ h12, ← exp_add]
      congr 1
      simp only [Z]
      field_simp
      ring)
    have h14 : k * exp (2 * π * (I * (2 - x.1)) / T) *
        exp ((Z x).im * F.short.rotation 0 * I - 2 * π * Z x / T) =
          exp (F.short.rotation 0 * (Z x).im * I) * (Θ x).2 := by
      have h15 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      simp only [Θ]
      rw [mul_assoc, mul_left_comm (exp _) k, ← exp_add, ← exp_add]
      congr 2
      simp only [Z]
      field_simp
      ring
    rw [c.left_inv h9, h14] at h13
    rw [← LinearTube.norm_exp_mul_snd (F.short.rotation 0) (Θ x)]
    exact ⟨h13.1.trans (half_lt_self F.short.radius_pos), h13.2⟩
  have h8 := boxQuaternion_eq_comp (he := F.isFrame) (p := (ζ, w)) (h7.mono fun x hx => hx.2)
    ((F.short.contMDiffOn_flatBox _).contMDiffAt
      ((isOpen_lt continuous_snd.norm continuous_const).mem_nhds h7.self_of_nhds.1))
    hΘ.differentiableAt
  have h9 := LinearTube.norm_sq_boxQuaternion_flatBox (he := F.isFrame) (T := F.short)
    (ν := F.short.rotation 0) (fun t => ⟨(hn t).trans (hn 0).symm, F.short_shear t⟩)
    h7.self_of_nhds.1 (fderiv ℝ Θ (ζ, w) x)
  have h10 : ‖(fderiv ℝ Θ (ζ, w) x).2‖ =
      ‖k‖ * (Real.exp (Real.log ‖f w‖ / T) * (‖deriv f w‖ / ‖f w‖ / T)) * ‖x.2‖ := by
    have h11 : (fderiv ℝ Θ (ζ, w) x).2 = k * (exp (l w / T) * (deriv f w / f w / T)) * x.2 := by
      rw [hΘ.fderiv]
      change k * (exp (l w * (T : ℂ)⁻¹) * ((T : ℂ)⁻¹ * (deriv f w / f w * x.2))) = _
      ring_nf
    rw [h11, hl₂]
    simp only [norm_mul, norm_div, norm_exp, div_ofReal_re, log_re, norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ T)]
  have hN : 0 < ‖f w‖ := norm_pos_iff.2 hfw
  have h11 : ‖f w‖ ≤ Real.exp (Real.log ‖f w‖ / T) := by
    rw [← Real.log_le_iff_le_exp hN, le_div_iff₀ (by linarith)]
    nlinarith [Real.log_neg hN h4]
  have h12 : ‖(fderiv ℝ Θ (ζ, w) x).2‖ ≤ ‖boxQuaternion F.isFrame
      (F.short.flatBox (F.short.rotation 0)) (Θ (ζ, w)) (fderiv ℝ Θ (ζ, w) x)‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq h9.symm)
  have hT0 : 0 < T := by linarith
  have hk0 : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hf0 : 0 < ‖deriv f w₀‖ := norm_pos_iff.2 hf₁
  rw [h8, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc ‖x.2‖ * (‖k‖ * ‖deriv f w₀‖)
      = 2 * T * (‖k‖ * (‖f w‖ * (‖deriv f w₀‖ / 2 / ‖f w‖ / T)) * ‖x.2‖) := by field_simp
    _ ≤ 2 * T * (‖k‖ * (Real.exp (Real.log ‖f w‖ / T) * (‖deriv f w‖ / ‖f w‖ / T)) * ‖x.2‖) := by
        gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (h10.symm.trans_le h12) (by positivity)

/-- The pages as coordinates. -/
private theorem PlugField.isBox_pageMap [IsManifold 𝓘(ℂ) ω S] (F : PlugField o ι a b c thin T L)
    (hF : ∀ p, p ≠ c.symm 0 → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F.height p)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) :
    IsBox (M := M) (fun _ => 0)
      {x : ℂ × ℂ | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ φ.target ∩ φ.symm ⁻¹' {c.symm 0}ᶜ}
      (fun x => F.pageMap (x.1, φ.symm x.2)) fun _ => 0 := by
  let f (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, φ.symm x.2)
  let W : Set (ℂ × ℂ) := {x | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ φ.target ∩ φ.symm ⁻¹' {c.symm 0}ᶜ}
  have hs {x : ℂ × ℂ} (hx : x ∈ W) : (φ.symm x.2, 2 - x.1.re) ∈ F.page.source :=
    mem_page_source_of_mem_Ioo hx.2.2 ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩
  have hp : F.page.MDifferentiable (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) :=
    ⟨F.isSmoothChart_page.contMDiffOn.mdifferentiableOn (by simp),
      F.isSmoothChart_page.contMDiffOn_symm.mdifferentiableOn (by simp)⟩
  have hφ₁ : φ.MDifferentiable 𝓘(ℂ) 𝓘(ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  have hφ₂ {w : ℂ} (hw : w ∈ φ.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ.symm w := by
    have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_target.mem_nhds hw)
    exact ⟨h1.1, (h1.2.restrict_scalars ℝ).of_le le_top⟩
  have hf {x : ℂ × ℂ} (hx : x ∈ W) : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      F.pageMap (x.1, φ.symm x.2) := contMDiffAt_discMap (q := (x.1, φ.symm x.2)) (hF _ hx.2.2)
    (F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds (hs hx)))
  refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_, contDiffOn_const,
    fun x hx u => map_zero _⟩
  · exact ((hf hx).comp x (contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hφ₂ hx.2.1).comp x contDiff_snd.contMDiff.contMDiffAt))).contMDiffWithinAt
  · have h1 := F.page.injOn (hs hx) (hs hy) (congrArg Prod.snd hxy)
    have h2 : φ.symm x.2 = φ.symm y.2 := congrArg Prod.fst h1
    have h3 : x.1.im - F.height (φ.symm x.2) = y.1.im - F.height (φ.symm y.2) :=
      congrArg Prod.fst hxy
    rw [h2, sub_left_inj] at h3
    exact Prod.ext (Complex.ext (sub_right_injective (congrArg Prod.snd h1)) h3)
      (φ.symm.injOn hx.2.1 hy.2.1 h2)
  · let D : ℂ →L[ℂ] ℂ := mfderiv 𝓘(ℂ) 𝓘(ℂ) φ.symm x.2
    have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm x.2 (D.restrictScalars ℝ) := by
      have h2 := (hφ₁.symm.mdifferentiableAt hx.2.1).hasMFDerivAt
      exact ⟨h2.1, h2.2.restrictScalars ℝ⟩
    have h2 := ((hf hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).hasMFDerivAt.prodMk
        (h1.comp x (ContinuousLinearMap.snd ℝ ℂ ℂ).hasMFDerivAt))
    rw [show boxDeriv f x = _ from boxDeriv_eq h2]
    refine (injective_mfderiv_discMap ((hF _ hx.2.2).mdifferentiableAt (by simp))
      (hp.mdifferentiableAt (hs hx)) (hp.mfderiv_injective (hs hx))).comp ?_
    intro (a : ℂ × ℂ) (b : ℂ × ℂ) (hab : (a.1, D a.2) = (b.1, D b.2))
    exact Prod.ext (Prod.mk.inj hab).1 (hφ₁.symm.mfderiv_injective hx.2.1 (Prod.mk.inj hab).2)

/-- **The pages are not thin**: motions across the page have at least the speed of the point on the
Heegaard surface, up to a constant, also near the short orbit. -/
theorem PlugField.exists_norm_le_pageMap [CompactSpace M] [RiemannSurface S]
    (F : PlugField o ι a b c thin T L) (hD : IsPlugDiagram a b c T) {ε : ℝ} (hε : ε ∈ Ioc 0 (1 / 4))
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) →
      F.toExactField.IsProductAt F.height F.page x ∧
        F.field (F.page x) ⬝ᵥ F.field (F.page x) = 1)
    {φ : OpenPartialHomeomorph S ℂ} (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) {c₀ : ℂ} {r₀ : ℝ}
    (hc₀ : closedBall c₀ r₀ ⊆ φ.target) :
    ∃ C : ℝ, ∀ ζ w : ℂ, ζ.re ∈ Ioo ε (1 - ε) → w ∈ closedBall c₀ r₀ → φ.symm w ≠ c.symm 0 →
      ∀ x : ℂ × ℂ, ‖x.2‖ ≤
        C * ‖boxQuaternion F.isFrame (fun x => F.pageMap (x.1, φ.symm x.2)) (ζ, w) x‖ := by
  have hh (p : S) (hp : p ≠ c.symm 0) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F.height p :=
    (hF (p, 3 / 2) (mem_page_source_of_mem_Ioo hp (by norm_num))
      ⟨by linarith [hε.2], by linarith [hε.2]⟩).1.contMDiffAt
  -- near the basepoint
  obtain ⟨C₁, O, hO, h1, h2⟩ : ∃ (C₁ : ℝ) (O : Set ℂ), IsOpen O ∧
      (∀ w ∈ closedBall c₀ r₀, φ.symm w = c.symm 0 → w ∈ O) ∧ ∀ w ∈ O, φ.symm w ≠ c.symm 0 →
        ∀ ζ : ℂ, ζ.re ∈ Ioo 0 1 → ∀ x : ℂ × ℂ, ‖x.2‖ ≤
          C₁ * ‖boxQuaternion F.isFrame (fun x => F.pageMap (x.1, φ.symm x.2)) (ζ, w) x‖ := by
    by_cases h : ∃ w₀ ∈ closedBall c₀ r₀, φ.symm w₀ = c.symm 0
    · obtain ⟨w₀, hw₀, h0⟩ := h
      obtain ⟨C₁, h1⟩ := F.exists_eventually_norm_le hD hφ (hc₀ hw₀) h0
      obtain ⟨O, h2, hO, hO₀⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h1)
      refine ⟨C₁, O, hO, fun w hw hw0 => ?_, fun w hw hw0 => h2 w hw fun h3 => hw0 ?_⟩
      · rwa [φ.symm.injOn (hc₀ hw) (hc₀ hw₀) (hw0.trans h0.symm)]
      · rw [mem_singleton_iff.1 h3, h0]
    · exact ⟨0, ∅, isOpen_empty, fun w hw h0 => absurd ⟨w, hw, h0⟩ h, fun w hw => hw.elim⟩
  -- far from the basepoint
  let f (x : ℂ × ℂ) : ℝ × M := F.pageMap (x.1, φ.symm x.2)
  let W : Set (ℂ × ℂ) := {x | x.1.re ∈ Ioo 0 1 ∧ x.2 ∈ φ.target ∩ φ.symm ⁻¹' {c.symm 0}ᶜ}
  have hW : IsOpen W := (isOpen_Ioo.preimage (continuous_re.comp continuous_fst)).inter
    ((φ.symm.isOpen_inter_preimage isOpen_compl_singleton).preimage continuous_snd)
  have hf : IsBox (M := M) (fun _ => 0) W f fun _ => 0 := F.isBox_pageMap hh hφ
  have hε' {ζ : ℂ} (hζ : ζ.re ∈ Icc ε (1 - ε)) : ζ.re ∈ Ioo 0 1 :=
    ⟨hε.1.trans_le hζ.1, hζ.2.trans_lt (by linarith [hε.1])⟩
  obtain ⟨C₂, -, h3⟩ := exists_norm_le_boxQuaternion (he := F.isFrame) hf hW
    (M := (Icc ε (1 - ε) ×ℂ {0}) ×ˢ (closedBall c₀ r₀ \ O))
    ((isCompact_Icc.reProdIm isCompact_singleton).prod ((isCompact_closedBall _ _).diff hO))
    fun x hx => ⟨hε' hx.1.1, hc₀ hx.2.1, fun h => hx.2.2 (h1 _ hx.2.1 h)⟩
  refine ⟨max C₁ C₂, fun ζ w hζ hw hw0 x => ?_⟩
  have hζ' : ζ.re ∈ Icc ε (1 - ε) := ⟨hζ.1.le, hζ.2.le⟩
  by_cases h4 : w ∈ O
  · exact (h2 w h4 hw0 ζ (hε' hζ') x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · let ψ (x : ℂ × ℂ) : ℂ × ℂ := x - (ζ.im * I, 0)
    have hψ : ψ (ζ, w) = (ζ - ζ.im * I, w) := by simp [ψ]
    have hψ' : HasFDerivAt ψ (.id ℝ (ℂ × ℂ)) (ζ, w) := (hasFDerivAt_id _).sub_const _
    have hψW : ψ (ζ, w) ∈ W := hψ ▸ ⟨by simpa using hε' hζ', hc₀ hw, hw0⟩
    have h5 := boxQuaternion_raise_comp (he := F.isFrame) (Φ := f) ζ.im
      ((hf.contMDiffOn.contMDiffAt (hW.mem_nhds hψW)).of_le (by simp)) hψ'.differentiableAt
    have h6 : (fun x => raise ζ.im (f (ψ x))) = f := by
      funext x
      simp [raise, f, ψ, PlugField.pageMap, discMap]
      ring
    rw [h6, hψ'.fderiv, hψ, ContinuousLinearMap.comp_id] at h5
    rw [h5]
    exact (norm_snd_le x).trans ((h3 (ζ - ζ.im * I, w) ⟨⟨by simpa using hζ', by simp⟩, hw, h4⟩
      x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))

end SeibergWitten.HeegaardPlug

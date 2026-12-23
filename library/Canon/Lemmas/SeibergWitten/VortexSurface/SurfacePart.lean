/-
The linearised Seiberg-Witten equations near a part of a surface.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Patches
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveBound
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldCommutator
import Canon.Lemmas.SeibergWitten.VortexSurface.LargeSection
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRegion
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallNormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.StrengthHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.VariationParts

/-!
# The estimate near a part of a surface

At explicit fields along a surface, the linearised Seiberg-Witten equations bound variations that
live near a part of the surface. We pass to variations on the whole product, and to approximate
solutions for a perturbation of variable length. Far from the surface variations are small anyway,
and near the surface the cut-off functions are constant where the bound needs the equations.

## Main result

* `SeibergWitten.VortexSurface.HasCurveBound.exists_pathMean_smul_le`: the estimate.
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A function that is near a constant to the second order has no derivative. -/
private theorem pathDeriv_eq_zero_of_le {μ : ℝ → Y → ℝ} {M : ℝ} {p : ℝ × Y}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hμ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => μ p.1 p.2)
    (h0 : σ p.1 p.2 = 0) (h : ∀ᶠ q : ℝ × Y in 𝓝 p, |μ q.1 q.2 - 1| ≤ M * ‖σ q.1 q.2‖ ^ 2)
    (a : ℍ[ℝ]) : pathDeriv e μ p.1 p.2 a = 0 := by
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun q : ℍ[ℝ] => M * ‖q‖ ^ 2) 0 (σ p.1 p.2) := by
    have h2 := (hasStrictFDerivAt_norm_sq (σ p.1 p.2)).hasFDerivAt.const_mul M
    rwa [h0, map_zero, smul_zero, smul_zero, ← h0] at h2
  have hσp := hσ.mdifferentiableAt (x := p) (by simp)
  have hμp := hμ.mdifferentiableAt (x := p) (by simp)
  have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => M * ‖σ p.1 p.2‖ ^ 2 - μ p.1 p.2) p :=
    (h1.differentiableAt.comp_mdifferentiableAt (f := fun p : ℝ × Y => σ p.1 p.2) (x := p) hσp).sub
      hμp
  have h3 : IsLocalMin (fun p : ℝ × Y => M * ‖σ p.1 p.2‖ ^ 2 - μ p.1 p.2) p := by
    have h4 := h.self_of_nhds
    rw [h0, norm_zero] at h4
    filter_upwards [h] with q hq
    rw [h0, norm_zero]
    linarith [le_of_abs_le hq, neg_le_of_abs_le h4]
  have h4 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ)
      (fun p : ℝ × Y => M * ‖σ p.1 p.2‖ ^ 2 - μ p.1 p.2) p = 0 := by
    refine h2.mfderiv.trans ?_
    rw [(𝓘(ℝ, ℝ).prod (𝓡 3)).range_eq_univ, fderivWithin_univ]
    refine IsLocalMin.fderiv_eq_zero (f := (fun p : ℝ × Y => M * ‖σ p.1 p.2‖ ^ 2 - μ p.1 p.2) ∘
      (extChartAt (𝓘(ℝ, ℝ).prod (𝓡 3)) p).symm) (IsLocalMin.comp_continuous ?_
        (continuousAt_extChartAt_symm p))
    rwa [extChartAt_to_inv]
  have h5 := pathDeriv_add (e := e) (f := fun t y => M * ‖σ t y‖ ^ 2 - μ t y) h2 hμp a
  rw [pathDeriv_eq_mfderiv_apply (f := fun t y => M * ‖σ t y‖ ^ 2 - μ t y) h2, h4] at h5
  simp only [sub_add_cancel] at h5
  rw [pathDeriv_comp hσp h1.differentiableAt, h1.fderiv] at h5
  exact (zero_add (pathDeriv e μ p.1 p.2 a)).symm.trans h5.symm

/-- Along the curve the strength is one to the first order. -/
theorem IsCurveSetting.exists_abs_pathDeriv_le (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) {μ w : ℝ → Y → ℝ} (hμ : HasBoundedDerivs e μ)
    (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) :
    ∃ M, ∀ p ∈ {p : ℝ × Y | 1 ≤ w p.1 p.2}, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2 ∧
      ∀ k, |pathDeriv e μ p.1 p.2 (unit k)| ≤ M * ‖σ p.1 p.2‖ := by
  obtain ⟨M, hM⟩ := hμσ
  obtain ⟨C, hC⟩ := h.exists_abs_sub_foot_le hσ hw
  choose D hD using fun k => h.exists_abs_sub_foot_le hσ (hμ.pathDeriv he k)
  choose E hE using fun k => hμ.exists_norm_le [k]
  obtain ⟨a, ha, had, haC⟩ : ∃ a > 0, a ≤ d ∧ |C| * a < 1 := by
    have hd0 := h.isRetraction.pos
    refine ⟨min d (1 / (|C| + 1)), by positivity, min_le_left _ _, ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (min_le_right d (1 / (|C| + 1))) (abs_nonneg C)
    refine h1.trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have h1 : 0 ≤ ∑ k, (|D k| + |E k| / a) := by positivity
  refine ⟨|M| + ∑ k, (|D k| + |E k| / a), fun p hp => ⟨?_, fun k => ?_⟩⟩
  · refine (hM p (hwΩ _ _ (zero_lt_one.trans_le hp))).trans
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith [le_abs_self M]
  have h2 := Finset.single_le_sum (f := fun k => |D k| + |E k| / a) (fun _ _ => by positivity)
    (Finset.mem_univ k)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h2.trans (le_add_of_nonneg_left (abs_nonneg M)))
    (norm_nonneg _))
  rw [add_mul]
  have h3 : 0 ≤ |D k| * ‖σ p.1 p.2‖ := by positivity
  have h4 : 0 ≤ |E k| / a * ‖σ p.1 p.2‖ := by positivity
  rcases lt_or_ge ‖σ p.1 p.2‖ a with hpa | hpa
  · have hpd := hpa.trans_le had
    have h5 : 0 < w (foot p).1 (foot p).2 := by
      have h6 := (le_abs_self _).trans (hC p.1 p.2 hpd)
      have h7 := mul_le_mul (le_abs_self C) hpa.le (norm_nonneg _) (abs_nonneg C)
      linarith [show 1 ≤ w p.1 p.2 from hp]
    have h6 : ∀ᶠ q : ℝ × Y in 𝓝 (foot p), |μ q.1 q.2 - 1| ≤ M * ‖σ q.1 q.2‖ ^ 2 :=
      (continuousAt_const.eventually_lt hw.contMDiff.continuous.continuousAt h5).mono fun q hq =>
        hM q (hwΩ _ _ hq)
    have h7 := hD k p.1 p.2 hpd
    rw [pathDeriv_eq_zero_of_le h.isNormalSection.contMDiff hμ.contMDiff
      (h.isRetraction.eq_zero p hpd) h6, sub_zero] at h7
    exact (h7.trans (mul_le_mul_of_nonneg_right (le_abs_self (D k)) (norm_nonneg _))).trans
      (le_add_of_nonneg_right h4)
  · refine le_trans ((hE k p.1 p.2).trans (le_abs_self (E k))) (le_trans ?_
      (le_add_of_nonneg_left h3))
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hpa (abs_nonneg _)

/-- The section is normal near the part of the curve where `w` is not small. -/
theorem IsCurveSetting.isNormalSection_curveRegion
    (h : IsCurveSetting he u v Ω σ P B d foot R) (hσ : IsTransverseSection he u v σ)
    {w : ℝ → Y → ℝ} (hw : HasBoundedDerivs e w) (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) :
    IsNormalSection he u v (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) σ P B := by
  obtain ⟨C, hC⟩ := h.exists_abs_sub_foot_le hσ hw
  have hd0 := h.isRetraction.pos
  refine h.isNormalSection.of_forall_norm_lt (d := min d (1 / (|C| + 1)))
    (contMDiff_direction he u h.contMDiff_field h.field_ne_zero)
    (fun y => dotProduct_direction_self he u (h.field_ne_zero y)) h.contMDiff
    h.exists_norm_pathDerivs_le (by positivity) fun p hp hpd => hwΩ _ _ ?_
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hpd
  have h3 := neg_le_of_abs_le (hC p.1 p.2 h1)
  have h4 : 1 ≤ w (foot p).1 (foot p).2 := hp h1
  rw [lt_div_iff₀ (by positivity)] at h2
  have h5 := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg (σ p.1 p.2))
  have h6 := norm_nonneg (σ p.1 p.2)
  linarith

/-- Cut-off functions near a part of the curve. The function `χ` is one near the zeros of `σ` where
`f` is positive. -/
theorem IsCurveSetting.exists_cutoffs (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) {w β : ℝ → Y → ℝ} (hw : HasBoundedDerivs e w)
    (hβ : HasBoundedDerivs e β) (hβ01 : ∀ t y, β t y ∈ Icc (0 : ℝ) 1)
    (hβw : ∀ t y, σ t y = 0 → β t y ≠ 0 → 4 ≤ w t y) :
    ∃ M, 0 ≤ M ∧ ∀ a, 0 < a → a ≤ d → M * a ≤ 1 → ∃ (χ f q q' : ℝ → Y → ℝ) (C : ℝ), 0 ≤ C ∧
      (HasBoundedDerivs e χ ∧ HasBoundedDerivs e f ∧ HasBoundedDerivs e q ∧ HasBoundedDerivs e q') ∧
      tsupport (fun p : ℝ × Y => χ p.1 p.2) ⊆ {p | ‖σ p.1 p.2‖ < a ∧ 2 ≤ w p.1 p.2} ∧
      ∀ t y, χ t y ∈ Icc 0 1 ∧ f t y ∈ Icc 0 1 ∧
        (q t y ≠ 0 → a / 6 ≤ ‖σ t y‖ ∧ 1 ≤ w t y) ∧ (q' t y ≠ 0 → a / 6 ≤ ‖σ t y‖ ∧ β t y ≠ 0) ∧
        β t y * (1 - χ t y) ≤ M * a + |q' t y| ∧ f t y * ‖pathGradient e χ t y‖ ≤ C * |q t y| ∧
        ‖pathGradient e χ t y‖ ≤ M + C * |q t y| ∧ (d ≤ ‖σ t y‖ → f t y = 1) ∧ (‖σ t y‖ < d →
          (5 ≤ w (foot (t, y)).1 (foot (t, y)).2 → f t y = 1 ∧ |1 - χ t y| ≤ C * ‖σ t y‖) ∧
          (‖σ t y‖ < a → 2 ≤ w t y → 1 ≤ w (foot (t, y)).1 (foot (t, y)).2)) := by
  obtain ⟨A, hA⟩ := h.exists_abs_sub_foot_le hσ hw
  obtain ⟨A', hA'⟩ := h.exists_abs_sub_foot_le hσ hβ
  have hs := h.isNormalSection.hasBoundedDerivs.1
  have hθ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hθ01 (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hθw (c : ℝ) : HasBoundedDerivs e fun t y => Real.smoothTransition (w t y - c) :=
    hw.comp he (hθ.comp (contDiff_id.sub contDiff_const))
  obtain ⟨G, hG⟩ := (hθw 2).exists_norm_pathGradient_le
  obtain ⟨M, hM0, hMA, hMA', hMG⟩ : ∃ M, 0 ≤ M ∧ A ≤ M ∧ A' ≤ M ∧ G ≤ M :=
    ((eventually_ge_atTop 0).and ((eventually_ge_atTop A).and ((eventually_ge_atTop A').and
      (eventually_ge_atTop G)))).exists
  refine ⟨M, hM0, fun a ha had hMa => ?_⟩
  have hτ {b : ℝ} (hb : 0 < b) : HasBoundedDerivs e (tubeCutoff σ b) :=
    hs.comp he (contDiff_smoothTransition_norm hb)
  have hmul {f g : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) (hg : HasBoundedDerivs e g) :
      HasBoundedDerivs e fun t y => f t y * g t y := hf.bilin he hg (ContinuousLinearMap.mul ℝ ℝ)
  have hsub {f : ℝ → Y → ℝ} (hf : HasBoundedDerivs e f) : HasBoundedDerivs e fun t y => 1 - f t y :=
    hf.comp he (contDiff_const.sub contDiff_id)
  have hχ := hmul (hτ ha) (hθw 2)
  obtain ⟨G', hG'⟩ := hχ.exists_norm_pathGradient_le
  have ha2 := half_pos ha
  refine ⟨fun t y => tubeCutoff σ a t y * Real.smoothTransition (w t y - 2),
    fun t y => 1 - tubeCutoff σ a t y * (1 - Real.smoothTransition (w t y - 3)),
    fun t y => (1 - tubeCutoff σ (a / 2) t y) * Real.smoothTransition (w t y - 1),
    fun t y => (1 - tubeCutoff σ (a / 2) t y) * β t y, |G'| + 3 / a, by positivity,
    ⟨hχ, hsub (hmul (hτ ha) (hsub (hθw 3))), hmul (hsub (hτ ha2)) (hθw 1), hmul (hsub (hτ ha2)) hβ⟩,
    ?_, fun t y => ?_⟩
  · refine (closure_minimal (t := {p : ℝ × Y | ‖σ p.1 p.2‖ ≤ 2 * a / 3 ∧ 2 ≤ w p.1 p.2})
      (fun p hp => ?_) ((isClosed_le hs.contMDiff.continuous.norm continuous_const).inter
        (isClosed_le continuous_const hw.contMDiff.continuous))).trans fun p hp =>
          ⟨hp.1.trans_lt (by linarith), hp.2⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hp
    exact ⟨not_lt.1 fun h3 => h1 (tubeCutoff_eq_zero ha h3.le),
      not_lt.1 fun h3 => h2 (Real.smoothTransition.zero_of_nonpos (by linarith))⟩
  have hg {f g : ℝ → Y → ℝ} (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), f p.1 p.2 = g p.1 p.2) :
      pathGradient e f t y = pathGradient e g t y := by
    simp only [pathGradient, pathDeriv_congr h]
  have hτ1 := tubeCutoff_mem_Icc (σ := σ) (a := a) (t := t) (y := y)
  have hτ2 := tubeCutoff_mem_Icc (σ := σ) (a := a / 2) (t := t) (y := y)
  have hχ1 : tubeCutoff σ a t y * Real.smoothTransition (w t y - 2) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ1.1 (hθ01 _).1, mul_le_one₀ hτ1.2 (hθ01 _).1 (hθ01 _).2⟩
  have hf1 : tubeCutoff σ a t y * (1 - Real.smoothTransition (w t y - 3)) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hτ1.1 (by linarith [(hθ01 (w t y - 3)).2]),
      mul_le_one₀ hτ1.2 (by linarith [(hθ01 (w t y - 3)).2]) (by linarith [(hθ01 (w t y - 3)).1])⟩
  have hq (h : 1 - tubeCutoff σ (a / 2) t y ≠ 0) : a / 6 ≤ ‖σ t y‖ :=
    not_lt.1 fun h1 => h (by rw [tubeCutoff_eq_one ha2 (by linarith), sub_self])
  have hq1 (h : a / 3 ≤ ‖σ t y‖) : tubeCutoff σ (a / 2) t y = 0 :=
    tubeCutoff_eq_zero ha2 (by linarith)
  have hwf (h' : ‖σ t y‖ < a) : |w t y - w (foot (t, y)).1 (foot (t, y)).2| ≤ 1 :=
    (hA t y (h'.trans_le had)).trans ((mul_le_mul hMA h'.le (norm_nonneg _) hM0).trans hMa)
  have hMa0 : 0 ≤ M * a := by positivity
  have hθ1 {x : ℝ} (hx : 1 ≤ x) : Real.smoothTransition x = 1 :=
    Real.smoothTransition.one_of_one_le hx
  -- the gradient
  have hgr :
      pathGradient e (fun t y => tubeCutoff σ a t y * Real.smoothTransition (w t y - 2)) t y = 0 ∨
      (1 - tubeCutoff σ (a / 2) t y) * Real.smoothTransition (w t y - 1) = 1 ∨
      ‖pathGradient e (fun t y => tubeCutoff σ a t y * Real.smoothTransition (w t y - 2)) t y‖ ≤ M ∧
        1 - tubeCutoff σ a t y * (1 - Real.smoothTransition (w t y - 3)) = 0 := by
    rcases lt_or_ge ‖σ t y‖ (a / 3) with h1 | h1
    · have h2 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), ‖σ p.1 p.2‖ < a / 3 :=
        hs.contMDiff.continuous.norm.continuousAt.eventually_lt continuousAt_const h1
      have h3 := hg (f := fun t y => tubeCutoff σ a t y * Real.smoothTransition (w t y - 2))
        (g := fun t y => Real.smoothTransition (w t y - 2)) (h2.mono fun p hp => by
          rw [tubeCutoff_eq_one ha hp.le, one_mul])
      rw [h3]
      rcases lt_or_ge 3 (w t y) with h4 | h4
      · left
        have h5 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), 3 < w p.1 p.2 :=
          continuousAt_const.eventually_lt hw.contMDiff.continuous.continuousAt h4
        rw [hg (g := fun _ _ => 1) (h5.mono fun p hp => hθ1 (by linarith))]
        simp [pathGradient, pathDeriv, frameDeriv_fun_const]
      · refine .inr (.inr ⟨(hG t y).trans hMG, ?_⟩)
        rw [tubeCutoff_eq_one ha h1.le, Real.smoothTransition.zero_of_nonpos (by linarith)]
        norm_num
    · rcases lt_or_ge (w t y) 2 with h2 | h2
      · left
        have h5 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), w p.1 p.2 < 2 :=
          hw.contMDiff.continuous.continuousAt.eventually_lt continuousAt_const h2
        rw [hg (g := fun _ _ => 0) (h5.mono fun p hp => by
          rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero])]
        simp [pathGradient, pathDeriv, frameDeriv_fun_const]
      · right; left
        rw [hq1 h1, hθ1 (by linarith), sub_zero, one_mul]
  have hC := ((hG' t y).trans (le_abs_self G')).trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ 3 / a))
  beta_reduce
  refine ⟨hχ1, ⟨by linarith [hf1.2], by linarith [hf1.1]⟩, fun h1 => ?_, fun h1 => ?_, ?_, ?_, ?_,
    fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 h3 => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h1
    exact ⟨hq h1, not_lt.1 fun h3 => h2 (Real.smoothTransition.zero_of_nonpos (by linarith))⟩
  · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h1
    exact ⟨hq h1, h2⟩
  · rcases le_or_gt (a / 3) ‖σ t y‖ with h1 | h1
    · rw [hq1 h1, sub_zero, one_mul, abs_of_nonneg (hβ01 t y).1]
      refine (mul_le_of_le_one_right (hβ01 t y).1 ?_).trans (le_add_of_nonneg_left hMa0)
      linarith [hχ1.1]
    · refine le_trans ?_ (le_add_of_nonneg_right (abs_nonneg _))
      have h2 : ‖σ t y‖ < a := by linarith
      rw [tubeCutoff_eq_one ha h1.le, one_mul]
      rcases le_or_gt 3 (w t y) with h3 | h3
      · rwa [hθ1 (by linarith), sub_self, mul_zero]
      · have h4 : β (foot (t, y)).1 (foot (t, y)).2 = 0 := by
          by_contra h4
          linarith [hβw _ _ (h.isRetraction.eq_zero (t, y) (h2.trans_le had)) h4,
            neg_le_of_abs_le (hwf h2)]
        have h5 := (le_abs_self _).trans (hA' t y (h2.trans_le had))
        rw [h4, sub_zero] at h5
        refine (mul_le_of_le_one_right (hβ01 t y).1 (by linarith [(hθ01 (w t y - 2)).1])).trans
          (h5.trans (mul_le_mul hMA' h2.le (norm_nonneg _) hM0))
  · rcases hgr with h1 | h1 | h1
    · rw [h1, norm_zero, mul_zero]
      positivity
    · rw [h1, abs_one, mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [hf1.1])).trans hC
    · rw [h1.2, zero_mul]
      positivity
  · rcases hgr with h1 | h1 | h1
    · rw [h1, norm_zero]
      positivity
    · rw [h1, abs_one, mul_one]
      exact hC.trans (le_add_of_nonneg_left hM0)
    · exact h1.1.trans (le_add_of_nonneg_right (by positivity))
  · rw [tubeCutoff_eq_zero ha (by linarith), zero_mul, sub_zero]
  · have h3 (h3 : a / 3 ≤ ‖σ t y‖) : 1 ≤ (|G'| + 3 / a) * ‖σ t y‖ := by
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 3 / a)
      rw [show 3 / a * (a / 3) = 1 by field_simp] at h4
      linarith [mul_nonneg (abs_nonneg G') (norm_nonneg (σ t y))]
    rcases lt_or_ge ‖σ t y‖ a with h4 | h4
    · have h5 : 4 ≤ w t y := by linarith [neg_le_of_abs_le (hwf h4)]
      rw [hθ1 (by linarith), hθ1 (by linarith), sub_self, mul_zero, sub_zero, mul_one]
      refine ⟨rfl, ?_⟩
      rw [abs_of_nonneg (by linarith [hτ1.2])]
      rcases lt_or_ge ‖σ t y‖ (a / 3) with h6 | h6
      · rw [tubeCutoff_eq_one ha h6.le, sub_self]
        positivity
      · linarith [h3 h6, hτ1.1]
    · rw [tubeCutoff_eq_zero ha (by linarith), zero_mul, zero_mul, sub_zero, abs_one]
      exact ⟨rfl, h3 (by linarith)⟩
  · linarith [neg_le_of_abs_le (hwf h2), le_of_abs_le (hwf h2)]

/-- The sum of the errors. -/
private theorem exists_le_of_cutoffs {K δ M C₁ C₂ C₃ C₄ C₅ C₆ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (hM : 0 ≤ M) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) (h4 : 0 ≤ C₄) (h5 : 0 ≤ C₅) :
    ∃ C, ∀ {a t x y m m' v z D F S X X' b b' : ℝ}, 0 ≤ a → a ≤ 1 → 0 ≤ t → t ≤ 1 → 0 ≤ x → 0 ≤ y →
      v ≤ x → m ≤ C₅ * t * (x + y) → m' ≤ C₆ * t * (x + y) → z ≤ y + M * x + C₃ * m →
      D ≤ C₄ * (a * z + (a + a) * v) → F ≤ D + y + C₃ * m → S ≤ z + D → X' ≤ X + C₂ * t * x →
      b' ≤ K * (F + X') + δ * v + C₁ * t * (v + S) → b ≤ b' + M * a * x + m' →
        b ≤ K * (y + X) + δ * x + ((K * C₄ * (3 + M) + M) * a + C * t) * (x + y) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + M + C₃ * C₅ + C₄ * (3 + M) + C₄ * C₃ * C₅ := ⟨_, rfl⟩
  refine ⟨K * C₃ * C₅ * (C₄ + 1) + K * C₂ + C₁ * (1 + c) + C₆, ?_⟩
  intro a t x y m m' v z D F S X X' b b' ha ha1 ht ht1 hx hy hv hm hm' hz hD hF hS hX hb' hb
  have hN : 0 ≤ x + y := add_nonneg hx hy
  obtain ⟨N, hN'⟩ : ∃ N, N = x + y := ⟨_, rfl⟩
  rw [← hN'] at hm hm' hN ⊢
  have h6 := mul_le_mul_of_nonneg_left hm h3
  have h7 : 0 ≤ C₃ * C₅ * N := by positivity
  have h8 : 0 ≤ C₄ * (3 + M) * N := by positivity
  have e1 : z ≤ (1 + M) * N + C₃ * C₅ * t * N := by
    have h9 : M * x ≤ M * N := mul_le_mul_of_nonneg_left (by linarith) hM
    linarith
  have e2 : D ≤ C₄ * (3 + M) * a * N + C₄ * C₃ * C₅ * t * N := by
    refine hD.trans ?_
    have h9 := mul_le_mul_of_nonneg_left e1 ha
    have h10 : a * (C₃ * C₅ * N * t) ≤ C₃ * C₅ * N * t :=
      mul_le_of_le_one_left (mul_nonneg h7 ht) ha1
    have h11 : (a + a) * v ≤ (a + a) * N := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h12 : a * z + (a + a) * v ≤ (3 + M) * a * N + C₃ * C₅ * t * N := by linarith
    linarith [mul_le_mul_of_nonneg_left h12 h4]
  have e3 : F ≤ y + C₄ * (3 + M) * a * N + C₃ * C₅ * (C₄ + 1) * t * N := by linarith
  have e4 : S ≤ c * N := by
    have h9 : C₃ * C₅ * N * t ≤ C₃ * C₅ * N := mul_le_of_le_one_right h7 ht1
    have h10 : C₄ * (3 + M) * N * a ≤ C₄ * (3 + M) * N := mul_le_of_le_one_right h8 ha1
    rw [hc]
    linarith [mul_le_mul_of_nonneg_left h9 h4]
  have e5 : C₁ * t * (v + S) ≤ C₁ * t * ((1 + c) * N) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e6 : C₂ * t * x ≤ C₂ * t * N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have e7 := mul_le_mul_of_nonneg_left (add_le_add e3 (hX.trans (add_le_add_right e6 X))) hK
  have e8 : δ * v ≤ δ * x := mul_le_mul_of_nonneg_left hv hδ
  have e9 : M * a * x ≤ M * a * N := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The estimate near a part of the curve**, for variations on the whole product and approximate
solutions. The function `w` measures the distance from the end of the region where the section is
normal. The part is cut off by the function `β`. -/
theorem HasCurveBound.exists_pathMean_smul_le {κ m₀ s K δ : ℝ} {g : ℂ → ℝ} {μ w β : ℝ → Y → ℝ}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {G : ι → ℝ → ℝ → Y → SpinorPair}
    {H : ι' → ℝ → ℝ → Y → SpinorPair} {Z Z' : Set (ℝ × Y)}
    (hE : HasCurveBound he u v κ g σ P B d foot s G H Z Z' K δ) (hG : IsConcentrated e σ Z' G)
    (hH : IsConcentrated e σ Z' H) (h : IsCurveSetting he u v Ω σ P B d foot R)
    (hσ : IsTransverseSection he u v σ) (hg : IsProfile κ g) (hκ : 0 < κ)
    (hμ : HasBoundedDerivs e μ) (hm : 0 < m₀) (hμm : ∀ t y, m₀ ≤ μ t y)
    (hμσ : ∃ M, ∀ p ∈ Ω, |μ p.1 p.2 - 1| ≤ M * ‖σ p.1 p.2‖ ^ 2) (hw : HasBoundedDerivs e w)
    (hwΩ : ∀ t y, 0 < w t y → (t, y) ∈ Ω) (hZ : ∀ t y, (t, y) ∈ Z' → σ t y = 0 → 5 ≤ w t y)
    (hβ : HasBoundedDerivs e β) (hβ01 : ∀ t y, β t y ∈ Icc (0 : ℝ) 1)
    (hβΩ : ∀ t y, β t y ≠ 0 → (t, y) ∈ Ω) (hβw : ∀ t y, β t y ≠ 0 → σ t y = 0 → 4 ≤ w t y)
    (hβZ : ∀ p ∈ tsupport fun p : ℝ × Y => β p.1 p.2, σ p.1 p.2 = 0 → p ∈ Z)
    (hs : s = 1 ∨ s = -1) (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ a > 0, M * a ≤ 1 → ∃ C ρ₀ : ℝ, ∀ (ρ : ℝ) (A φ : ℝ → Y → ℍ[ℝ])
      (U : ℝ → Y → SpinorPair) (c : ι → ℝ), ρ₀ ≤ ρ →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => A p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × Y => φ p.1 p.2) →
      (∀ p ∈ Ω, ‖A p.1 p.2 - (vortexForm he u v g ρ P σ p.1 p.2 + strengthForm e v μ p.1 p.2)‖ ≤ a ∧
        ‖φ p.1 p.2 - √(μ p.1 p.2) • vortexSpinor κ g ρ σ B p.1 p.2‖ ≤ a) → IsTestField univ U →
        let F := fun t y => pathHessian he u s A φ U t y + ∑ i, c i • G i ρ t y
        pathMean e (fun t y => β t y • U t y) + ‖c‖ ≤ K * (pathMean e F +
            ∑ i, |∫ p : ℝ × Y, ⟪H i ρ p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))|) +
          δ * (pathMean e U + ‖c‖) + (M * a + C / ρ) * (pathMean e U + ‖c‖ + pathMean e F) := by
  have hv : HasBoundedDerivs e v := ⟨h.contMDiff, h.exists_norm_pathDerivs_le⟩
  have hn := contMDiff_direction he u h.contMDiff_field h.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (h.field_ne_zero y)
  obtain ⟨M, hM0, hcut⟩ := h.exists_cutoffs hσ hw hβ hβ01 fun t y h0 hb => hβw t y hb h0
  obtain ⟨N, hN0, hN⟩ := hG.exists_pathMean_sum_le he
  have hσ₁ : IsNormalSection he u v {p | 1 ≤ w p.1 p.2} σ P B :=
    h.isNormalSection.mono fun p hp => hwΩ _ _ (zero_lt_one.trans_le hp)
  obtain ⟨C₄, hC₄, h4⟩ := hσ₁.exists_pathMean_sub_le h.contMDiff_field h.field_ne_zero hv
    h.dotProduct_self hg hκ hμ hm hμm (h.exists_abs_pathDeriv_le hσ hμ hw hwΩ hμσ)
  have hd0 := h.isRetraction.pos
  have hM1 : 0 ≤ K * C₄ * (3 + (M + N)) + (M + N) := by positivity
  refine ⟨K * C₄ * (3 + (M + N)) + (M + N) + (1 / d + C₄ + 1), by positivity, fun a ha hMa => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ : a ≤ d ∧ M * a ≤ 1 ∧ C₄ * a ≤ 1 ∧ a ≤ 1 := by
    have h5 : 0 ≤ K * C₄ * (3 + (M + N)) * a := by positivity
    have h6 : 0 ≤ M * a := by positivity
    have h7 : 0 ≤ C₄ * a := by positivity
    have h8 : 0 ≤ 1 / d * a := by positivity
    have h9 : 0 ≤ N * a := by positivity
    refine ⟨?_, by linarith, by linarith, by linarith⟩
    rw [← div_le_one hd0, div_eq_mul_one_div, mul_comm]
    linarith
  obtain ⟨χ, f, q, q', C₃, hC₃, ⟨hχ, hf, hq, hq'⟩, hχs, hp⟩ := hcut a ha a1 a2
  choose hχ01 hf01 hq0 hq0' hβχ hfχ hχ' hf1 hfoot using hp
  have hχ1 (t : ℝ) (y : Y) (hy : (t, y) ∈ Z') (h0 : σ t y = 0) : χ t y = 1 := by
    have h5 := ((hfoot t y (by rwa [h0, norm_zero])).1
      (by rw [h.isRetraction.eq_self (t, y) h0]; exact hZ t y hy h0)).2
    rw [h0, norm_zero, mul_zero] at h5
    exact (sub_eq_zero.1 (abs_nonpos_iff.1 h5)).symm
  obtain ⟨C₂, hC₂, h2⟩ := hH.exists_cutoff_le he hχ hχ1
  obtain ⟨C₇, hC₇, h7⟩ := hG.exists_cutoff_le he hχ hχ1
  have hZ' (p : ℝ × Y) (hp : p ∈ curveRegion σ d foot Z') (h5 : ‖σ p.1 p.2‖ < d) :
      5 ≤ w (foot p).1 (foot p).2 := hZ _ _ (hp h5) (h.isRetraction.eq_zero p h5)
  obtain ⟨C₁, ρ₁, h1⟩ := hE (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) β f
    (h.isNormalSection_curveRegion hσ hw hwΩ) (fun p q hp hq hpq h5 _ => hpq ▸ h5 hp)
    (fun p hp hd => le_trans (by norm_num) (hZ' p hp hd)) hβ hβ01 hβZ hf.contMDiff.continuous
    fun p hp => by
      rcases lt_or_ge ‖σ p.1 p.2‖ d with h5 | h5
      · exact ((hfoot _ _ h5).1 (hZ' p hp h5)).1
      · exact hf1 _ _ h5
  obtain ⟨C₅, ρ₅, h5⟩ := h.isNormalSection.exists_pathMean_smul_le_of_strength h.contMDiff_field
    h.field_ne_zero hv h.dotProduct_self hg hκ hμ hm hμm (by positivity : 0 < a / 6) hq
    fun t y h => (hq0 t y h).1
  obtain ⟨C₆, ρ₆, h6⟩ := h.isNormalSection.exists_pathMean_smul_le_of_strength h.contMDiff_field
    h.field_ne_zero hv h.dotProduct_self hg hκ hμ hm hμm (by positivity : 0 < a / 6) hq'
    fun t y h => (hq0' t y h).1
  obtain ⟨C, hfin⟩ := exists_le_of_cutoffs (C₆ := |C₆| * (1 + N)) hK hδ (add_nonneg hM0 hN0)
    (abs_nonneg C₁) (add_nonneg hC₂ hC₇) hC₃ hC₄.le (by positivity : 0 ≤ |C₅| * (1 + N))
  refine ⟨C, max (max 1 (1 / a)) (max ρ₁ (max ρ₅ ρ₆)), fun ρ A φ U c hρ hA hφ hAφ hU => ?_⟩
  intro F
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρa⟩, r1, r5, r6⟩ := hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨hA₀, hφ₀⟩ := contMDiff_vortexForm_vortexSpinor (κ := κ) hg hρ0 hn hn1 h.contMDiff
    h.dotProduct_self h.isNormalSection.contMDiff h.isNormalSection.contMDiff_form
    h.isNormalSection.contMDiff_spinor h.isNormalSection.imQ_mul
  -- the variations
  have htest {b : ℝ → Y → ℝ} (hb : HasBoundedDerivs e b) {W : ℝ → Y → SpinorPair}
      (hW : IsTestField univ W) : IsTestField univ fun t y => b t y • W t y :=
    hW.smul_of_tsupport hb.contMDiff (subset_univ _)
  have hL {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) :
      IsTestField univ (pathHessian he u s A φ W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA hφ s
  have hL₀ {W : ℝ → Y → SpinorPair} (hW : IsTestField univ W) : IsTestField univ
      (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B) W) :=
    hW.pathHessian (he := he) h.contMDiff_field h.field_ne_zero hA₀ hφ₀ s
  have hV := htest hχ hU
  have hVχ : IsTestField ({p : ℝ × Y | 1 ≤ w p.1 p.2} ∩ {p | ‖σ p.1 p.2‖ < a})
      fun t y => χ t y • U t y :=
    hU.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp => ⟨one_le_two.trans hp.2, hp.1⟩)
  have hVc : IsTestField (curveRegion σ d foot {p | 1 ≤ w p.1 p.2}) fun t y => χ t y • U t y :=
    hU.smul_of_tsupport hχ.contMDiff (hχs.trans fun p hp hd => (hfoot _ _ hd).2 hp.1 hp.2)
  have hnear (t : ℝ) (y : Y) (hp : (t, y) ∈ Ω) :
      ‖A t y - (vortexForm he u v g ρ P σ t y + strengthForm e v μ t y)‖ ≤ 1 ∧
        ‖φ t y - √(μ t y) • vortexSpinor κ g ρ σ B t y‖ ≤ 1 :=
    (hAφ (t, y) hp).imp (·.trans a4) (·.trans a4)
  have e1 := h1 ρ r1 _ c hVc
  have e2 := (h2 ρ hρ1).2 U hU
  have e7 := (h7 ρ hρ1).1 c
  have e4 := h4 s a ρ a A φ _ hs a3 ((div_le_iff₀' ha).1 hρa) ha ha.le hA hφ
    (fun p hp _ => hAφ p (hwΩ _ _ (zero_lt_one.trans_le hp))) hVχ
  have e5 := h5 s ρ A φ U hs r5 hA hφ (fun t y h => hnear t y (hwΩ _ _
    (zero_lt_one.trans_le (hq0 t y h).2))) hU
  have e6 := h6 s ρ A φ U hs r6 hA hφ (fun t y h => hnear t y (hβΩ _ _ (hq0' t y h).2)) hU
  have hsm (t : ℝ) (y : Y) := pathHessian_smul (he := he) (u := u) (s := s) (A := A) (φ := φ)
    (hχ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp))
      (hU.1.mdifferentiableAt (x := (t, y)) (by simp))
  -- the parts
  have hLU := hL hU
  have hLV := hL hV
  have hqU := htest hq hU
  have hGc := hG.isTestField_sum hρ1 c
  have hF : IsTestField univ F :=
    ⟨hLU.1.add hGc.1, (hLU.isCompactPath.add hGc.isCompactPath).2, subset_univ _⟩
  have hχG := htest (b := fun t y => 1 - χ t y) (hχ.comp he (contDiff_const.sub contDiff_id)) hGc
  have hW := hLV.sub (htest hχ hLU)
  have hWn (t : ℝ) (y : Y) : ‖pathHessian he u s A φ (fun t y => χ t y • U t y) t y -
      χ t y • pathHessian he u s A φ U t y‖ = ‖pathGradient e χ t y‖ * ‖U t y‖ := by
    rw [hsm, add_sub_cancel_left, norm_pathSymbol hs]
  have hqn (t : ℝ) (y : Y) : ‖q t y • U t y‖ = |q t y| * ‖U t y‖ := norm_smul _ _
  have hle {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (W : SpinorPair) : ‖b • W‖ ≤ ‖W‖ := by
    rw [norm_smul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg W) hb.2
  have hv' : pathMean e (fun t y => χ t y • U t y) ≤ 1 * pathMean e U :=
    pathMean_le_mul he zero_le_one hU fun t y => by
      rw [one_mul]
      exact hle (hχ01 t y) _
  have hLU' := hF.pathMean_le_add he hGc (F := pathHessian he u s A φ U) zero_le_one zero_le_one
    fun t y => by
      rw [one_mul, one_mul]
      refine le_of_eq_of_le (congrArg norm ?_) (norm_sub_le (F t y) _)
      exact (add_sub_cancel_right _ _).symm
  have hz₁ := hU.pathMean_le_add he hqU hM0 hC₃ fun t y => by
    rw [hWn, hqn, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hχ' t y) (norm_nonneg _)
  have hz := hLU.pathMean_le_add he hW (F := pathHessian he u s A φ fun t y => χ t y • U t y)
    zero_le_one zero_le_one fun t y => by
      rw [one_mul, one_mul]
      refine (norm_le_norm_add_norm_sub' _ (χ t y • pathHessian he u s A φ U t y)).trans
        (add_le_add_left ?_ _)
      exact hle (hχ01 t y) _
  have hD := hLV.pathMean_le_add he ((hL₀ hV).sub hLV)
    (F := pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      fun t y => χ t y • U t y) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _
  have hLG : IsTestField univ fun t y => pathHessian he u s A φ (fun t y => χ t y • U t y) t y +
      ∑ i, c i • G i ρ t y :=
    ⟨hLV.1.add hGc.1, (hLV.isCompactPath.add hGc.isCompactPath).2, subset_univ _⟩
  have hF₀ := ((hL₀ hV).sub hLV).pathMean_le_add he (htest hf hLG) (F := fun t y => f t y •
    (pathHessian he u s (vortexForm he u v g ρ P σ) (vortexSpinor κ g ρ σ B)
      (fun t y => χ t y • U t y) t y + ∑ i, c i • G i ρ t y)) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul]
        refine (norm_le_norm_sub_add _ (f t y • (pathHessian he u s A φ
          (fun t y => χ t y • U t y) t y + ∑ i, c i • G i ρ t y))).trans (add_le_add_left ?_ _)
        rw [← smul_sub, add_sub_add_right_eq_sub]
        exact hle (hf01 t y) _
  have hχF := htest hχ hF
  have hA₁ : IsTestField univ fun t y => χ t y • F t y + (1 - χ t y) • ∑ i, c i • G i ρ t y :=
    ⟨hχF.1.add hχG.1, (hχF.isCompactPath.add hχG.isCompactPath).2, subset_univ _⟩
  have hA₂ := hF.pathMean_le_add he hχG (F := fun t y =>
    χ t y • F t y + (1 - χ t y) • ∑ i, c i • G i ρ t y) zero_le_one zero_le_one fun t y => by
      rw [one_mul, one_mul]
      exact (norm_add_le _ _).trans (add_le_add_left (hle (hχ01 t y) _) _)
  have hF₁ := hA₁.pathMean_le_add he hqU (F := fun t y => f t y •
    (pathHessian he u s A φ (fun t y => χ t y • U t y) t y + ∑ i, c i • G i ρ t y)) zero_le_one hC₃
      fun t y => by
        have h8 : pathHessian he u s A φ (fun t y => χ t y • U t y) t y + ∑ i, c i • G i ρ t y =
            (χ t y • F t y + (1 - χ t y) • ∑ i, c i • G i ρ t y) +
              pathSymbol s (pathGradient e χ t y) (U t y) := by
          rw [hsm, smul_add, sub_smul, one_smul]
          abel
        rw [h8, smul_add, one_mul]
        refine (norm_add_le _ _).trans (add_le_add (hle (hf01 t y) _) ?_)
        rw [norm_smul, norm_pathSymbol hs, hqn, Real.norm_of_nonneg (hf01 t y).1, ← mul_assoc,
          ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hfχ t y) (norm_nonneg _)
  have hb₁ := hU.pathMean_le_add he (htest hq' hU) (F := fun t y => β t y • U t y -
    β t y • χ t y • U t y) (by positivity : 0 ≤ M * a) zero_le_one fun t y => by
      have h7 : β t y • U t y - β t y • χ t y • U t y = (β t y * (1 - χ t y)) • U t y := by
        rw [mul_sub, mul_one, sub_smul, mul_smul]
      rw [h7, one_mul, norm_smul, norm_smul, Real.norm_eq_abs (q' t y), ← add_mul,
        Real.norm_of_nonneg (mul_nonneg (hβ01 t y).1 (by linarith [(hχ01 t y).2]))]
      exact mul_le_mul_of_nonneg_right (hβχ t y) (norm_nonneg _)
  have hb := (htest hβ hV).pathMean_le_add he ((htest hβ hU).sub (htest hβ hV))
    (F := fun t y => β t y • U t y) zero_le_one zero_le_one fun t y => by
        rw [one_mul, one_mul]
        exact norm_le_norm_add_norm_sub' _ _
  simp only [one_mul] at hv' hLU' hz₁ hz hD hF₀ hF₁ hA₂ hb₁ hb
  -- the sum
  have hU0 := pathMean_nonneg (e := e) U
  have hF0 := pathMean_nonneg (e := e) F
  have hc0 := norm_nonneg c
  have ht0 : 0 ≤ ρ⁻¹ := inv_nonneg.2 hρ0.le
  replace hLU' := hLU'.trans (add_le_add_right (hN ρ c hρ1) _)
  have hMc : 0 ≤ M * ‖c‖ := by positivity
  have hNU : 0 ≤ N * pathMean e U := by positivity
  have hr {C r : ℝ} (h : ρ * r ≤ C * (pathMean e U + pathMean e (pathHessian he u s A φ U))) :
      r ≤ |C| * (1 + N) * ρ⁻¹ * (pathMean e U + ‖c‖ + pathMean e F) := by
    have h8 := h.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
      (add_nonneg hU0 (pathMean_nonneg _)))
    rw [mul_right_comm, ← div_eq_mul_inv, le_div_iff₀' hρ0, mul_assoc]
    refine h8.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
    linarith [mul_nonneg hN0 hF0]
  have hC (C : ℝ) {r : ℝ} (hr : 0 ≤ r) : C / ρ * r ≤ |C| * ρ⁻¹ * r := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) ht0) hr
  have e7' : pathMean e (fun t y => (1 - χ t y) • ∑ i, c i • G i ρ t y) ≤ C₇ * ρ⁻¹ * ‖c‖ := by
    rw [mul_right_comm, ← div_eq_mul_inv]
    exact (le_div_iff₀' hρ0).2 e7
  have k1 : pathMean e (pathHessian he u s A φ fun t y => χ t y • U t y) ≤ pathMean e F +
      (M + N) * (pathMean e U + ‖c‖) + C₃ * pathMean e (fun t y => q t y • U t y) := by linarith
  have k2 := e4.trans (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right hc0) (add_nonneg ha.le ha.le)) _) hC₄.le)
  have k3 := add_le_add e2 (le_refl (C₇ * ρ⁻¹ * ‖c‖))
  have k4 := e1.trans (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_left
    (hF₀.trans (add_le_add_right (hF₁.trans (add_le_add_left (hA₂.trans
      (add_le_add_right e7' _)) _)) _)) _) hK) _) (hC C₁ (add_nonneg (add_nonneg (pathMean_nonneg _)
        hc0) (pathMean_nonneg _))))
  have k5 : ∑ i, |∫ p : ℝ × Y, ⟪H i ρ p.1 p.2, χ p.1 p.2 • U p.1 p.2⟫
      ∂(volume.prod (frameVolume e))| + C₇ * ρ⁻¹ * ‖c‖ ≤
        ∑ i, |∫ p : ℝ × Y, ⟪H i ρ p.1 p.2, U p.1 p.2⟫ ∂(volume.prod (frameVolume e))| +
          (C₂ + C₇) * ρ⁻¹ * (pathMean e U + ‖c‖) := by
    rw [div_eq_mul_inv] at k3
    have h8 : 0 ≤ C₂ * ρ⁻¹ * ‖c‖ := by positivity
    have h9 : 0 ≤ C₇ * ρ⁻¹ * pathMean e U := by positivity
    linarith
  have k6 : M * a * pathMean e U ≤ (M + N) * a * (pathMean e U + ‖c‖) := by gcongr <;> linarith
  replace hfin := hfin ha.le a4 ht0 (inv_le_one_of_one_le₀ hρ1) (add_nonneg hU0 hc0) hF0
    (add_le_add_left hv' ‖c‖) (hr e5) (hr e6) k1 k2 le_rfl hD k5
    (k4.trans (by linarith)) (b := pathMean e (fun t y => β t y • U t y) + ‖c‖) (by linarith)
  refine hfin.trans (add_le_add_right (mul_le_mul_of_nonneg_right ?_
    (add_nonneg (add_nonneg hU0 hc0) hF0)) _)
  rw [div_eq_mul_inv]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ha.le) _

end SeibergWitten.VortexSurface

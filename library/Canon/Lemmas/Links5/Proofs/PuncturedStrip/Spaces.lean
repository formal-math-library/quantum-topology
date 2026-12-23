/-
The good right-hand sides of the punctured strip as classes in `L^p`.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.WeightedOperator
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Ends

/-!
# Right-hand sides of the punctured strip

The operators on the punctured strip carry a scale `w`, which tends to one at its two ends and is
of the order of the derivative of the coordinate at each puncture.  Good right-hand sides over `w`,
times the scale of the cylindrical metric, are in `L^p` and dense there, also with a small
exponential weight, and converge when the weight goes to zero.

## Main definitions

* `Links5.IsStripScale`: the scales of the operators.
* `Links5.stripClass`: the class of a right-hand side with a weight.

## Main results

* `Links5.eventually_stripClass`: the weighted right-hand sides converge.
* `Links5.dense_stripClass`: density.
-/

open Set Filter MeasureTheory FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Punctured (moveTime puncturedStrip scale)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped ContDiff Real Topology ENNReal NNReal

noncomputable section

namespace Links5

variable {C : Finset ℝ} {c : ℝ} {d : ℕ} {w : ℝ × ℝ → ℝ}

/-- The scale is at most that of a triangle. -/
theorem scale_le_scale_zero (hc : c ∈ C) (x : ℝ × ℝ) :
    scale C x ≤ scale ({0} : Finset ℝ) (moveTime c x) := by
  have h := Punctured.cornerDeriv_moveTime c c x
  rw [sub_self] at h
  refine inv_anti₀ (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity _ _)))
    (Real.sqrt_le_sqrt (add_le_add le_rfl ?_))
  rw [Finset.sum_singleton, h]
  exact Finset.single_le_sum (f := fun c => ‖cornerDeriv c (Complex.equivRealProdCLM.symm x)‖ ^ 2)
    (fun _ _ => sq_nonneg _) hc

/-- The scaled derivative of the weight is bounded in the open strip. -/
theorem scale_mul_norm_fderiv_stripWeight_le {x : ℝ × ℝ} (hx : x ∈ openStrip) :
    scale C x * ‖fderiv ℝ (stripWeight C) x‖ ≤ 3 * C.card := by
  have hmem : ∀ c, moveTime c x ∈ openStrip := fun c => ⟨hx.1, mem_univ _⟩
  have hd : ∀ c ∈ C, HasFDerivAt (fun x => endWeight (moveTime c x))
      (fderiv ℝ endWeight (moveTime c x)) x := fun c _ => by
    have h := ((contDiffAt_endWeight (openStrip_subset_triangleStrip (hmem c))).differentiableAt
      (by simp)).hasFDerivAt
    have h' : HasFDerivAt (moveTime c) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) x := by
      rw [moveTime_eq_add]
      exact (hasFDerivAt_id x).add_const _
    have h'' := h.comp x h'
    rwa [ContinuousLinearMap.comp_id] at h''
  have hs : HasFDerivAt (stripWeight C) (∑ c ∈ C, fderiv ℝ endWeight (moveTime c x)) x :=
    HasFDerivAt.fun_sum hd
  rw [hs.fderiv]
  have h0 := (Punctured.scale_spec C x).1.le
  calc scale C x * ‖∑ c ∈ C, fderiv ℝ endWeight (moveTime c x)‖
      ≤ ∑ c ∈ C, scale C x * ‖fderiv ℝ endWeight (moveTime c x)‖ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) h0
    _ ≤ ∑ _c ∈ C, 3 := Finset.sum_le_sum fun c hc =>
        (mul_le_mul_of_nonneg_right (scale_le_scale_zero hc x) (norm_nonneg _)).trans
          (scale_mul_norm_fderiv_endWeight_le (hmem c))
    _ = 3 * C.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **The scales of the operators:** positive and smooth on the punctured strip, tending to one at
its two ends, and of the order of the derivative of the coordinate at each puncture. -/
structure IsStripScale (C : Finset ℝ) (w : ℝ × ℝ → ℝ) : Prop where
  pos : ∀ x ∈ puncturedStrip C, 0 < w x
  contDiffOn : ContDiffOn ℝ ∞ w (puncturedStrip C)
  endLimit : ∀ σ : ℤˣ, EndLimit w (fun _ => 1) σ
  endLimit_inv : ∀ σ : ℤˣ, EndLimit (fun x => (w x)⁻¹) (fun _ => 1) σ
  factor : ∀ c ∈ C, ∃ l : ℝ → ℂ,
    EndLimit (fun q => (w (puncturePoint c q) : ℂ) / cornerDerivative q) l (-1)
  factor_inv : ∀ c ∈ C, ∃ l : ℝ → ℂ,
    EndLimit (fun q => cornerDerivative q / (w (puncturePoint c q) : ℂ)) l (-1)

/-- A function with bounded derivatives at an end is bounded there. -/
theorem eventually_norm_le_of_bounds {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {σ : ℤˣ} {T : ℝ} (h : HasBoundedDerivs (f ∘ endMap σ) T) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ s : ℝ in atTop, ∀ x ∈ strip, s ≤ ((σ : ℤ) : ℝ) * x.2 → ‖f x‖ ≤ M := by
  obtain ⟨M, hM⟩ := h.2 0
  refine ⟨|M|, abs_nonneg M, (eventually_ge_atTop T).mono fun s hs x hx hxs => ?_⟩
  have h1 := hM (endMap σ x) ⟨(endMap_mem_strip σ hx).1, by rw [endMap_apply]; exact hs.trans hxs⟩
  rw [norm_iteratedFDerivWithin_zero, Function.comp_apply, endMap_endMap] at h1
  exact h1.trans (le_abs_self M)

/-- A function with a limit at an end is bounded there. -/
theorem eventually_norm_le_of_endLimit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (h : EndLimit f l σ) :
    ∃ M, 0 ≤ M ∧ ∀ᶠ s : ℝ in atTop, ∀ x ∈ strip, s ≤ ((σ : ℤ) : ℝ) * x.2 → ‖f x‖ ≤ M :=
  let ⟨_, _, _, _, _, _, _, hb, _⟩ := h.exists_bounds_ge 0
  eventually_norm_le_of_bounds hb

/-- **The two scales.**  The scale of the cylindrical metric is at most a multiple of that of the
operators. -/
theorem IsStripScale.exists_scale_le (hw : IsStripScale C w) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ puncturedStrip C, scale C x / w x ≤ M := by
  obtain ⟨M₀, hM₀⟩ := exists_scaleRatio_le
  obtain ⟨_, _, hm, -⟩ := exists_endLimit_cornerFactor
  obtain ⟨M₁, hM₁, h₁⟩ := eventually_norm_le_of_endLimit hm
  have hfac : ∀ c ∈ C, ∃ M, 0 ≤ M ∧ ∀ᶠ s : ℝ in atTop, ∀ q ∈ strip, q.2 ≤ -s →
      ‖cornerDerivative q / (w (puncturePoint c q) : ℂ)‖ ≤ M := fun c hc => by
    obtain ⟨l, hl⟩ := hw.factor_inv c hc
    obtain ⟨M, hM, h⟩ := eventually_norm_le_of_endLimit hl
    exact ⟨M, hM, h.mono fun s hs q hq hqs => hs q hq (by simp; linarith)⟩
  choose! M₂ hM₂ h₂ using hfac
  have hinv : ∀ σ : ℤˣ, ∃ M, 0 ≤ M ∧ ∀ᶠ s : ℝ in atTop, ∀ x ∈ strip,
      s ≤ ((σ : ℤ) : ℝ) * x.2 → ‖(w x)⁻¹‖ ≤ M := fun σ =>
    eventually_norm_le_of_endLimit (hw.endLimit_inv σ)
  choose M₃ hM₃ h₃ using hinv
  obtain ⟨s, hs₁, hs₂, hs₃, hs₄⟩ := (h₁.and (((Finset.eventually_all C).2 fun c hc =>
    h₂ c hc).and ((h₃ 1).and (h₃ (-1))))).exists
  obtain ⟨S, hS, hSs, hcases⟩ := punctured_cases C s
  have hcont : ContinuousOn (fun x => scale C x / w x) (puncturedStrip C) := by
    refine ContinuousOn.div ?_ hw.contDiffOn.continuousOn fun x hx => (hw.pos x hx).ne'
    exact (Real.continuous_sqrt.comp_continuousOn Punctured.continuousOn_puncturedDensity).inv₀
      fun x _ => (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity _ x))).ne'
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hcont.mono hSs)
  have hsum : 0 ≤ ∑ c ∈ C, M₂ c := Finset.sum_nonneg hM₂
  have h0 : 0 ≤ |M₀| * M₁ * ∑ c ∈ C, M₂ c := by positivity
  refine ⟨|D| + M₃ 1 + M₃ (-1) + |M₀| * M₁ * ∑ c ∈ C, M₂ c, by
    linarith [abs_nonneg D, hM₃ 1, hM₃ (-1)], fun x hx => ?_⟩
  have hwx := hw.pos x hx
  have hend : ∀ {M : ℝ}, ‖(w x)⁻¹‖ ≤ M → scale C x / w x ≤ M := fun h => by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hwx)] at h
    rw [div_eq_mul_inv]
    exact (mul_le_of_le_one_left (inv_nonneg.2 hwx.le) (Punctured.scale_spec C x).2.1).trans h
  rcases hcases x hx with hm' | ht | ⟨c, hc, q, hq, hq0, hqs, rfl⟩
  · linarith [((le_abs_self _).trans (hD x hm')).trans (le_abs_self D), hM₃ 1, hM₃ (-1)]
  · rcases le_abs.1 ht with h | h
    · linarith [hend (hs₃ x hx.1 (by simpa using h)), abs_nonneg D, hM₃ (-1)]
    · linarith [hend (hs₄ x hx.1 (by simpa using h)), abs_nonneg D, hM₃ 1]
  · have hq' : cornerPoint q ∈ triangleStrip := by
      simpa using (mem_puncturedStrip_iff.1 hx).2 c hc
    have hk := cornerDerivative_ne_zero hq0
    have hρ := triangleWeight_pos hq'.2
    have h1 : scale C (puncturePoint c q) ≤ |M₀| * triangleWeight (cornerPoint q) := by
      refine (scale_le_scale_zero hc _).trans ?_
      rw [moveTime_puncturePoint, ← div_le_iff₀ hρ]
      exact (hM₀ _ hq').trans (le_abs_self M₀)
    have h2 := hs₁ q hq (by simp; linarith)
    have h3 := hs₂ c hc q hq hqs
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
      div_le_iff₀ (norm_pos_iff.2 hk)] at h2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hwx, div_le_iff₀ hwx] at h3
    have h4 := Finset.single_le_sum (f := M₂) hM₂ hc
    have h5 : scale C (puncturePoint c q) / w (puncturePoint c q) ≤
        |M₀| * M₁ * ∑ c ∈ C, M₂ c := by
      rw [div_le_iff₀ hwx]
      calc scale C (puncturePoint c q) ≤ |M₀| * (M₁ * (M₂ c * w (puncturePoint c q))) :=
            h1.trans (mul_le_mul_of_nonneg_left
              (h2.trans (mul_le_mul_of_nonneg_left h3 hM₁)) (abs_nonneg M₀))
        _ = |M₀| * M₁ * M₂ c * w (puncturePoint c q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hwx.le
    linarith [abs_nonneg D, hM₃ 1, hM₃ (-1)]

/-- A function that is continuous off the punctures is measurable. -/
theorem aestronglyMeasurable_of_continuousOn {F : Type*} [NormedAddCommGroup F]
    [SecondCountableTopology F] {f : ℝ × ℝ → F} (hf : ContinuousOn f (puncturedStrip C)) :
    AEStronglyMeasurable f (puncturedMeasure C) := by
  refine AEStronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _) ?_
  have h := (hf.mono (Punctured.interior_strip_eq_openStrip ▸
    Punctured.interior_strip_subset)).aestronglyMeasurable (μ := volume)
      isOpen_openStrip.measurableSet
  rwa [restrict_openStrip] at h

/-- Almost every point lies in the open strip. -/
theorem ae_mem_openStrip_punctured (C : Finset ℝ) : ∀ᵐ x ∂puncturedMeasure C, x ∈ openStrip :=
  (Punctured.ae_mem_interior C).mono fun _ hx => Punctured.interior_strip_eq_openStrip ▸ hx

/-- The open strip has no punctures. -/
theorem openStrip_subset_puncturedStrip : openStrip ⊆ puncturedStrip C :=
  Punctured.interior_strip_eq_openStrip ▸ Punctured.interior_strip_subset

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

open Classical in
/-- The class in `L^p` of a right-hand side with the weight `e^{δW}`; zero if it is not there. -/
def stripClass (C : Finset ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ≥0∞) (δ : ℝ)
    (f : ℝ × ℝ → Fin d → ℂ) : Lp (Fin d → ℂ) p (puncturedMeasure C) :=
  if h : MemLp (fun x => (Real.exp (δ * stripWeight C x) * (scale C x / w x)) • f x) p
      (puncturedMeasure C) then h.toLp _ else 0

/-- **For small weights** the class of a good right-hand side is the multiple, and it tends to the
class without weight. -/
theorem eventually_stripClass (hC : IsSpaced C) (h0 : (0 : ℝ) ∈ C) (hw : IsStripScale C w)
    (hp' : p ≠ ⊤) {f : ℝ × ℝ → Fin d → ℂ} (hf : IsStripTarget C f) :
    (∀ᶠ δ : ℝ in 𝓝[≥] 0, ⇑(stripClass C w p δ f) =ᵐ[puncturedMeasure C]
      fun x => (Real.exp (δ * stripWeight C x) * (scale C x / w x)) • f x) ∧
    Tendsto (fun δ : ℝ => stripClass C w p δ f) (𝓝[>] 0) (𝓝 (stripClass C w p 0 f)) := by
  obtain ⟨k, hk, K, hK0, hK⟩ := hf.exists_le_exp
  obtain ⟨M, hM0, hM⟩ := hw.exists_scale_le
  have hW := stripWeight_nonneg C
  have hr : ∀ x ∈ puncturedStrip C, 0 ≤ scale C x / w x := fun x hx =>
    div_nonneg (Punctured.scale_spec C x).1.le (hw.pos x hx).le
  have hg : ∀ K', MemLp (fun x => K' * Real.exp (-(k / 2) * stripWeight C x)) p
      (puncturedMeasure C) := fun K' =>
    memLp_exp_stripWeight hC h0 (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp' (half_pos hk) K'
  have hsm : ∀ δ : ℝ, AEStronglyMeasurable
      (fun x => (Real.exp (δ * stripWeight C x) * (scale C x / w x)) • f x) (puncturedMeasure C) :=
    fun δ => aestronglyMeasurable_of_continuousOn <| by
      refine ((ContinuousOn.mul (fun x hx => ((Real.continuous_exp.continuousAt.comp
        ((contDiffAt_stripWeight hx).continuousAt.const_mul δ)).continuousWithinAt)) ?_)).smul
          hf.contDiffOn.continuousOn
      refine ContinuousOn.div ?_ hw.contDiffOn.continuousOn fun x hx => (hw.pos x hx).ne'
      exact (Real.continuous_sqrt.comp_continuousOn Punctured.continuousOn_puncturedDensity).inv₀
        fun x _ => (Real.sqrt_pos.2 (zero_lt_one.trans_le (one_le_puncturedDensity _ x))).ne'
  have hmem : ∀ δ ∈ Icc (0 : ℝ) (k / 2), MemLp
      (fun x => (Real.exp (δ * stripWeight C x) * (scale C x / w x)) • f x) p
        (puncturedMeasure C) := fun δ hδ => by
    refine (hg (M * K)).mono (hsm δ) ((ae_mem_openStrip_punctured C).mono fun x hx => ?_)
    have hx' := openStrip_subset_puncturedStrip (C := C) hx
    refine le_trans ?_ (Real.le_norm_self _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) (hr x hx'))]
    calc Real.exp (δ * stripWeight C x) * (scale C x / w x) * ‖f x‖
        ≤ Real.exp (k / 2 * stripWeight C x) * M * (K * Real.exp (-k * stripWeight C x)) :=
          mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδ.2 (hW x)))
            (hM x hx') (hr x hx') (Real.exp_nonneg _)) (hK x) (norm_nonneg _) (by positivity)
      _ = M * K * Real.exp (-(k / 2) * stripWeight C x) := by
          rw [show -(k / 2) * stripWeight C x = k / 2 * stripWeight C x + -k * stripWeight C x by
            ring, Real.exp_add]
          ring
  have hae : ∀ δ ∈ Icc (0 : ℝ) (k / 2), ⇑(stripClass C w p δ f) =ᵐ[puncturedMeasure C]
      fun x => (Real.exp (δ * stripWeight C x) * (scale C x / w x)) • f x := fun δ hδ => by
    rw [stripClass, dif_pos (hmem δ hδ)]
    exact MemLp.coeFn_toLp _
  refine ⟨mem_of_superset (Icc_mem_nhdsGE (half_pos hk)) hae, tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun δ => norm_nonneg _) ?_
      ((((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const
        ‖(hg (M * K * (4 / k))).toLp _‖).trans_eq (by simp)))⟩
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < k / 4 by positivity)] with δ hδ
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (stripClass C w p δ f) (stripClass C w p 0 f),
    hae δ ⟨hδ.1.le, by linarith [hδ.2]⟩, hae 0 ⟨le_rfl, by positivity⟩,
    (hg (M * K * (4 / k))).coeFn_toLp, ae_mem_openStrip_punctured C] with x h₁ h₂ h₃ h₄ hx
  have hx' := openStrip_subset_puncturedStrip (C := C) hx
  rw [h₁, Pi.sub_apply, h₂, h₃, h₄]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.le_norm_self _) hδ.1.le)
  set W := stripWeight C x
  have ha : 0 ≤ δ * W := mul_nonneg hδ.1.le (hW x)
  have hexp : |Real.exp (δ * W) - 1| ≤ δ * W * Real.exp (δ * W) := by
    rw [abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp ha))]
    have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(δ * W)))
      (Real.exp_nonneg (δ * W))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
    nlinarith
  have hpoly : W ≤ 4 / k * Real.exp (k / 4 * W) := by
    have h5 := Real.add_one_le_exp (k / 4 * W)
    have h6 : 4 / k * (k / 4 * W) = W := by field_simp
    nlinarith [show (0 : ℝ) < 4 / k from by positivity]
  rw [← sub_smul, norm_smul, Real.norm_eq_abs, zero_mul, Real.exp_zero, one_mul,
    show Real.exp (δ * W) * (scale C x / w x) - scale C x / w x =
      scale C x / w x * (Real.exp (δ * W) - 1) by ring, abs_mul, abs_of_nonneg (hr x hx')]
  calc scale C x / w x * |Real.exp (δ * W) - 1| * ‖f x‖
      ≤ M * (δ * (4 / k * Real.exp (k / 4 * W)) * Real.exp (k / 4 * W)) *
          (K * Real.exp (-k * W)) :=
        mul_le_mul (mul_le_mul (hM x hx') (hexp.trans
          (mul_le_mul (mul_le_mul_of_nonneg_left hpoly hδ.1.le)
            (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hδ.2.le (hW x)))
            (Real.exp_nonneg _) (mul_nonneg hδ.1.le ((hW x).trans hpoly))))
          (abs_nonneg _) hM0) (hK x) (norm_nonneg _) (mul_nonneg hM0 (mul_nonneg
            (mul_nonneg hδ.1.le ((hW x).trans hpoly)) (Real.exp_nonneg _)))
    _ = δ * (M * K * (4 / k) * Real.exp (-(k / 2) * W)) := by
        rw [show -(k / 2) * W = k / 4 * W + k / 4 * W + -k * W by ring, Real.exp_add, Real.exp_add]
        ring

/-- The derivative of the coordinate at a puncture tends to zero there. -/
theorem endLimit_cornerDerivative : EndLimit cornerDerivative (fun _ => 0) (-1) := by
  refine (((endLimit_cornerPoint.fderivWithin_apply (1, 0)).comp_contDiff
    Complex.equivRealProdCLM.symm.contDiff).congr_limit fun _ _ => by simp).congr (T₀ := 1)
      fun q hq ht => ?_
  have hq0 : q.2 < 0 := by simp at ht; linarith
  rw [(hasFDerivAt_cornerPoint hq0).hasFDerivWithinAt.fderivWithin (TR.uniqueDiffOn_strip q hq)]
  simp [Complex.equivRealProdCLM_symm_apply]

/-- The scale times a smooth map with compact support is a good right-hand side. -/
theorem isStripTarget_indicator (hw : IsStripScale C w) {g : ℝ × ℝ → Fin d → ℂ}
    (hgc : HasCompactSupport g) (hg : ContDiff ℝ ∞ g) :
    IsStripTarget C ((puncturedStrip C).indicator fun x => w x • g x) := by
  refine ⟨fun x hx => indicator_of_notMem hx _, (hw.contDiffOn.smul hg.contDiffOn).congr
    fun x hx => indicator_of_mem hx _, fun σ => ?_, fun c hc => ?_⟩
  · obtain ⟨R, hR⟩ := hgc.isBounded.exists_norm_le
    refine (EndLimit.const 0 σ).congr (T₀ := |R| + 1) fun x hx ht => ?_
    have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
      have h1 : ((σ : ℤ) : ℝ) * x.2 ≤ |x.2| := by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [le_abs_self, neg_le_abs]
      have h2 := (norm_snd_le x).trans (hR x hm)
      rw [Real.norm_eq_abs] at h2
      linarith [le_abs_self R]
    by_cases h : x ∈ puncturedStrip C <;> simp [h, hgx]
  · obtain ⟨l, hl⟩ := hw.factor c hc
    obtain ⟨T, hT, hT0⟩ := ((eventually_puncturePoint_mem C c).and (eventually_gt_atTop 0)).exists
    have hρ : EndLimit (fun q => w (puncturePoint c q)) (fun _ => 0) (-1) := by
      refine (((hl.prodMk endLimit_cornerDerivative).comp_contDiff
        (Φ := fun a : ℂ × ℂ => (a.1 * a.2).re)
          (Complex.reCLM.contDiff.comp (contDiff_fst.mul contDiff_snd))).congr_limit
            fun _ _ => by simp).congr (T₀ := T) fun q _ ht => ?_
      rw [div_mul_cancel₀ _ (cornerDerivative_ne_zero (by simp at ht; linarith)),
        Complex.ofReal_re]
    refine ((((hρ.prodMk ((endLimit_puncturePoint c).comp_contDiff hg)).comp_contDiff
      (Φ := fun a : ℝ × (Fin d → ℂ) => a.1 • a.2)
        (contDiff_fst.smul contDiff_snd))).congr_limit fun _ _ => by simp).congr (T₀ := T)
          fun q hq ht => ?_
    exact indicator_of_mem (hT q hq (by simp at ht; linarith)) _

/-- **Density** of the classes of the good right-hand sides. -/
theorem dense_stripClass (hC : IsSpaced C) (h0 : (0 : ℝ) ∈ C) (hw : IsStripScale C w) (hp : 2 < p)
    (hp' : p ≠ ⊤) :
    Dense {y : Lp (Fin d → ℂ) p (puncturedMeasure C) |
      ∃ f, IsStripTarget C f ∧ stripClass C w p 0 f = y} := by
  obtain ⟨M, hd, hM⟩ := exists_scaleMul (E := Fin d → ℂ) (μ := volume.restrict strip) (p := p)
    (measurable_puncturedDensity C) (one_le_puncturedDensity C) hp.le hp'
  have hs : Dense {f : Lp (Fin d → ℂ) p (volume.restrict strip) | ∃ g : ℝ × ℝ → Fin d → ℂ,
      f =ᵐ[volume.restrict strip] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g} :=
    Lp.dense_hasCompactSupport_contDiff hp'
  refine (hd.dense_image M.continuous hs).mono ?_
  rintro _ ⟨f, ⟨g, hfg, hgc, hg⟩, rfl⟩
  have ht := isStripTarget_indicator hw hgc hg
  refine ⟨_, ht, Lp.ext ?_⟩
  refine ((eventually_stripClass hC h0 hw hp' ht).1.self_of_nhdsWithin (mem_Ici.2 le_rfl)).trans
    (EventuallyEq.symm ((hM f).trans ?_))
  filter_upwards [(withDensity_absolutelyContinuous _ _ :
      puncturedMeasure C ≪ volume.restrict strip).ae_le hfg, ae_mem_openStrip_punctured C]
    with x h₁ hx
  have hx' := openStrip_subset_puncturedStrip (C := C) hx
  rw [h₁, indicator_of_mem hx', zero_mul, Real.exp_zero, one_mul, smul_smul,
    div_mul_cancel₀ _ (hw.pos x hx').ne']
  rfl

end Links5

end

/-
The small primitive of a form which is small at small widths.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SmallPrimitive

/-!
# The small primitive near a point where the form is small

The average of the integral from width zero to a chosen width less that from the width of a point
is the average of the integral from zero to the width of the point.  So where the form is small
like the square root of the width on vectors tame in the width, its small primitive is small like
the width.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.smallPrimitive_eq`
* `QuantisationTheory.BVBFV.SeamRegularisation.exists_abs_smallPrimitive_le`
-/

open Set Filter MeasureTheory Metric Manifold
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℕ}

/-- With the width inserted first, the width components of the other vectors do not count. -/
theorem apply_cons_width (L : (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ) (v : Fin q → X) (s : Fin q → ℝ) :
    L (Fin.cons (0, 1) fun i => (v i, s i)) = timeInsertion X q L v := by
  rw [timeInsertion_apply]
  set m : Fin (q + 1) → X × ℝ := Fin.cons (0, 1) fun i => (v i, 0) with hm
  set m' : Fin (q + 1) → X × ℝ := Fin.cons 0 fun i => (0, s i) with hm'
  have e : (Fin.cons (0, 1) fun i => (v i, s i)) = m + m' :=
    funext (Fin.cases (by simp [hm, hm']) fun i => by simp [hm, hm'])
  rw [e, L.map_add_univ, Finset.sum_eq_single Finset.univ]
  · simp
  · intro S _ hS
    obtain ⟨j, hj⟩ : ∃ j, j ∉ S := not_forall.1 fun h => hS (Finset.eq_univ_of_forall h)
    have hj' : S.piecewise m m' j = m' j := Finset.piecewise_eq_of_notMem _ _ _ hj
    by_cases h0 : (0 : Fin (q + 1)) ∈ S
    · have h0' : S.piecewise m m' 0 = (0, 1) := by
        rw [Finset.piecewise_eq_of_mem _ _ _ h0, hm, Fin.cons_zero]
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 (fun h => hj (h ▸ h0) : j ≠ 0)
      rw [← Function.update_eq_self i.succ (S.piecewise m m'), hj', hm', Fin.cons_succ,
        show ((0 : X), s i) = s i • ((0 : X), (1 : ℝ)) by simp,
        ContinuousAlternatingMap.map_update_smul]
      rw [L.map_eq_zero_of_eq _ (i := 0) (j := i.succ) ?_ (Fin.succ_ne_zero i).symm, smul_zero]
      rw [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← hm', h0']
    · exact L.map_coord_zero (i := 0) (by
        rw [Finset.piecewise_eq_of_notMem _ _ _ h0, hm', Fin.cons_zero])
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The absolute value of an integral of forms on given vectors. -/
theorem abs_integral_apply_le {α : Type*} [MeasurableSpace α] {ν : Measure α} {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : α → V [⋀^Fin q]→L[ℝ] ℝ} {g : α → ℝ}
    (hg : Integrable g ν) (hg0 : ∀ a, 0 ≤ g a) (u : Fin q → V) (h : ∀ᵐ a ∂ν, |f a u| ≤ g a) :
    |(∫ a, f a ∂ν) u| ≤ ∫ a, g a ∂ν := by
  by_cases hf : Integrable f ν
  · have e := (ContinuousAlternatingMap.apply ℝ V ℝ u).integral_comp_comm hf
    simp only [ContinuousAlternatingMap.apply_apply] at e
    rw [← e]
    exact (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_of_norm_le hg h)
  · rw [integral_undef hf]
    simpa using integral_nonneg hg0

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] {φ : X → ℝ} {μ : Measure X}
  [μ.IsAddHaarMeasure] {c w₀ w₁ : ℝ} {A U : Set X}
  {e : X × ℝ → (X × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The integral of the inserted form along the path to a width. -/
theorem widthIntegral_eq_neg_liftForm (he : ContDiffOn ℝ ∞ e (U ×ˢ Ioo 0 w₀))
    (hw₁ : w₁ ∈ Ioo 0 w₀) {z : X × ℝ} (hz : z ∈ U ×ˢ Ioo 0 w₀) :
    widthIntegral w₁ e z = -liftForm (fun y => ∫ t in z.2..w₁, timeInsertion X q (e (y, t))) z := by
  refine ContinuousAlternatingMap.ext fun u => ?_
  have hρ : ∀ τ, w₁ + (z.2 - w₁) * Real.smoothTransition τ ∈ Ioo 0 w₀ := fun τ => by
    have h := convex_Ioo (0 : ℝ) w₀ hw₁ hz.2 (sub_nonneg.2 (Real.smoothTransition.le_one τ))
      (Real.smoothTransition.nonneg τ) (sub_add_cancel 1 _)
    simp only [smul_eq_mul] at h
    convert h using 1
    ring
  have hd : ∀ τ, HasDerivAt (fun τ => w₁ + (z.2 - w₁) * Real.smoothTransition τ)
      ((z.2 - w₁) * deriv Real.smoothTransition τ) τ := fun τ =>
    (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) τ).hasDerivAt.const_mul
      _).const_add _
  set g : ℝ → ℝ := fun t => timeInsertion X q (e (z.1, t)) fun i => (u i).1
  have hg : ContinuousOn g (Ioo 0 w₀) :=
    ((ContinuousAlternatingMap.apply ℝ X ℝ fun i => (u i).1).continuous.comp
      (timeInsertion X q).continuous).comp_continuousOn
        (he.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz.1, ht⟩)
  have hpath : ∀ (τ : ℝ) (a : X × ℝ) (ρ : ℝ), fderiv ℝ (widthPath w₁) (z, τ) (a, ρ) =
      (a.1, a.2 * Real.smoothTransition τ + (z.2 - w₁) * (deriv Real.smoothTransition τ * ρ)) := by
    intro τ a ρ
    have hs : HasFDerivAt (fun p : (X × ℝ) × ℝ => Real.smoothTransition p.2)
        (deriv Real.smoothTransition τ • ContinuousLinearMap.snd ℝ (X × ℝ) ℝ) (z, τ) :=
      HasDerivAt.comp_hasFDerivAt (z, τ)
        (h₂ := Real.smoothTransition) (f := fun p : (X × ℝ) × ℝ => p.2)
        ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) τ).hasDerivAt
        hasFDerivAt_snd
    have h : HasFDerivAt (widthPath (X := X) w₁) _ (z, τ) :=
      (hasFDerivAt_fst.comp (z, τ) hasFDerivAt_fst).prodMk
        ((((hasFDerivAt_snd.comp (z, τ) hasFDerivAt_fst).sub_const w₁).mul hs).const_add w₁)
    rw [h.fderiv]
    simp
    ring
  have key : ∀ τ, timeInsertion (X × ℝ) q ((e (widthPath w₁ (z, τ))).compContinuousLinearMap
      (fderiv ℝ (widthPath w₁) (z, τ))) u =
        g (w₁ + (z.2 - w₁) * Real.smoothTransition τ) *
          ((z.2 - w₁) * deriv Real.smoothTransition τ) := fun τ => by
    rw [timeInsertion_apply, mul_comm]
    show e (widthPath w₁ (z, τ))
      (fun i => fderiv ℝ (widthPath w₁) (z, τ)
        (Fin.cons (α := fun _ => (X × ℝ) × ℝ) (0, 1) (fun j => (u j, 0)) i)) = _
    rw [show (fun i => fderiv ℝ (widthPath w₁) (z, τ)
        (Fin.cons (α := fun _ => (X × ℝ) × ℝ) (0, 1) (fun j => (u j, 0)) i)) =
      Function.update (Fin.cons (0, 1) fun j =>
        ((u j).1, (u j).2 * Real.smoothTransition τ)) 0
          (((z.2 - w₁) * deriv Real.smoothTransition τ) • ((0 : X), (1 : ℝ))) from
        funext (Fin.cases (by simp [hpath]) fun j => by simp [hpath])]
    rw [ContinuousAlternatingMap.map_update_smul, Fin.update_cons_zero, apply_cons_width,
      smul_eq_mul]
    rfl
  have hsT : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  have hp : ContDiff ℝ ∞ (widthPath (X := X) w₁) :=
    contDiff_fst.fst.prodMk (contDiff_const.add ((contDiff_fst.snd.sub contDiff_const).mul
      (Real.smoothTransition.contDiff.comp contDiff_snd)))
  have hF : Continuous fun τ => timeInsertion (X × ℝ) q
      ((e (widthPath w₁ (z, τ))).compContinuousLinearMap (fderiv ℝ (widthPath w₁) (z, τ))) :=
    (timeInsertion (X × ℝ) q).continuous.comp
      (Manifold.contDiff_alternating_compContinuousLinearMap.continuous.comp
        (Continuous.prodMk
          (he.continuousOn.comp_continuous (hp.continuous.comp (Continuous.prodMk_right z))
            fun τ => ⟨hz.1, hρ τ⟩)
          ((hp.continuous_fderiv (by simp)).comp (Continuous.prodMk_right z))))
  have hsub : uIcc z.2 w₁ ⊆ Ioo 0 w₀ := (convex_Ioo 0 w₀).ordConnected.uIcc_subset hz.2 hw₁
  have hI : IntervalIntegrable (fun t => timeInsertion X q (e (z.1, t))) volume z.2 w₁ :=
    ((timeInsertion X q).continuous.comp_continuousOn (he.continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) fun t ht => ⟨hz.1, hsub ht⟩)).intervalIntegrable
  show (∫ τ in (0 : ℝ)..1, timeInsertion (X × ℝ) q
      ((e (widthPath w₁ (z, τ))).compContinuousLinearMap (fderiv ℝ (widthPath w₁) (z, τ)))) u =
    -((∫ t in z.2..w₁, timeInsertion X q (e (z.1, t))) fun i => (u i).1)
  have e1 := (ContinuousAlternatingMap.apply ℝ (X × ℝ) ℝ u).intervalIntegral_comp_comm
    (hF.intervalIntegrable (μ := volume) 0 1)
  have e2 := (ContinuousAlternatingMap.apply ℝ X ℝ fun i => (u i).1).intervalIntegral_comp_comm hI
  simp only [ContinuousAlternatingMap.apply_apply] at e1 e2
  rw [← e1, ← e2, intervalIntegral.integral_congr fun τ _ => key τ]
  refine (intervalIntegral.integral_comp_mul_deriv' (g := g) (fun τ _ => hd τ)
    (continuous_const.mul hsT).continuousOn (hg.mono ?_)).trans ?_
  · rintro _ ⟨τ, -, rfl⟩
    exact hρ τ
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, mul_zero, mul_one, add_zero,
    add_sub_cancel]
  exact intervalIntegral.integral_symm _ _

/-- **The small primitive** is the average of the integral from width zero to the width of the
point less the average of the homotopies. -/
theorem smallPrimitive_eq (hU : IsOpen U) (hA : IsCompact A) (hAU : A ⊆ U)
    (hw₁ : w₁ ∈ Ioo 0 w₀) (he : ContDiffOn ℝ ∞ e (U ×ˢ Ioo 0 w₀))
    (hcl : ∀ z ∈ U ×ˢ Ioo 0 w₀, extDeriv e z = 0)
    (hf : IntegrableOn (fun z => timeInsertion X q (e z)) (A ×ˢ Ioc 0 w₁) (μ.prod volume))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c) {z : X × ℝ} (hz : z.2 ∈ Ioc 0 w₁)
    (hmaps : ∀ ξ : X, ‖ξ‖ < c → z.1 + z.2 • ξ ∈ A) :
    smallPrimitive φ μ A w₁ e z =
      mollify φ μ (liftForm (baseIntegral A z.2 e)) z - mollifyHomotopy φ μ e z := by
  set J : X → X [⋀^Fin q]→L[ℝ] ℝ := fun y => ∫ t in z.2..w₁, timeInsertion X q (e (y, t))
  have hJ := extDeriv_widthInterval hU hw₁ he hcl hz
  have hJi : Integrable (A.indicator J) μ :=
    (integrable_indicator_iff hA.measurableSet).2
      ((hJ.1.continuousOn.mono hAU).integrableOn_compact hA)
  have hB := integrable_baseIntegral hA hf hw₁.1.le
  have hzw : z.2 ∈ Ioo 0 w₀ := ⟨hz.1, hz.2.trans_lt hw₁.2⟩
  have h1 : mollify φ μ (widthIntegral w₁ e) z =
      -mollify φ μ (liftForm (A.indicator J)) z := by
    rw [mollify, mollify, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    have hy := hmaps ξ (mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ)))
    have hm : widthTranslation ξ z ∈ U ×ˢ Ioo 0 w₀ := by
      rw [widthTranslation_apply]
      exact ⟨hAU hy, hzw⟩
    dsimp only
    rw [widthIntegral_eq_neg_liftForm he hw₁ hm, ← smul_neg]
    refine congrArg (φ ξ • ·) (ContinuousAlternatingMap.ext fun u => ?_)
    simp [liftForm, widthTranslation_apply, indicator_of_mem hy, J]
  have h2 : mollify φ μ (liftForm (baseIntegral A w₁ e - A.indicator J)) z =
      mollify φ μ (liftForm (baseIntegral A z.2 e)) z := by
    rw [mollify_liftForm _ hz.1, mollify_liftForm _ hz.1]
    refine integral_congr_ae ?_
    rw [IntegrableOn, ← Measure.prod_restrict] at hf
    have hsec : ∀ᵐ y ∂μ, y ∈ A →
        IntegrableOn (fun t => timeInsertion X q (e (y, t))) (Ioc 0 w₁) :=
      (ae_restrict_iff' hA.measurableSet).1 hf.prod_right_ae
    filter_upwards [hsec] with y hy
    refine congrArg _ ?_
    by_cases hyA : y ∈ A
    · simp only [baseIntegral, Pi.sub_apply, indicator_of_mem hyA, J]
      have hi : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ w₁ →
          IntervalIntegrable (fun t => timeInsertion X q (e (y, t))) volume a b := fun h0 hab hb =>
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
          ((hy hyA).mono_set (Ioc_subset_Ioc h0 hb))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi le_rfl hz.1.le hz.2)
        (hi hz.1.le hz.2 le_rfl), add_sub_cancel_right]
    · simp [baseIntegral, indicator_of_notMem hyA]
  rw [smallPrimitive, h1, ← h2, mollify_liftForm_sub hφ hsupp hB hJi hz.1]
  abel

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- The velocity of the translations along their time. -/
theorem fderiv_translationPath_apply (ξ : X) (z : X × ℝ) (τ : ℝ) (a : X × ℝ) (ρ : ℝ) :
    fderiv ℝ (translationPath ξ) (z, τ) (a, ρ) =
      (a.1 + a.2 • Real.smoothTransition τ • ξ + (z.2 * (deriv Real.smoothTransition τ * ρ)) • ξ,
        a.2) := by
  have hs : HasFDerivAt (fun p : (X × ℝ) × ℝ => Real.smoothTransition p.2)
      (deriv Real.smoothTransition τ • ContinuousLinearMap.snd ℝ (X × ℝ) ℝ) (z, τ) :=
    HasDerivAt.comp_hasFDerivAt (z, τ)
      (h₂ := Real.smoothTransition) (f := fun p : (X × ℝ) × ℝ => p.2)
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) τ).hasDerivAt
      hasFDerivAt_snd
  have e : translationPath ξ = fun p : (X × ℝ) × ℝ =>
      (p.1.1 + (p.1.2 * Real.smoothTransition p.2) • ξ, p.1.2) :=
    funext fun p => by rw [translationPath_apply, widthTranslation_apply, smul_smul]
  have h : HasFDerivAt (fun p : (X × ℝ) × ℝ =>
      (p.1.1 + (p.1.2 * Real.smoothTransition p.2) • ξ, p.1.2)) _ (z, τ) :=
    ((hasFDerivAt_fst.comp (z, τ) hasFDerivAt_fst).add
      (((hasFDerivAt_snd.comp (z, τ) hasFDerivAt_fst).mul hs).smul_const ξ)).prodMk
        (hasFDerivAt_snd.comp (z, τ) hasFDerivAt_fst)
  rw [e, h.fderiv]
  simp [smul_smul, add_smul]
  module

/-- **The small primitive is small like the width** near a point where the form is small like the
square root of the width on tame vectors. -/
theorem exists_abs_smallPrimitive_le (hU : IsOpen U) (hA : IsCompact A) (hAU : A ⊆ U)
    (hw₁ : w₁ ∈ Ioo 0 w₀) (he : ContDiffOn ℝ ∞ e (U ×ˢ Ioo 0 w₀))
    (hcl : ∀ z ∈ U ×ˢ Ioo 0 w₀, extDeriv e z = 0)
    (hf : IntegrableOn (fun z => timeInsertion X q (e z)) (A ×ˢ Ioc 0 w₁) (μ.prod volume))
    (hφ : ContDiff ℝ ∞ φ) (hsupp : tsupport φ ⊆ ball 0 c) {y₀ : X} {ρ : ℝ} (hρ : 0 < ρ)
    (hρA : closedBall y₀ ρ ⊆ A)
    (hsmall : ∀ C ε : ℝ, 0 < ε → ∃ σ > (0 : ℝ), ∀ y ∈ closedBall y₀ ρ, ∀ t ∈ Ioc 0 σ,
      ∀ u : Fin (q + 1) → X × ℝ, (∀ i, ‖(u i).1‖ ≤ C ∧ |(u i).2| ≤ C * √t) →
        |e (y, t) u| ≤ ε * √t)
    (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ > (0 : ℝ), ∀ y ∈ closedBall y₀ (ρ / 2), ∀ w ∈ Ioc 0 σ, ∀ u : Fin q → X × ℝ,
      (∀ i, ‖(u i).1‖ ≤ C ∧ |(u i).2| ≤ C * √w) →
        |smallPrimitive φ μ A w₁ e (y, w) u| ≤ ε * w := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hsuppC : HasCompactSupport φ := HasCompactSupport.intro (isCompact_closedBall (0 : X) c)
    fun ξ hξ => image_eq_zero_of_notMem_tsupport fun h => hξ (ball_subset_closedBall (hsupp h))
  have hφi : Integrable (fun ξ => |φ ξ|) μ :=
    hφ.continuous.abs.integrable_of_hasCompactSupport hsuppC.norm
  set Φ := ∫ ξ, |φ ξ| ∂μ
  have hΦ : 0 ≤ Φ := integral_nonneg fun ξ => abs_nonneg _
  set C' := (|C| + 1) * (|c| + 1) + |D| * (|c| + 1) + 1
  obtain ⟨σ, hσ, hb⟩ := hsmall C' (ε / (2 * Φ + 1)) (by positivity)
  refine ⟨min (min σ w₁) (min 1 (ρ / (2 * (|c| + 1)))), by
    have := hw₁.1
    positivity, fun y hy w ⟨hw0, hwσ⟩ u hu => ?_⟩
  simp only [le_min_iff] at hwσ
  obtain ⟨⟨hwσ, hww₁⟩, hw1, hwρ⟩ := hwσ
  rw [le_div_iff₀ (by positivity)] at hwρ
  have hs1 : √w ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by rwa [one_pow])
  have hball : ∀ ξ : X, ‖ξ‖ < c → ∀ s ∈ Icc (0 : ℝ) 1, y + w • s • ξ ∈ closedBall y₀ ρ := by
    intro ξ hξ s hs
    rw [mem_closedBall_iff_norm] at hy ⊢
    have h : ‖w • s • ξ‖ ≤ w * (|c| + 1) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hw0.le, Real.norm_of_nonneg hs.1]
      refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans ?_)
          hw0.le
      linarith [le_abs_self c]
    calc ‖y + w • s • ξ - y₀‖ ≤ ‖y - y₀‖ + ‖w • s • ξ‖ := by
          rw [add_sub_right_comm]; exact norm_add_le _ _
      _ ≤ ρ := by linarith
  have hmaps : ∀ ξ : X, ‖ξ‖ < c → y + w • ξ ∈ A := fun ξ hξ => hρA (by
    simpa using hball ξ hξ 1 ⟨zero_le_one, le_rfl⟩)
  have hmove : ∀ ξ : X, ‖ξ‖ < c → ∀ s ∈ Icc (0 : ℝ) 1, ∀ i, ‖(u i).1 + (u i).2 • s • ξ‖ ≤ C' := by
    intro ξ hξ s hs i
    have h1 : ‖(u i).2 • s • ξ‖ ≤ (|C| + 1) * |c| := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hs.1]
      refine mul_le_mul ((hu i).2.trans ((mul_le_of_le_one_right ((norm_nonneg _).trans (hu i).1)
        hs1).trans ?_)) ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
          (hξ.le.trans (le_abs_self c))) (mul_nonneg hs.1 (norm_nonneg _)) (by positivity)
      linarith [le_abs_self C]
    have := norm_add_le (u i).1 ((u i).2 • s • ξ)
    simp only [C']
    nlinarith [(hu i).1, le_abs_self C, abs_nonneg C, abs_nonneg c, abs_nonneg D]
  have hvel : ∀ i, |(u i).2| ≤ C' * √w := fun i =>
    (hu i).2.trans (mul_le_mul_of_nonneg_right (by
      simp only [C']
      nlinarith [le_abs_self C, abs_nonneg C, abs_nonneg c, abs_nonneg D]) (Real.sqrt_nonneg w))
  have hsupp' : ∀ ξ, φ ξ ≠ 0 → ‖ξ‖ < c := fun ξ hξ =>
    mem_ball_zero_iff.1 (hsupp (subset_tsupport _ hξ))
  set κ := ε / (2 * Φ + 1)
  have hκ : 0 < κ := by positivity
  have hfin : ∫ ξ, |φ ξ| * (κ * w) ∂μ ≤ ε / 2 * w := by
    rw [integral_mul_const, ← mul_assoc, mul_comm (∫ ξ, |φ ξ| ∂μ)]
    refine mul_le_mul_of_nonneg_right ?_ hw0.le
    simp only [κ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [mul_nonneg hε.le hΦ]
  rw [smallPrimitive_eq hU hA hAU hw₁ he hcl hf hφ hsupp ⟨hw0, hww₁⟩ hmaps,
    ContinuousAlternatingMap.sub_apply]
  refine (abs_sub _ _).trans ?_
  rw [show ε * w = ε / 2 * w + ε / 2 * w by ring]
  refine add_le_add ((abs_integral_apply_le (hφi.mul_const (κ * w))
    (fun ξ => by positivity) u (Eventually.of_forall fun ξ => ?_)).trans hfin)
    ((abs_integral_apply_le (hφi.mul_const (κ * w))
      (fun ξ => by positivity) u (Eventually.of_forall fun ξ => ?_)).trans hfin)
  · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hy' : y + w • ξ ∈ closedBall y₀ ρ := by
      simpa using hball ξ (hsupp' ξ hξ) 1 ⟨zero_le_one, le_rfl⟩
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, liftForm,
      widthTranslation_apply, baseIntegral, indicator_of_mem (hρA hy')]
    rw [intervalIntegral.integral_of_le hw0.le]
    refine (abs_integral_apply_le (g := fun _ => κ) (integrable_const _) (fun _ => hκ.le) _
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))).trans_eq ?_
    · rw [timeInsertion_apply]
      have hst := Real.sqrt_pos.2 ht.1
      set m : Fin q → X × ℝ := fun i => ((u i).1 + (u i).2 • ξ, 0)
      have h := hb _ hy' t ⟨ht.1, ht.2.trans hwσ⟩ (Fin.cons ((0 : X), √t) m) (Fin.cases
        ⟨by rw [Fin.cons_zero, norm_zero]; positivity, by
          rw [Fin.cons_zero, abs_of_pos hst]
          exact le_mul_of_one_le_left hst.le (le_add_of_nonneg_left (by positivity))⟩
        fun i => ⟨by simpa [m] using hmove ξ (hsupp' ξ hξ) 1 ⟨zero_le_one, le_rfl⟩ i, by
          rw [Fin.cons_succ, abs_zero]; positivity⟩)
      have e1 : (Fin.cons (α := fun _ => X × ℝ) ((0 : X), √t) m) =
          Function.update (Fin.cons (α := fun _ => X × ℝ) ((0 : X), (1 : ℝ)) m) 0
            (√t • ((0 : X), (1 : ℝ))) :=
        funext (Fin.cases (by simp) fun i => by simp)
      rw [e1, ContinuousAlternatingMap.map_update_smul, Fin.update_cons_zero, smul_eq_mul, abs_mul,
        abs_of_pos hst, mul_comm κ] at h
      simpa [m, widthTranslation_apply] using le_of_mul_le_mul_left h hst
    · rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, Real.volume_real_Ioc,
        sub_zero, max_eq_left hw0.le, mul_comm]
  · rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, abs_mul]
    by_cases hξ : φ ξ = 0
    · simp [hξ]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (abs_integral_apply_le (g := fun _ => κ * w) (integrable_const _) (fun _ => by
        positivity)
      _ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun τ hτ => ?_))).trans_eq ?_
    swap
    · simp
    have hT : Real.smoothTransition τ ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg τ, Real.smoothTransition.le_one τ⟩
    set v : Fin q → X × ℝ := fun i =>
      ((u i).1 + (u i).2 • Real.smoothTransition τ • ξ, (u i).2)
    have h := hb _ (hball ξ (hsupp' ξ hξ) _ hT) w ⟨hw0, hwσ⟩
      (Fin.cons (deriv Real.smoothTransition τ • ξ, (0 : ℝ)) v) (Fin.cases ⟨by
          rw [Fin.cons_zero, norm_smul]
          refine (mul_le_mul ((hD τ ⟨hτ.1.le, hτ.2⟩).trans (le_abs_self D))
            ((hsupp' ξ hξ).le.trans (le_abs_self c)) (norm_nonneg _) (abs_nonneg D)).trans ?_
          simp only [C']
          nlinarith [abs_nonneg C, abs_nonneg c, abs_nonneg D], by
          rw [Fin.cons_zero, abs_zero]; positivity⟩
        fun i => ⟨by simpa [v] using hmove ξ (hsupp' ξ hξ) _ hT i, by
          simpa [v] using hvel i⟩)
    have e1 : translationPath ξ ((y, w), τ) = (y + w • Real.smoothTransition τ • ξ, w) := by
      rw [translationPath_apply, widthTranslation_apply]
    rw [timeInsertion_apply]
    show |e (translationPath ξ ((y, w), τ)) (fun i => fderiv ℝ (translationPath ξ) ((y, w), τ)
      (Fin.cons (α := fun _ => (X × ℝ) × ℝ) (0, 1) (fun j => (u j, 0)) i))| ≤ _
    rw [e1, show (fun i => fderiv ℝ (translationPath ξ) ((y, w), τ)
        (Fin.cons (α := fun _ => (X × ℝ) × ℝ) (0, 1) (fun j => (u j, 0)) i)) =
      Function.update (Fin.cons (deriv Real.smoothTransition τ • ξ, (0 : ℝ)) v) 0
        (w • (deriv Real.smoothTransition τ • ξ, (0 : ℝ))) from
      funext (Fin.cases (by simp [fderiv_translationPath_apply, smul_smul])
        fun j => by simp [fderiv_translationPath_apply, v]),
      ContinuousAlternatingMap.map_update_smul, Fin.update_cons_zero, smul_eq_mul, abs_mul,
      abs_of_pos hw0, mul_comm κ]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_of_le_one_right hκ.le hs1)) hw0.le

end QuantisationTheory.BVBFV.SeamRegularisation

end

/-
The differential Harnack inequality integrated along space-time curves.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Global.LocalComparison
import Canon.Lemmas.Riemannian.PositiveRicci.ScalarBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integrated Harnack inequality

If along a Ricci flow on `[a, b]` the metric is largest at time `a`, and the scalar curvature
`R ≥ 0` grows with time and satisfies `|∇R|² ≤ c R ∂R`, then `R(y, b)` is at least
`R(x, a) exp (-c d² / (4 (b - a)))` for `d` the distance of `x` and `y` at time `a`.  The proof
runs along a curve from `(x, a)` to `(y, b)` whose clock advances with the length it has covered.

* `Riemannian.IsRicciFlowOn.scal_mul_exp_le`.
-/

open scoped Manifold ContDiff Topology ENNReal
open Bundle Filter MeasureTheory Set
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The squared speed of a `C¹` curve, read in a chart near a time. -/
theorem exists_chart_speed {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) (s₀ : ℝ) :
    ∃ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∃ O : Set ℝ, IsOpen O ∧ s₀ ∈ O ∧
      ∃ c : ℝ → EuclideanSpace ℝ (Fin n), ContDiffOn ℝ 1 c O ∧
        (∀ s ∈ O, c s ∈ e.target ∧ e.symm (c s) = γ s) ∧
        ∀ (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
            (fun x : M => TangentSpace (𝓡 n) x)), ∀ s ∈ O,
          h.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ)) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ)) =
            chartMetric h.inner e (c s) (deriv c s) (deriv c s) := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) (γ s₀)
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ _
  set O := γ ⁻¹' e.source with hOdef
  have hO : IsOpen O := e.open_source.preimage hγ.continuous
  have hc : ContDiffOn ℝ 1 (e ∘ γ) O := contMDiffOn_iff_contDiffOn.1
    (((contMDiffOn_of_mem_maximalAtlas (n := ∞) (IsManifold.subset_maximalAtlas he)).of_le
      (by simp)).comp hγ.contMDiffOn fun s hs => hs)
  refine ⟨e, he, O, hO, mem_chart_source _ _, e ∘ γ, hc,
    fun s hs => ⟨e.map_source hs, e.left_inv hs⟩, fun h s hs => ?_⟩
  have hd : HasDerivAt (e ∘ γ) (deriv (e ∘ γ) s) s :=
    ((hc.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hs)).hasDerivAt
  have heq : γ =ᶠ[𝓝 s] e.symm ∘ (e ∘ γ) :=
    eventually_of_mem (hO.mem_nhds hs) fun u hu => (e.left_inv hu).symm
  have hm : (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin n)) =
      mfderiv (𝓡 n) (𝓡 n) e.symm ((e ∘ γ) s) (deriv (e ∘ γ) s) := by
    rw [heq.mfderiv_eq, mfderiv_comp s (mdifferentiableAt_atlas_symm he (e.map_source hs))
      (mdifferentiableAt_iff_differentiableAt.2 hd.differentiableAt)]
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 n) (e ∘ γ) s (1 : ℝ) = deriv (e ∘ γ) s := by
      rw [mfderiv_eq_fderiv]
      exact fderiv_apply_one_eq_deriv
    exact congrArg (mfderiv (𝓡 n) (𝓡 n) e.symm ((e ∘ γ) s)) h1
  have hpt : ∀ (x x' : M) (v : EuclideanSpace ℝ (Fin n)), x = x' →
      h.inner x v v = h.inner x' v v := by rintro x x' v rfl; rfl
  refine (congrArg (fun v : EuclideanSpace ℝ (Fin n) => h.inner (γ s) v v) hm).trans ?_
  refine (hpt _ (e.symm ((e ∘ γ) s)) _ (e.left_inv hs).symm).trans ?_
  rw [chartMetric]
  rfl

/-- The speed of a `C¹` curve is continuous. -/
theorem continuous_speed (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) :
    Continuous fun s => √(h.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ))
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ))) := continuous_iff_continuousAt.2 fun s₀ => by
  obtain ⟨e, he, O, hO, hs₀, q, hq, hqe, hspeed⟩ := exists_chart_speed hγ s₀
  have hd' := hq.continuousOn_deriv_of_isOpen hO le_rfl
  have hcont : ContinuousOn
      (fun s => √(chartMetric h.inner e (q s) (deriv q s) (deriv q s))) O :=
    Real.continuous_sqrt.comp_continuousOn
      ((((isMetricOn_chartMetric h he).contDiffOn.continuousOn.comp hq.continuousOn
        fun s hs => (hqe s hs).1).clm_apply hd').clm_apply hd')
  exact (hcont.congr fun s hs => congrArg Real.sqrt (hspeed h s hs)).continuousAt (hO.mem_nhds hs₀)

/-- The length of a `C¹` curve is the integral of its speed. -/
theorem ofReal_integral_speed (h : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..1, √(h.inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ)))) =
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
      Manifold.pathELength (𝓡 n) γ 0 1) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨h.toRiemannianMetric⟩
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal (continuous_speed h hγ).continuousOn.integrableOn_Icc
      (Eventually.of_forall fun s => Real.sqrt_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Icc fun s _ => (enorm_tangentSpace_eq h _).symm

namespace IsRicciFlowOn

variable {g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun x : M => TangentSpace (𝓡 n) x)} {I : Set ℝ}

/-- The derivative of the scalar curvature along a space-time curve: the rate in time, times the
speed of the clock, plus a part at most the length of the gradient times the speed in space. -/
theorem exists_hasDerivAt_scal_along (hg : IsRicciFlowOn g I) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) 1 γ) {τ : ℝ → ℝ} {T s₀ : ℝ} (hτ : HasDerivAt τ T s₀)
    (ht : I ∈ 𝓝 (τ s₀)) :
    ∃ d, HasDerivAt (fun s => Global.scal (g (τ s)) (γ s))
        (T * (Global.lap (g (τ s₀)) (Global.scal (g (τ s₀))) (γ s₀) +
          2 * Global.ricNormSq (g (τ s₀)) (γ s₀)) + d) s₀ ∧
      d ^ 2 ≤ Global.gradInner (g (τ s₀)) (Global.scal (g (τ s₀))) (Global.scal (g (τ s₀))) (γ s₀) *
        (g (τ s₀)).inner (γ s₀) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s₀ (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s₀ (1 : ℝ)) := by
  obtain ⟨e, he, O, hO, hsO, q, hq, hqe, hspeed⟩ := exists_chart_speed hγ s₀
  obtain ⟨hy₀, hl⟩ := hqe s₀ hsO
  set t₀ := τ s₀
  have ht₀ : t₀ ∈ I := mem_of_mem_nhds ht
  set F : ℝ × EuclideanSpace ℝ (Fin n) → ℝ := fun p => Global.scal (g p.1) (e.symm p.2)
  have hFd : DifferentiableAt ℝ F (t₀, q s₀) := by
    refine ((((hg.isFlowOn_chart he).isMetricFamilyOn hg.ordConnected
      hg.nontrivial).contDiffOn_scal).congr fun p hp => ?_).differentiableOn (by simp)
      |>.differentiableAt (prod_mem_nhds ht (e.open_target.mem_nhds hy₀))
    simp only [F]
    rw [Global.scal_eq _ he (e.map_target hp.2), e.right_inv hp.2]
  have hqd : HasDerivAt q (deriv q s₀) s₀ :=
    ((hq.differentiableOn one_ne_zero).differentiableAt (hO.mem_nhds hsO)).hasDerivAt
  have hfd : HasDerivAt (fun s => Global.scal (g (τ s)) (γ s))
      (fderiv ℝ F (t₀, q s₀) (T, deriv q s₀)) s₀ := by
    refine (hFd.hasFDerivAt.comp_hasDerivAt s₀ (hτ.prodMk hqd)).congr_of_eventuallyEq ?_
    filter_upwards [hO.mem_nhds hsO] with u hu
    simp only [F, Function.comp_apply, (hqe u hu).2]
  refine ⟨fderiv ℝ (Global.scal (g t₀) ∘ e.symm) (q s₀) (deriv q s₀), hfd.congr_deriv ?_, ?_⟩
  · have h1 : HasDerivAt (fun t => Global.scal (g t) (e.symm (q s₀)))
        (Global.lap (g t₀) (Global.scal (g t₀)) (e.symm (q s₀)) +
          2 * Global.ricNormSq (g t₀) (e.symm (q s₀))) t₀ :=
      (hg.hasDerivWithinAt_scal ht₀ _).hasDerivAt ht
    have h2 : HasDerivAt (fun t => Global.scal (g t) (e.symm (q s₀)))
        (fderiv ℝ F (t₀, q s₀) (1, 0)) t₀ :=
      hFd.hasFDerivAt.comp_hasDerivAt (f := fun t => (t, q s₀)) t₀
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ (q s₀)))
    have h3 : HasFDerivAt (Global.scal (g t₀) ∘ e.symm)
        ((fderiv ℝ F (t₀, q s₀)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))
        (q s₀) :=
      hFd.hasFDerivAt.comp (f := fun y => (t₀, y)) (q s₀) (hasFDerivAt_prodMk_right t₀ _)
    rw [← hl, h1.unique h2, h3.fderiv, show (T, deriv q s₀) =
      T • ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))) + (0, deriv q s₀) by simp, map_add, map_smul]
    simp
  · rw [hspeed (g t₀) s₀ hsO]
    refine (Coord.sq_fderiv_le (isMetricOn_chartMetric (g t₀) he) hy₀ _ _).trans (le_of_eq ?_)
    rw [← hl, Global.gradInner_eq (g t₀) he (e.map_target hy₀)
      ((Global.contMDiff_scal (g t₀) _).of_le (by simp))
      ((Global.contMDiff_scal (g t₀) _).of_le (by simp)), e.right_inv hy₀]

/-- **The integrated Harnack inequality.** -/
theorem scal_mul_exp_le (hg : IsRicciFlowOn g I) {a b c D : ℝ} (hab : a < b) (hI : Icc a b ⊆ I)
    (hc : 0 ≤ c) {x y : M}
    (hmono : ∀ t ∈ Icc a b, ∀ (z : M) (v : TangentSpace (𝓡 n) z),
      (g t).inner z v v ≤ (g a).inner z v v)
    (hR : ∀ t ∈ Icc a b, ∀ z, 0 ≤ Global.scal (g t) z)
    (hrate : ∀ t ∈ Icc a b, ∀ z,
      0 ≤ Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z)
    (hgrad : ∀ t ∈ Icc a b, ∀ z, Global.gradInner (g t) (Global.scal (g t)) (Global.scal (g t)) z ≤
      c * Global.scal (g t) z *
        (Global.lap (g t) (Global.scal (g t)) z + 2 * Global.ricNormSq (g t) z))
    (hd : (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) :=
        ⟨(g a).toRiemannianMetric⟩
      Manifold.riemannianEDist (𝓡 n) x y) < ENNReal.ofReal D) :
    Global.scal (g a) x * Real.exp (-(c * D ^ 2 / (4 * (b - a)))) ≤ Global.scal (g b) y := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨(g a).toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
    Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hd zero_lt_one
  -- the speed at time `a`, the length covered and the clock
  set w : ℝ → ℝ := fun s => √((g a).inner (γ s) (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ))
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ))) with hw
  have hwc : Continuous w := continuous_speed (g a) hγ
  have hw0 : ∀ s, 0 ≤ w s := fun s => Real.sqrt_nonneg _
  set L := ∫ s in (0 : ℝ)..1, w s with hL
  have hLlt : L < D :=
    (ENNReal.ofReal_lt_ofReal_iff'.1 ((ofReal_integral_speed (g a) hγ).trans_lt hlen)).1
  have hL0 : 0 ≤ L := intervalIntegral.integral_nonneg zero_le_one fun s _ => hw0 s
  have hD : 0 < D := hL0.trans_lt hLlt
  set ℓ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, w u
  have hℓ : ∀ s, HasDerivAt ℓ (w s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hwc.intervalIntegrable _ _)
      hwc.stronglyMeasurable.stronglyMeasurableAtFilter hwc.continuousAt
  set τ : ℝ → ℝ := fun s => a + (b - a) * ((ℓ s + (D - L) * s) / D) with hτdef
  have hτ' : ∀ s, HasDerivAt τ ((b - a) * ((w s + (D - L)) / D)) s := fun s =>
    ((((hℓ s).fun_add ((hasDerivAt_id s).const_mul (D - L))).div_const D).const_mul
      (b - a)).const_add a |>.congr_deriv (by simp)
  have hτmono : StrictMono τ := strictMono_of_hasDerivAt_pos hτ' fun s =>
    mul_pos (sub_pos.2 hab) (div_pos (add_pos_of_nonneg_of_pos (hw0 s) (sub_pos.2 hLlt)) hD)
  have hτ0 : τ 0 = a := by simp [hτdef, ℓ]
  have hτ1 : τ 1 = b := by
    simp only [hτdef, ℓ, ← hL, mul_one, add_sub_cancel, div_self hD.ne']
  set k := c * D / (4 * (b - a)) with hk
  have hk0 : 0 ≤ k := div_nonneg (mul_nonneg hc hD.le) (by linarith)
  set f : ℝ → ℝ := fun s => Global.scal (g (τ s)) (γ s) with hf
  have hfc : ContinuousOn f (Icc 0 1) :=
    hg.continuousOn_scal.comp (f := fun s => (τ s, γ s))
      ((continuous_iff_continuousAt.2 fun s => (hτ' s).continuousAt).prodMk
        hγ.continuous).continuousOn fun s hs => ⟨hI ⟨hτ0 ▸ hτmono.monotone hs.1,
          hτ1 ▸ hτmono.monotone hs.2⟩, mem_univ _⟩
  have hstep : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ f', HasDerivAt f f' s ∧ 0 ≤ f' + k * w s * f s := by
    intro s hs
    have hts : τ s ∈ Ioo a b := ⟨hτ0 ▸ hτmono hs.1, hτ1 ▸ hτmono hs.2⟩
    have hts' := Ioo_subset_Icc_self hts
    obtain ⟨d, hfd, hd2⟩ := hg.exists_hasDerivAt_scal_along hγ (hτ' s)
      (mem_of_superset (isOpen_Ioo.mem_nhds hts) (Ioo_subset_Icc_self.trans hI))
    refine ⟨_, hfd, ?_⟩
    set p := Global.lap (g (τ s)) (Global.scal (g (τ s))) (γ s) +
      2 * Global.ricNormSq (g (τ s)) (γ s)
    have hR₀ : 0 ≤ f s := hR _ hts' _
    have hp : 0 ≤ p := hrate _ hts' _
    have hd3 : d ^ 2 ≤ c * f s * p * w s ^ 2 := by
      refine hd2.trans (mul_le_mul (hgrad _ hts' _) ?_ (Global.inner_apply_self_nonneg _ _)
        (mul_nonneg (mul_nonneg hc hR₀) hp))
      exact (hmono _ hts' _ _).trans_eq (Real.sq_sqrt (Global.inner_apply_self_nonneg _ _)).symm
    have hab' : 0 ≤ (b - a) / D := div_nonneg (by linarith) hD.le
    have hdabs : |d| ≤ w s * ((b - a) / D * p + k * f s) := by
      refine abs_le_of_sq_le_sq (hd3.trans ?_)
        (mul_nonneg (hw0 s) (add_nonneg (mul_nonneg hab' hp) (mul_nonneg hk0 hR₀)))
      calc c * f s * p * w s ^ 2
          = w s ^ 2 * (4 * ((b - a) / D * p) * (k * f s)) := by
            rw [hk]
            field_simp [hD.ne', (sub_pos.2 hab).ne']
        _ ≤ w s ^ 2 * ((b - a) / D * p + k * f s) ^ 2 :=
            mul_le_mul_of_nonneg_left (four_mul_le_sq_add _ _) (sq_nonneg _)
        _ = _ := by ring
    have hT : w s * ((b - a) / D) ≤ (b - a) * ((w s + (D - L)) / D) := by
      rw [show (b - a) * ((w s + (D - L)) / D) = w s * ((b - a) / D) + (b - a) / D * (D - L) by
        ring]
      exact le_add_of_nonneg_right (mul_nonneg hab' (by linarith))
    nlinarith [(abs_le.1 hdabs).1, mul_le_mul_of_nonneg_right hT hp]
  have hmain : MonotoneOn (fun s => f s * Real.exp (k * ℓ s)) (Icc 0 1) := by
    have hℓc : Continuous ℓ := continuous_iff_continuousAt.2 fun s => (hℓ s).continuousAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (hfc.mul (Real.continuous_exp.comp (hℓc.const_mul k)).continuousOn) ?_ ?_
    all_goals
      intro s hs
      rw [interior_Icc] at hs
      obtain ⟨f', hf', hnn⟩ := hstep s hs
      have hd := hf'.fun_mul ((hℓ s).const_mul k).exp
    · exact hd.differentiableAt.differentiableWithinAt
    rw [hd.deriv]
    nlinarith [mul_nonneg (Real.exp_pos (k * ℓ s)).le hnn]
  have h := hmain (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [hf, hτ0, hτ1, hγ0, hγ1, ℓ, intervalIntegral.integral_same, mul_zero, Real.exp_zero,
    mul_one, ← hL] at h
  have hkL : k * L ≤ c * D ^ 2 / (4 * (b - a)) := by
    rw [hk, div_mul_eq_mul_div, div_le_div_iff_of_pos_right (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hLlt.le (mul_nonneg hc hD.le)]
  calc Global.scal (g a) x * Real.exp (-(c * D ^ 2 / (4 * (b - a))))
      ≤ Global.scal (g b) y * Real.exp (k * L) *
          Real.exp (-(c * D ^ 2 / (4 * (b - a)))) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = Global.scal (g b) y * Real.exp (k * L - c * D ^ 2 / (4 * (b - a))) := by
        rw [mul_assoc, ← Real.exp_add, ← sub_eq_add_neg]
    _ ≤ Global.scal (g b) y :=
        mul_le_of_le_one_right (hR b (right_mem_Icc.2 hab.le) y)
          (Real.exp_le_one_iff.2 (by linarith))

end IsRicciFlowOn

end Riemannian

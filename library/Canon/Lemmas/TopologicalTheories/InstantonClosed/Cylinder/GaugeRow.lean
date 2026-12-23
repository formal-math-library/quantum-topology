/-
The gauge fixing row of the linearised operator of a trajectory, by pure gauge sections.
-/
import Canon.Lemmas.Analysis.ExponentialIntegrable
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.SectionSubmodules
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GaugeOrthogonal
import Canon.Lemmas.TopologicalTheories.InstantonFloer.Translation
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sections orthogonal to the range of a regular trajectory's operator

The derivative of `*F_A + grad π A` along `d_A ξ` is its bracket with `ξ`, so along a trajectory
the linearised operator sends the pure gauge section `(∂ξ/∂t, d_A ξ)` to
`(∂²ξ/∂t² - d_A^* d_A ξ, 0)`.
A decaying section orthogonal to the whole range therefore has a function `η` with
`∫ |∂η/∂t|² + |d_A η|² = 0`, which vanishes; where the 1-form row is onto, its 1-form vanishes
too.

* `FarTopology.InstantonClosed.Cylinder.linearizedOperator_pureGauge`: the image of pure gauge.
* `FarTopology.InstantonClosed.Cylinder.eq_zero_of_orthogonal`: nothing is orthogonal to the range
  of the linearised operator of a transversely cut out trajectory.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {A : ℝ → Form M} {F : ℝ → M → ℍ[ℝ]}

variable (e) in
/-- The pure gauge path of pairs `(∂ξ/∂t, d_A ξ)` of a path of functions. -/
def pureGauge (A : ℝ → Form M) (ξ : ℝ → M → ℍ[ℝ]) : PairPath M :=
  fun t => (fun x => deriv (fun s => ξ s x) t, covDeriv e (A t) (ξ t))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The bracket of smooth families is smooth. -/
theorem isSmoothFamily_lie {G : ℝ → M → ℍ[ℝ]} (hF : IsSmoothFamily F) (hG : IsSmoothFamily G) :
    IsSmoothFamily fun t x => ⁅F t x, G t x⁆ := by
  simp only [Ring.lie_def]
  exact (contDiff_mul.comp_contMDiff (hF.prodMk_space hG)).sub
    (contDiff_mul.comp_contMDiff (hG.prodMk_space hF))

/-- The covariant derivative along a smooth path is a smooth family. -/
theorem isSmoothFamily_covDeriv (hA : IsSmoothPath A) (hF : IsSmoothFamily F) (a : Fin 3) :
    IsSmoothFamily fun t => covDeriv e (A t) (F t) a :=
  (contMDiff_deriv_family e hF a).add (isSmoothFamily_lie (hA a) hF)

/-- The covariant divergence along a smooth path is a smooth family. -/
theorem isSmoothFamily_covAdjoint {B : ℝ → Form M} (hA : IsSmoothPath A) (hB : IsSmoothPath B) :
    IsSmoothFamily fun t => covAdjoint e (A t) (B t) :=
  (ContMDiff.sum fun a _ => ((contMDiff_deriv_family e (hB a) a).add
    (((ContMDiff.sum fun j _ => Manifold.contMDiff_structureFunction e.isFrame j a j).comp
      contMDiff_snd).smul (hB a))).add (isSmoothFamily_lie (hA a) (hB a))).neg

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative in time of an imaginary family is imaginary. -/
theorem re_timeDeriv_eq_zero (hF : IsSmoothFamily F) (hre : ∀ t x, (F t x).re = 0) (t : ℝ)
    (x : M) : (deriv (fun s => F s x) t).re = 0 := by
  have h := (innerSL ℝ (1 : ℍ[ℝ])).hasFDerivAt.comp_hasDerivAt t
    ((contDiff_time hF x).differentiable (by simp) t).hasDerivAt
  have h' := h.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    (.of_forall fun s => by simp [Quaternion.inner_def, hre s x]))
  simpa [Quaternion.inner_def] using h'

/-- The pure gauge path of a smooth imaginary family is a smooth path of imaginary pairs. -/
theorem pureGauge_mem_smoothPaths (hA : IsSmoothPath A) (hc : ∀ t, IsConnection (A t))
    (hF : IsSmoothFamily F) (hre : ∀ t x, (F t x).re = 0) :
    pureGauge e A F ∈ smoothPaths M := by
  refine ⟨⟨contMDiff_timeDeriv hF, isSmoothFamily_covDeriv hA hF⟩, fun t x =>
    ⟨re_timeDeriv_eq_zero hF hre t x, fun a => ?_⟩⟩
  simp [pureGauge, covDeriv, Ring.lie_def,
    re_deriv_eq_zero e (contMDiff_slice hF t) (hre t) a x, (hc t a).2 x, hre t x]
  ring

/-- A smooth path of imaginary pairs of compact support in time is a section. -/
theorem mem_sections_of_eq_zero [CompactSpace M] {u : PairPath M} (hu : u ∈ smoothPaths M)
    {R : ℝ} (h0 : ∀ t, R < |t| → u t = 0) : u ∈ sections e := by
  have hz : ∀ j t, R < |t| → timeDeriv^[j] u t = 0 := fun j => by
    induction j with
    | zero => exact h0
    | succ j ih =>
      intro t ht
      have hev : ∀ᶠ s in 𝓝 t, timeDeriv^[j] u s = 0 :=
        (continuous_abs.tendsto t).eventually (eventually_gt_nhds ht) |>.mono fun s hs => ih s hs
      rw [Function.iterate_succ_apply']
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
      · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
          (hev.mono fun s hs => by simp [hs])).deriv
      · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
          (hev.mono fun s hs => by simp [hs])).deriv
  have hw : ∀ (w : List (Fin 3)) x, e.iteratedDeriv w (0 : M → ℍ[ℝ]) x = 0 := fun w => by
    induction w with
    | nil => exact fun x => rfl
    | cons i v ih =>
      intro x
      rw [OrientedFrame.iteratedDeriv, List.foldr_cons, ← OrientedFrame.iteratedDeriv, funext ih]
      simp [OrientedFrame.deriv, Manifold.frameDeriv]
      rfl
  refine ⟨hu.1.1, hu.1.2, hu.2, 1, one_pos, fun j w => ?_⟩
  obtain ⟨C, hC⟩ := exists_bound_timeDeriv e hu.1 j w (isCompact_Icc (a := -R) (b := R))
  refine ⟨|C| * Real.exp R, fun t _ x => ?_⟩
  rcases le_or_gt |t| R with ht | ht
  · have hle : C ≤ |C| * Real.exp R * Real.exp (-1 * |t|) := by
      rw [mul_assoc, ← Real.exp_add]
      exact (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C)
        (Real.one_le_exp (by linarith)))
    have h := hC t (abs_le.1 ht) x
    exact ⟨h.1.trans hle, fun a => (h.2 a).trans hle⟩
  · have hpos : (0 : ℝ) ≤ |C| * Real.exp R * Real.exp (-1 * |t|) := by positivity
    simp only [hz j t ht, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, hw, norm_zero]
    exact ⟨hpos, fun _ => hpos⟩

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M}

omit [T2Space M] in
variable (P π) in
/-- **The linearised vector field on an infinitesimal gauge transformation** is the bracket with
the vector field. -/
theorem starCovCurl_add_gradientDeriv_covDeriv {B : Form M} (hB : IsConnection B) {ξ : M → ℍ[ℝ]}
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ) (hre : ∀ x, (ξ x).re = 0) (a : Fin 3) (x : M) :
    starCovCurl e B (covDeriv e B ξ) a x + P.gradientDeriv π B (covDeriv e B ξ) a x =
      ⁅vectorField P π B a x, ξ x⁆ := by
  obtain ⟨g, hgG, hgs, hgB, hv, hg0, hgd⟩ := exists_gauge_path (e := e) hB hξ hre
  have h1 := hasDerivAt_vectorField_path (P := P) (π := π) hgs
    (fun s => isConnection_gaugeTransform e (hgG s) hB) 0 a x
  simp only [hgB, hv] at h1
  obtain ⟨L, hL⟩ := exists_clm_eq_star
  have hs : HasDerivAt (fun s => star (g s x)) (star (ξ x)) 0 := by
    simp only [← hL]
    exact L.hasFDerivAt.comp_hasDerivAt 0 (hgd x)
  have h2 := (hs.mul_const (vectorField P π B a x)).fun_mul (hgd x)
  refine (h1.unique (h2.congr_of_eventuallyEq (.of_forall fun s => ?_))).trans ?_
  · simp only [vectorField, Pi.add_apply]
    rw [starCurvature_gaugeTransform e (hgG s) hB, P.gradient_gaugeTransform π (hgG s) hB,
      mul_add, add_mul]
  · have hst : star (ξ x) = -ξ x := by ext <;> simp [hre x]
    simp [congrFun hg0 x, hst, Ring.lie_def]
    abel

omit [T2Space M] [CompactSpace M] in
/-- The covariant derivative of a family of functions along a trajectory varies by the covariant
derivative of the velocity of the family and the bracket with the vector field. -/
theorem hasDerivAt_covDeriv_flowLine (hA : IsFlowLine P π α β A) (hF : IsSmoothFamily F) (t : ℝ)
    (a : Fin 3) (x : M) :
    HasDerivAt (fun s => covDeriv e (A s) (F s) a x)
      (covDeriv e (A t) (fun y => deriv (fun s => F s y) t) a x +
        ⁅vectorField P π (A t) a x, F t x⁆) t := by
  have hs : IsSmoothPath A := hA.2.1
  have hAx : HasDerivAt (fun s => A s a x) (vectorField P π (A t) a x) t :=
    hA.2.2.1 t a x ▸ hasDerivAt_formVelocity hs t a x
  have hFx := ((contDiff_time hF x).differentiable (by simp) t).hasDerivAt
  refine (((hasDerivAt_deriv_family e hF a t x).fun_add
    ((hAx.fun_mul hFx).fun_sub (hFx.fun_mul hAx))).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun s => by simp [covDeriv, OrientedFrame.deriv, Ring.lie_def])
  simp [covDeriv, OrientedFrame.deriv, Ring.lie_def]
  abel

omit [T2Space M] in
/-- **The linearised operator of a trajectory on pure gauge.** -/
theorem linearizedOperator_pureGauge (hA : IsFlowLine P π α β A) (hF : IsSmoothFamily F)
    (hre : ∀ t x, (F t x).re = 0) (t : ℝ) :
    linearizedOperator P π A (pureGauge e A F) t =
      (fun x => deriv (fun s => deriv (fun r => F r x) s) t -
        covAdjoint e (A t) (covDeriv e (A t) (F t)) x, 0) := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · simp [linearizedOperator, timeDeriv, pureGauge, hessian, extendedHessian]
  · have hd := hasDerivAt_covDeriv_flowLine hA hF t a x
    have h := starCovCurl_add_gradientDeriv_covDeriv P π (hA.1 t) (contMDiff_slice hF t) (hre t)
      a x
    simp [linearizedOperator, timeDeriv, pureGauge, hessian, extendedHessian, hd.deriv, ← h]
    abel

variable (e) in
/-- Green's formula for the covariant derivative of a function. -/
theorem integral_inner_covAdjoint_covDeriv {B : Form M} (hB : IsConnection B) {f g : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) :
    ∫ x, ⟪covAdjoint e B (covDeriv e B f) x, g x⟫ ∂Manifold.frameVolume e.toFun =
      ∫ x, ∑ a, ⟪covDeriv e B f a x, covDeriv e B g a x⟫ ∂Manifold.frameVolume e.toFun := by
  have h := integral_inner_extendedHessian e B hB ((0 : M → ℍ[ℝ]), covDeriv e B f) (g, 0)
    contMDiff_const (fun a => contMDiff_slice (isSmoothFamily_covDeriv (e := e)
      (A := fun _ => B) (F := fun _ => f) (fun b => (hB b).1.comp contMDiff_snd)
      (hf.comp contMDiff_snd) a) 0) hg fun _ => contMDiff_const
  have hc : ∀ a x, starCovCurl e B 0 a x = 0 := fun a x => by
    simp [starCovCurl, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact sub_self _
  simpa [pairInner, extendedHessian, hc] using h

/-- A continuous function `g ≥ 0` of the time which is, against every cutoff, the derivative of an
integrable function `h` vanishes: take cutoffs that change slowly. -/
theorem eq_zero_of_cutoff {g h : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ t, 0 ≤ g t)
    (hh : Integrable h)
    (key : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, χ t * g t = -∫ t, deriv χ t * h t) (t : ℝ) : g t = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨C, hC⟩ := (hf.continuous_deriv (by simp)).bounded_above_of_compact_support
    f.hasCompactSupport.deriv
  have hc : ∀ R : ℝ, 0 < R → ContDiff ℝ ∞ fun s => f (R⁻¹ * (s - t)) := fun R _ =>
    hf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hsupp : ∀ R : ℝ, 0 < R → HasCompactSupport fun s => f (R⁻¹ * (s - t)) := fun R hR =>
    HasCompactSupport.intro (isCompact_closedBall t (2 * R)) fun s hs => by
      refine f.zero_of_le_dist ?_
      rw [Metric.mem_closedBall, not_le, Real.dist_eq] at hs
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 hR), inv_mul_eq_div]
      exact (le_div_iff₀ hR).2 hs.le
  have hi : ∀ R : ℝ, 0 < R → Integrable fun s => f (R⁻¹ * (s - t)) * g s := fun R hR =>
    ((hc R hR).continuous.mul hg).integrable_of_hasCompactSupport (hsupp R hR).mul_right
  have hle : ∀ R : ℝ, 2 ≤ R → ∫ s, f ((1 : ℝ)⁻¹ * (s - t)) * g s ≤ R⁻¹ * (C * ∫ s, |h s|) := by
    intro R hR
    have hR0 : 0 < R := two_pos.trans_le hR
    refine (integral_mono (hi 1 one_pos) (hi R hR0) fun s => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_right ?_ (hg0 s)
      by_cases hs : |s - t| ≤ 2
      · refine f.le_one.trans (f.one_of_mem_closedBall ?_).ge
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 hR0),
          inv_mul_eq_div]
        exact (div_le_one hR0).2 (hs.trans hR)
      · refine (f.zero_of_le_dist ?_).trans_le f.nonneg
        rw [Real.dist_eq, inv_one, one_mul, sub_zero]
        exact (not_le.1 hs).le
    · rw [key _ (hc R hR0) (hsupp R hR0), ← integral_const_mul, ← integral_const_mul]
      refine (neg_le_abs _).trans ((abs_integral_le_integral_abs).trans ?_)
      refine integral_mono_of_nonneg (.of_forall fun s => abs_nonneg _)
        ((hh.abs.const_mul C).const_mul R⁻¹) (.of_forall fun s => ?_)
      have hd : deriv (fun s => f (R⁻¹ * (s - t))) s = R⁻¹ * deriv f (R⁻¹ * (s - t)) := by
        have h1 : HasDerivAt (fun s : ℝ => R⁻¹ * (s - t)) (R⁻¹ * 1) s :=
          ((hasDerivAt_id s).sub_const t).const_mul R⁻¹
        have h2 := ((hf.differentiable (by simp)) (R⁻¹ * (s - t))).hasDerivAt.comp s h1
        rw [mul_one] at h2
        exact (h2.deriv).trans (mul_comm _ _)
      simp only [hd, abs_mul, abs_of_pos (inv_pos.2 hR0), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _))
        (inv_pos.2 hR0).le
  have h0 : ∫ s, f ((1 : ℝ)⁻¹ * (s - t)) * g s ≤ 0 := by
    have h1 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul_const (C * ∫ s, |h s|)
    rw [zero_mul] at h1
    exact ge_of_tendsto h1 ((eventually_ge_atTop 2).mono hle)
  by_contra hne
  refine h0.not_gt (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := t)
    ((hc 1 one_pos).continuous.mul hg) (hsupp 1 one_pos).mul_right
    (fun s => mul_nonneg f.nonneg (hg0 s)) ?_)
  simpa [f.one_of_mem_closedBall (Metric.mem_closedBall_self f.rIn_pos.le)] using hne

/-- A decaying path of pairs whose functions vanish is zero if it is orthogonal to a path of pairs
with the same forms. -/
theorem eq_zero_of_row {c : PairPath M} (hc0 : ∀ t x, (c t).1 x = 0)
    (hc : ∀ a, IsSmoothFamily fun t => (c t).2 a) (hsmall : IsExpSmall e univ c) {v : PairPath M}
    (hv : ∀ t, (v t).2 = (c t).2)
    (h0 : ∫ t, ∫ x, pairInner (v t) (c t) x ∂Manifold.frameVolume e.toFun = 0) : c = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨δ, hδ, hbd⟩ := hsmall
  obtain ⟨C, hC⟩ := hbd 0 []
  set q : ℝ → M → ℝ := fun t x => ∑ a, ⟪(c t).2 a x, (c t).2 a x⟫
  have hqc : Continuous fun p : ℝ × M => q p.1 p.2 :=
    continuous_finsetSum _ fun a _ => (hc a).continuous.inner (hc a).continuous
  have hqt : ∀ t, Continuous (q t) := fun t => hqc.comp (.prodMk_right t)
  have hq0 : ∀ t x, 0 ≤ q t x := fun t x => Finset.sum_nonneg fun a _ => real_inner_self_nonneg
  have hQc : Continuous fun t => ∫ x, q t x ∂μ := by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := q) hqc
      (isCompact_univ (X := M))
  have hQi : Integrable fun t => ∫ x, q t x ∂μ := by
    refine ((integrable_exp_neg_abs_time (add_pos hδ hδ)).const_mul
      (3 * (|C| * |C|) * μ.real univ)).mono' hQc.aestronglyMeasurable (.of_forall fun t => ?_)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint (hqt t).norm)
      (integrable_const (3 * (|C| * |C|) * Real.exp (-(δ + δ) * |t|))) fun x => ?_).trans_eq ?_)
    · refine (norm_sum_le_of_le _ fun a _ => ?_ : _ ≤ ∑ _ : Fin 3,
        |C| * |C| * Real.exp (-(δ + δ) * |t|)).trans_eq ?_
      · rw [show -(δ + δ) * |t| = -δ * |t| + -δ * |t| by ring, Real.exp_add, mul_mul_mul_comm]
        have hle := ((hC t trivial x).2 a).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul hle hle (norm_nonneg _) (by positivity))
      · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
    · rw [integral_const, smul_eq_mul]
      ring
  have hQ : ∀ t, ∫ x, q t x ∂μ = 0 := by
    have h1 : ∀ t, ∫ x, pairInner (v t) (c t) x ∂μ = ∫ x, q t x ∂μ := fun t => by
      simp only [pairInner, hc0, inner_zero_right, hv, zero_add, q]
    simp only [h1] at h0
    exact congrFun ((hQc.ae_eq_iff_eq volume continuous_const).1
      ((integral_eq_zero_iff_of_nonneg (fun t => integral_nonneg (hq0 t)) hQi).1 h0))
  refine funext fun t => Prod.ext (funext fun x => hc0 t x) (funext fun a => funext fun x => ?_)
  have hx : q t x = 0 := congrFun (((hqt t).ae_eq_iff_eq μ continuous_const).1
    ((integral_eq_zero_iff_of_nonneg (hq0 t) (hint (hqt t))).1 (hQ t))) x
  exact inner_self_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg).1 hx a (Finset.mem_univ a))

/-- **Nothing but zero is orthogonal to the range** of the linearised operator of a transversely
cut out trajectory, among the decaying sections. -/
theorem eq_zero_of_orthogonal (hA : IsFlowLine P π α β A) (hreg : IsRegular P π A)
    {c : PairPath M} (hc : c ∈ sections e)
    (horth : ∀ u ∈ sections e,
      ∫ t, ∫ x, pairInner (linearizedOperator P π A u t) (c t) x
        ∂Manifold.frameVolume e.toFun = 0) : c = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have := Manifold.isOpenPosMeasure_frameVolume e.isFrame
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set μ := Manifold.frameVolume e.toFun with hμ
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f μ := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpar : ∀ {f : ℝ → M → ℝ}, (Continuous fun p : ℝ × M => f p.1 p.2) →
      Continuous fun t => ∫ x, f t x ∂μ := fun {f} hf => by
    simpa using continuous_parametric_integral_of_continuous (μ := μ) (f := f) hf
      (isCompact_univ (X := M))
  have hzero : ∀ {f : M → ℝ}, Continuous f → (∀ x, 0 ≤ f x) → ∫ x, f x ∂μ = 0 → ∀ x, f x = 0 :=
    fun hf h0 h x => congrFun ((hf.ae_eq_iff_eq μ continuous_const).1
      ((integral_eq_zero_iff_of_nonneg h0 (hint hf)).1 h)) x
  have hs : IsSmoothPath A := hA.2.1
  obtain ⟨hη, hb, hcre, δ, hδ, hbd⟩ := hc
  set η : ℝ → M → ℍ[ℝ] := fun t => (c t).1
  have hηs : IsSmoothFamily η := hη
  have hηre : ∀ t x, (η t x).re = 0 := fun t x => (hcre t x).1
  set η' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => η s x) t
  have hη's : IsSmoothFamily η' := contMDiff_timeDeriv hηs
  obtain ⟨C₀, hC₀⟩ := hbd 0 []
  obtain ⟨C₁, hC₁⟩ := hbd 1 []
  set g : ℝ → ℝ := fun t =>
    ∫ x, ⟪η' t x, η' t x⟫ + ∑ a, ⟪covDeriv e (A t) (η t) a x, covDeriv e (A t) (η t) a x⟫ ∂μ
  set h : ℝ → ℝ := fun t => ∫ x, ⟪η' t x, η t x⟫ ∂μ
  have hgc : Continuous g := hpar ((hη's.continuous.inner hη's.continuous).add
    (continuous_finsetSum _ fun a _ => (isSmoothFamily_covDeriv hs hηs a).continuous.inner
      (isSmoothFamily_covDeriv hs hηs a).continuous))
  have hhc : Continuous h := hpar (hη's.continuous.inner hηs.continuous)
  have hg0 : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun x =>
    add_nonneg real_inner_self_nonneg (Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
  have hhi : Integrable h := by
    refine ((integrable_exp_neg_abs_time (add_pos hδ hδ)).const_mul
      (|C₁| * |C₀| * μ.real univ)).mono' hhc.aestronglyMeasurable (.of_forall fun t => ?_)
    refine (norm_integral_le_integral_norm _).trans ((integral_mono (hint (continuous_norm.comp
      ((contMDiff_slice hη's t).continuous.inner (contMDiff_slice hηs t).continuous)))
      (integrable_const (|C₁| * |C₀| * Real.exp (-(δ + δ) * |t|))) fun x => ?_).trans_eq ?_)
    · rw [show -(δ + δ) * |t| = -δ * |t| + -δ * |t| by ring, Real.exp_add, mul_mul_mul_comm]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul
        ((hC₁ t trivial x).1.trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
        ((hC₀ t trivial x).1.trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
        (norm_nonneg _) (by positivity))
    · rw [integral_const, smul_eq_mul]
      ring
  have key : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      ∫ t, χ t * g t = -∫ t, deriv χ t * h t := by
    intro χ hχ hχc
    obtain ⟨R, hR⟩ := hχc.isCompact.isBounded.exists_norm_le
    have hχ0 : ∀ t, R < |t| → χ t = 0 := fun t ht =>
      image_eq_zero_of_notMem_tsupport fun hmem => (hR t hmem).not_gt ht
    set ξ : ℝ → M → ℍ[ℝ] := fun t x => χ t • η t x
    have hξs : IsSmoothFamily ξ := (hχ.contMDiff.comp contMDiff_fst).smul hηs
    have hξre : ∀ t x, (ξ t x).re = 0 := fun t x => by simp [ξ, hηre t x]
    have hpg : pureGauge e A ξ ∈ sections e := by
      refine mem_sections_of_eq_zero (pureGauge_mem_smoothPaths hs hA.1 hξs hξre) (R := R)
        fun t ht => ?_
      have hev : ∀ᶠ s in 𝓝 t, χ s = 0 :=
        ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono fun s hs => hχ0 s hs
      refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
      · exact ((hasDerivAt_const t (0 : ℍ[ℝ])).congr_of_eventuallyEq
          (hev.mono fun s hs => by simp [ξ, hs])).deriv
      · simp [pureGauge, covDeriv, ξ, hχ0 t ht, OrientedFrame.deriv, Manifold.frameDeriv,
          mfderiv_const, Ring.lie_def]
        exact add_zero 0
    have hξ' : ∀ t x, deriv (fun s => ξ s x) t = deriv χ t • η t x + χ t • η' t x := fun t x => by
      simp only [ξ]
      rw [(((hχ.differentiable (by simp) t).hasDerivAt).fun_smul
        (((contDiff_time hηs x).differentiable (by simp) t).hasDerivAt)).deriv, add_comm]
    set ξ' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => ξ s x) t
    have hξ's : IsSmoothFamily ξ' := contMDiff_timeDeriv hξs
    set ξ'' : ℝ → M → ℍ[ℝ] := fun t x => deriv (fun s => ξ' s x) t
    have hξ''s : IsSmoothFamily ξ'' := contMDiff_timeDeriv hξ's
    set K : ℝ → ℝ := fun t => ∫ x, ⟪ξ' t x, η t x⟫ ∂μ
    set K' : ℝ → ℝ := fun t => ∫ x, ⟪ξ' t x, η' t x⟫ + ⟪ξ'' t x, η t x⟫ ∂μ
    have hK' : Continuous K' := hpar ((hξ's.continuous.inner hη's.continuous).add
      (hξ''s.continuous.inner hηs.continuous))
    have hK : ∀ t, HasDerivAt K (K' t) t := fun t => hasDerivAt_integral_family e
      (f' := fun t x => ⟪ξ' t x, η' t x⟫ + ⟪ξ'' t x, η t x⟫)
      (fun s => (contMDiff_slice hξ's s).continuous.inner (contMDiff_slice hηs s).continuous)
      ((hξ's.continuous.inner hη's.continuous).add (hξ''s.continuous.inner hηs.continuous))
      (fun s x => (((contDiff_time hξ's x).differentiable (by simp) s).hasDerivAt).inner ℝ
        (((contDiff_time hηs x).differentiable (by simp) s).hasDerivAt)) t
    have hsupp : ∀ t, R < |t| → K t = 0 ∧ K' t = 0 := by
      have h0 : ∀ t, R < |t| → K t = 0 := fun t ht => by
        have hev : ∀ᶠ s in 𝓝 t, χ s = 0 :=
          ((continuous_abs.tendsto t).eventually (eventually_gt_nhds ht)).mono fun s hs => hχ0 s hs
        simp [K, ξ', hξ', hχ0 t ht,
          ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv]
      exact fun t ht => ⟨h0 t ht, (hK t).deriv.symm.trans ((hasDerivAt_const t (0 : ℝ)
        ).congr_of_eventuallyEq (((continuous_abs.tendsto t).eventually
          (eventually_gt_nhds ht)).mono fun s hs => h0 s hs)).deriv⟩
    have hcpt : ∀ {f : ℝ → ℝ}, (∀ t, R < |t| → f t = 0) → HasCompactSupport f := fun h0 =>
      HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht =>
        h0 t (not_le.1 fun hle => ht (abs_le.1 hle))
    have hKi : Integrable K' :=
      hK'.integrable_of_hasCompactSupport (hcpt fun t ht => (hsupp t ht).2)
    have hKc : Continuous K := continuous_iff_continuousAt.2 fun t => (hK t).continuousAt
    have hK0 : ∫ t, K' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable hK hKi
      (hKc.integrable_of_hasCompactSupport (hcpt fun t ht => (hsupp t ht).1))
    have hχg : Integrable fun t => χ t * g t :=
      (hχ.continuous.mul hgc).integrable_of_hasCompactSupport hχc.mul_right
    have hχh : Integrable fun t => deriv χ t * h t :=
      ((hχ.continuous_deriv (by simp)).mul hhc).integrable_of_hasCompactSupport
        hχc.deriv.mul_right
    have hpair : ∀ t, ∫ x, pairInner (linearizedOperator P π A (pureGauge e A ξ) t) (c t) x ∂μ =
        K' t - (deriv χ t * h t + χ t * g t) := fun t => by
      have hd : ∀ a x,
          covDeriv e (A t) (ξ t) a x = χ t • covDeriv e (A t) (η t) a x := fun a x => by
        have hsm : e.deriv a (fun y => χ t • η t y) x = χ t • e.deriv a (η t) x :=
          e.deriv_const_smul a (χ t) ((contMDiff_slice hηs t x).mdifferentiableAt (by simp))
        simp [covDeriv, ξ, hsm, Ring.lie_def, smul_sub]
      have hca : Continuous fun x => ⟪covAdjoint e (A t) (covDeriv e (A t) (ξ t)) x, η t x⟫ :=
        (contMDiff_slice (isSmoothFamily_covAdjoint hs (isSmoothFamily_covDeriv hs hξs))
          t).continuous.inner (contMDiff_slice hηs t).continuous
      have hi₁ : Continuous fun x => ⟪ξ' t x, η' t x⟫ :=
        (contMDiff_slice hξ's t).continuous.inner (contMDiff_slice hη's t).continuous
      have hi₂ : Continuous fun x => ⟪ξ'' t x, η t x⟫ :=
        (contMDiff_slice hξ''s t).continuous.inner (contMDiff_slice hηs t).continuous
      have hi₃ : Continuous fun x =>
          ∑ a, ⟪covDeriv e (A t) (η t) a x, covDeriv e (A t) (η t) a x⟫ :=
        continuous_finsetSum _ fun a _ => (contMDiff_slice (isSmoothFamily_covDeriv hs hηs a)
          t).continuous.inner (contMDiff_slice (isSmoothFamily_covDeriv hs hηs a) t).continuous
      have hi₄ : Continuous fun x => ⟪η' t x, η' t x⟫ :=
        (contMDiff_slice hη's t).continuous.inner (contMDiff_slice hη's t).continuous
      have hi₅ : Continuous fun x => ⟪η t x, η' t x⟫ :=
        (contMDiff_slice hηs t).continuous.inner (contMDiff_slice hη's t).continuous
      have e1 : ∫ x, pairInner (linearizedOperator P π A (pureGauge e A ξ) t) (c t) x ∂μ =
          ∫ x, ⟪ξ'' t x, η t x⟫ ∂μ -
            χ t * ∫ x, ∑ a, ⟪covDeriv e (A t) (η t) a x, covDeriv e (A t) (η t) a x⟫ ∂μ := by
        rw [linearizedOperator_pureGauge hA hξs hξre t]
        simp only [pairInner, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero,
          inner_sub_left]
        rw [integral_sub (hint hi₂) (hint hca), integral_inner_covAdjoint_covDeriv e (hA.1 t)
          (contMDiff_slice hξs t) (contMDiff_slice hηs t), ← integral_const_mul]
        simp only [hd, real_inner_smul_left, Finset.mul_sum]
        rfl
      have e2 : ∫ x, ⟪ξ' t x, η' t x⟫ ∂μ =
          deriv χ t * h t + χ t * ∫ x, ⟪η' t x, η' t x⟫ ∂μ := by
        simp only [ξ', hξ', inner_add_left, real_inner_smul_left, h]
        rw [integral_add ((hint hi₅).const_mul _) ((hint hi₄).const_mul _), integral_const_mul,
          integral_const_mul]
        simp only [real_inner_comm (η' t _) (η t _)]
      rw [e1]
      simp only [K', g]
      rw [integral_add (hint hi₁) (hint hi₂), integral_add (hint hi₄) (hint hi₃), e2]
      ring
    have := horth _ hpg
    simp only [hpair] at this
    rw [integral_sub hKi (show Integrable fun t => deriv χ t * h t + χ t * g t from hχh.add hχg),
      hK0, integral_add hχh hχg] at this
    linarith
  have hgz : ∀ t, g t = 0 := eq_zero_of_cutoff hgc hg0 hhi key
  have hη'0 : ∀ t x, η' t x = 0 := fun t x => by
    have h1 := hzero (f := fun x => ⟪η' t x, η' t x⟫ +
        ∑ a, ⟪covDeriv e (A t) (η t) a x, covDeriv e (A t) (η t) a x⟫)
      (((contMDiff_slice hη's t).continuous.inner (contMDiff_slice hη's t).continuous).add
        (continuous_finsetSum _ fun a _ => (contMDiff_slice (isSmoothFamily_covDeriv hs hηs a)
          t).continuous.inner (contMDiff_slice (isSmoothFamily_covDeriv hs hηs a) t).continuous))
      (fun x => add_nonneg real_inner_self_nonneg
        (Finset.sum_nonneg fun a _ => real_inner_self_nonneg)) (hgz t) x
    exact inner_self_eq_zero.1 ((add_eq_zero_iff_of_nonneg real_inner_self_nonneg
      (Finset.sum_nonneg fun a _ => real_inner_self_nonneg)).1 h1).1
  have hη0 : ∀ t x, η t x = 0 := fun t x => by
    have hconst : ∀ s, η s x = η t x := fun s => is_const_of_deriv_eq_zero
      ((contDiff_time hηs x).differentiable (by simp)) (fun r => hη'0 r x) s t
    have hlim : Tendsto (fun s => η s x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun s => |C₀| * Real.exp (-δ * |s|)) (.of_forall fun s =>
        (hC₀ s trivial x).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le))
        ?_
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_abs_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hδ))).const_mul |C₀|)
    simp only [hconst] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  obtain ⟨u, hu, huw⟩ := hreg c ⟨hη, hb, hcre, δ, hδ, hbd⟩
  exact eq_zero_of_row hη0 hb ⟨δ, hδ, hbd⟩ huw (horth u hu)

end FarTopology.InstantonClosed.Cylinder

end

/-
A parallel unit field splits off a line locally.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Riemannian.CurvatureTensor
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# The local product coordinates of a parallel unit field

Let `X` be a field of length one with vanishing covariant derivative.  The form dual to `X` is
closed, so near a point it is the differential of a function `f`.  Moving the hyperplane at the
point along the flow of `X` to the levels of `f` gives coordinates `(z, s)` with `f = f y₀ + s` and
`∂ₛ = X`, and in these the metric is `h(z) + ds²`.

The coordinates depend on `X` and `f` alone, so one system serves all metrics for which `X` is
parallel with dual form `df`, for instance the metrics of a flow.

## Main results

* `Riemannian.IsMetricOn.exists_potential_of_parallel`: the function `f`.
* `Riemannian.exists_flow_coordinates`: the coordinates.
* `Riemannian.levelMetric`, `Riemannian.IsMetricOn.product_of_parallel`: the product form of the metric in them.
* `Riemannian.IsMetricOn.exists_product_coordinates`: the local splitting.
-/

open Set Filter Metric Module
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {X : E → E} {f : E → ℝ} {y₀ : E} {n : ℕ}

/-- Where a parallel field is smooth, a function has it as gradient near every point. -/
theorem IsMetricOn.exists_potential_of_parallel (hg : IsMetricOn g U)
    (hX : ContDiffOn ℝ ∞ X U)
    (hpar : ∀ z ∈ U, ∀ u, fderiv ℝ X z u + christoffel g z u (X z) = 0) (hy : y₀ ∈ U) :
    ∃ r > 0, ball y₀ r ⊆ U ∧ ∃ f : E → ℝ, ContDiffOn ℝ ∞ f (ball y₀ r) ∧
      ∀ z ∈ ball y₀ r, fderiv ℝ f z = g z (X z) := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hg.isOpen y₀ hy
  set η : E → E →L[ℝ] ℝ := fun z => g z (X z)
  have hη : ContDiffOn ℝ ∞ η U := hg.contDiffOn.clm_apply hX
  obtain ⟨f, hf⟩ := (convex_ball y₀ r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    ((hη.mono hrU).differentiableOn (by simp)) fun z hz u v => by
      have hzU := hrU hz
      have hd : HasFDerivAt η _ z := (((hg.contDiffAt hzU).differentiableAt (by simp)).hasFDerivAt).clm_apply
        ((hX.contDiffAt (hg.isOpen.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
      have key : ∀ a b, fderiv ℝ η z a b = g z (X z) (christoffel g z a b) := fun a b => by
        rw [hd.fderiv]
        simp only [add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, eq_neg_of_add_eq_zero_left (hpar z hzU a),
          fderiv_eq_christoffel hg.symm (hg.isInvertible hzU), map_neg, neg_apply]
        ring
      rw [key, key, christoffel_comm hg.symm]
  refine ⟨r, hr, hrU, f, ?_, fun z hz => (hf z hz).fderiv⟩
  exact (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).2
    ⟨fun z hz => (hf z hz).differentiableAt.differentiableWithinAt,
      (hη.mono hrU).congr fun z hz => (hf z hz).fderiv⟩

/-- **Flow coordinates.**  A function that grows at unit rate along a field has near every point
coordinates in which the field is the last unit vector and the function is the last coordinate. -/
theorem exists_flow_coordinates (hU : IsOpen U) (hy : y₀ ∈ U) (hX : ContDiffOn ℝ ∞ X U)
    (hf : ContDiffOn ℝ ∞ f U) (hXf : ∀ z ∈ U, fderiv ℝ f z (X z) = 1)
    (hn : finrank ℝ E = n + 1) :
    ∃ r > 0, ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) E,
      e.source = ball 0 r ×ˢ Ioo (-r) r ∧ e 0 = y₀ ∧ e.target ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ p ∈ e.source, (fderiv ℝ e p).IsInvertible ∧ fderiv ℝ e p (0, 1) = X (e p) ∧
        f (e p) = f y₀ + p.2 := by
  -- a compactly supported field equal to `X` near the point
  obtain ⟨ε, hε, hεU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hy)
  let b : ContDiffBump y₀ := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
  have hX' : ContDiff ℝ ∞ fun z => b z • X z := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ closedBall y₀ ε
    · exact b.contDiff.contDiffAt.smul (hX.contDiffAt (hU.mem_nhds (hεU hz)))
    · refine (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have : b w = 0 := Function.notMem_support.1 fun h => hw (ball_subset_closedBall (b.support_eq ▸ h))
      rw [this, zero_smul]
  obtain ⟨Θ, hΘ, hΘ0, hΘd, -⟩ :=
    SmoothFlow.exists_contDiff_flow hX' b.hasCompactSupport.smul_right
  set V : Set E := ball y₀ (ε / 2) with hV
  have hVU : V ⊆ U := fun z hz => hεU (mem_closedBall.2 ((mem_ball.1 hz).le.trans (by linarith)))
  have hVX : ∀ z ∈ V, b z • X z = X z := fun z hz => by
    rw [b.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hΘ.continuous) ((0 : ℝ), y₀)
    (show Θ (0 : ℝ) y₀ ∈ V by rw [hΘ0]; exact mem_ball_self (half_pos hε))
  have hmem : ∀ {s z}, |s| < δ → z ∈ ball y₀ δ → Θ s z ∈ V := fun {s z} hs hz => by
    refine @hδV (s, z) (Metric.mem_ball.2 ?_)
    rw [Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]
    exact ⟨hs, hz⟩
  -- `f` grows at unit rate along the flow
  have hgrow : ∀ {s z}, |s| < δ → z ∈ ball y₀ δ → f (Θ s z) = f z + s := fun {s z} hs hz => by
    have hd : ∀ t ∈ Ioo (-δ) δ, HasDerivAt (fun t => f (Θ t z) - t) 0 t := fun t ht => by
      have hV' := hmem (abs_lt.2 ht) hz
      have := ((hf.contDiffAt (hU.mem_nhds (hVU hV'))).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt t (hΘd t z)
      rw [hVX _ hV', hXf _ (hVU hV')] at this
      exact (this.sub (hasDerivAt_id t)).congr_deriv (sub_self 1)
    have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t ht).deriv) (abs_lt.1 hs) (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨neg_lt_zero.2 hδ, hδ⟩)
    simp only [hΘ0, sub_zero] at this
    linarith
  -- the hyperplane at the point
  set X₀ : E := X y₀ with hX₀
  set ℓ : E →L[ℝ] ℝ := fderiv ℝ f y₀
  have hℓ : ℓ X₀ = 1 := hXf y₀ hy
  have hℓ0 : (ℓ : E →ₗ[ℝ] ℝ) ≠ 0 := fun h => by
    have := LinearMap.congr_fun h X₀
    simp [hℓ] at this
  have hker : finrank ℝ (LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ)) = n := by
    have := Module.Dual.finrank_ker_add_one_of_ne_zero (K := ℝ) hℓ0
    omega
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] LinearMap.ker (ℓ : E →ₗ[ℝ] ℝ) :=
    LinearEquiv.ofFinrankEq _ _ ((finrank_euclideanSpace_fin (𝕜 := ℝ)).trans hker.symm)
  let ι : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    LinearMap.toContinuousLinearMap ((Submodule.subtype _).comp L.toLinearMap)
  have hιℓ : ∀ a, ℓ (ι a) = 0 := fun a => LinearMap.mem_ker.1 (L a).2
  have hιinj : Function.Injective ι := fun a c h => L.injective (Subtype.ext h)
  -- the coordinates
  set Φ : EuclideanSpace ℝ (Fin n) × ℝ → E :=
    fun p => Θ (p.2 - (f (y₀ + ι p.1) - f y₀)) (y₀ + ι p.1) with hΦ
  set O₁ : Set (EuclideanSpace ℝ (Fin n) × ℝ) := (fun p => y₀ + ι p.1) ⁻¹' (ball y₀ δ ∩ U)
  have hc₁ : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin n) × ℝ => y₀ + ι p.1 :=
    contDiff_const.add (ι.contDiff.comp contDiff_fst)
  have hO₁ : IsOpen O₁ := (isOpen_ball.inter hU).preimage hc₁.continuous
  have hτ : ContDiffOn ℝ ∞ (fun p => p.2 - (f (y₀ + ι p.1) - f y₀)) O₁ :=
    contDiff_snd.contDiffOn.sub ((hf.comp hc₁.contDiffOn fun p hp => hp.2).sub contDiffOn_const)
  set O := O₁ ∩ (fun p => p.2 - (f (y₀ + ι p.1) - f y₀)) ⁻¹' ball (0 : ℝ) δ
  have hO : IsOpen O := hτ.continuousOn.isOpen_inter_preimage hO₁ isOpen_ball
  have hΦO : ∀ p ∈ O, Φ p ∈ V ∧ f (Φ p) = f y₀ + p.2 := fun p hp => by
    have hs : |p.2 - (f (y₀ + ι p.1) - f y₀)| < δ := by simpa using hp.2
    refine ⟨hmem hs hp.1.1, ?_⟩
    rw [hΦ, hgrow hs hp.1.1]
    ring
  have hΦs : ContDiffOn ℝ ∞ Φ O := hΘ.comp_contDiffOn
    ((hτ.mono inter_subset_left).prodMk hc₁.contDiffOn)
  have h0 : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ O := by
    refine ⟨?_, ?_⟩ <;> simp [O₁, hy, hδ]
  have hΦ0 : Φ 0 = y₀ := by simp [hΦ, hΘ0]
  have hsnd : ∀ p ∈ O, fderiv ℝ Φ p (0, 1) = X (Φ p) := fun p hp => by
    have h1 := ((hΦs.contDiffAt (hO.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)) rfl
    have h2 : HasDerivAt (fun s => Φ (p.1, s))
        (b (Φ p) • X (Φ p)) p.2 :=
      (hΘd (p.2 - (f (y₀ + ι p.1) - f y₀)) (y₀ + ι p.1)).comp_sub_const p.2 _
    exact (h1.unique h2).trans (hVX _ (hΦO p hp).1)
  have hfst : ∀ a, fderiv ℝ Φ 0 (a, 0) = ι a := fun a => by
    have hL := (hΘ.differentiable (by simp) ((0 : ℝ), y₀)).hasFDerivAt
    set L := fderiv ℝ (fun p : ℝ × E => Θ p.1 p.2) (0, y₀)
    have hL1 : ∀ v, L (0, v) = v := fun v => by
      have h1 := hL.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) y₀)
      have h2 : HasFDerivAt ((fun p : ℝ × E => Θ p.1 p.2) ∘ fun z => ((0 : ℝ), z))
          (ContinuousLinearMap.id ℝ E) y₀ :=
        (hasFDerivAt_id y₀).congr_of_eventuallyEq (Eventually.of_forall fun z => hΘ0 z)
      simpa using congrArg (fun L : E →L[ℝ] E => L v) (h1.unique h2)
    have hfd : HasFDerivAt f ℓ y₀ := ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt
    have hi : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => y₀ + ι p.1)
        (ι.comp (ContinuousLinearMap.fst ℝ _ ℝ)) 0 :=
      (ι.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).hasFDerivAt.const_add y₀
    have h3 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × ℝ => p.2 - (f (y₀ + ι p.1) - f y₀))
        (ContinuousLinearMap.snd ℝ _ ℝ - ℓ.comp (ι.comp (ContinuousLinearMap.fst ℝ _ ℝ))) 0 :=
      hasFDerivAt_snd.sub
        ((HasFDerivAt.comp 0 (g := f) (by simpa using hfd) hi).sub_const _)
    have h4 : HasFDerivAt Φ _ 0 :=
      HasFDerivAt.comp 0 (g := fun p : ℝ × E => Θ p.1 p.2) (g' := L) (by simpa using hL)
        (h3.prodMk hi)
    rw [h4.fderiv]
    simp [hιℓ, hL1]
  have hinj : Function.Injective (fderiv ℝ Φ 0) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hsum : fderiv ℝ Φ 0 p = ι p.1 + p.2 • X₀ := by
      conv_lhs => rw [show p = (p.1, 0) + p.2 • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) by simp]
      rw [map_add, map_smul, hfst, hsnd 0 h0, hΦ0]
    rw [hsum] at hp
    have h2 : p.2 = 0 := by simpa [hιℓ, hℓ] using congrArg ℓ hp
    rw [h2, zero_smul, add_zero] at hp
    exact Prod.ext (hιinj (by simpa using hp)) h2
  let A : (EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] E := (LinearEquiv.ofInjectiveOfFinrankEq _ hinj
    (by rw [finrank_prod, finrank_euclideanSpace_fin, finrank_self, hn])).toContinuousLinearEquiv
  have hA : HasFDerivAt Φ (A : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] E) 0 :=
    ((hΦs.contDiffAt (hO.mem_nhds h0)).differentiableAt (by simp)).hasFDerivAt
  have hΦat : ContDiffAt ℝ ∞ Φ 0 := hΦs.contDiffAt (hO.mem_nhds h0)
  set e₀ := hΦat.toOpenPartialHomeomorph Φ hA (by simp)
  have hO' : IsOpen (O ∩ fderiv ℝ Φ ⁻¹'
      range ((↑) : ((EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] E) → _)) :=
    (hΦs.fderiv_of_isOpen hO (m := ∞) (by simp)).continuousOn.isOpen_inter_preimage hO
      ContinuousLinearEquiv.isOpen
  have h0' : (0 : EuclideanSpace ℝ (Fin n) × ℝ) ∈ e₀.source ∩ (O ∩ fderiv ℝ Φ ⁻¹'
      range ((↑) : ((EuclideanSpace ℝ (Fin n) × ℝ) ≃L[ℝ] E) → _)) :=
    ⟨hΦat.mem_toOpenPartialHomeomorph_source hA _, h0, A, hA.fderiv.symm⟩
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 (e₀.open_source.inter hO') 0 h0'
  set P : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball 0 r ×ˢ Ioo (-r) r
  have hP : P = ball 0 r := by
    rw [show (0 : EuclideanSpace ℝ (Fin n) × ℝ) = (0, 0) from rfl, ← ball_prod_same]
    simp [P, Real.ball_eq_Ioo]
  rw [← hP] at hrS
  set e := e₀.restrOpen P (hP ▸ isOpen_ball)
  have hsrc : e.source = P := by
    rw [OpenPartialHomeomorph.restrOpen_source, inter_eq_right]
    exact fun p hp => (hrS hp).1
  refine ⟨r, hr, e, hsrc, hΦ0, fun q hq => ?_, ?_, fun q hq => ?_, fun p hp => ?_⟩
  · have hp := hrS (hsrc ▸ e.map_target hq)
    have : Φ (e.symm q) ∈ V := (hΦO _ hp.2.1).1
    rw [show Φ (e.symm q) = q from e.right_inv hq] at this
    exact hVU this
  · rw [hsrc]
    exact hΦs.mono fun p hp => (hrS hp).2.1
  · have hp := hrS (hsrc ▸ e.map_target hq)
    obtain ⟨B, hB⟩ := hp.2.2
    have hd := ((hΦs.contDiffAt (hO.mem_nhds hp.2.1)).differentiableAt (by simp)).hasFDerivAt
    rw [← hB] at hd
    exact (e.contDiffAt_symm hq hd (hΦs.contDiffAt (hO.mem_nhds hp.2.1))).contDiffWithinAt
  · have hp' := hrS (hsrc ▸ hp)
    exact ⟨hp'.2.2, hsnd p hp'.2.1, (hΦO p hp'.2.1).2⟩

variable (g) in
/-- The forms that `g` induces on the levels of the last coordinate at the height zero. -/
noncomputable def levelMetric (e : EuclideanSpace ℝ (Fin n) × ℝ → E) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (g (e (z, 0))).bilinearComp
    ((fderiv ℝ e (z, 0)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))
    ((fderiv ℝ e (z, 0)).comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ))

variable {r : ℝ} {e : EuclideanSpace ℝ (Fin n) × ℝ → E}

omit [FiniteDimensional ℝ E] in
/-- On the slice at height zero of an immersion into `U` it is a metric. -/
theorem IsMetricOn.isMetricOn_levelMetric (hg : IsMetricOn g U) (hr : 0 < r)
    (hmem : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, e p ∈ U)
    (he : ContDiffOn ℝ ∞ e (ball 0 r ×ˢ Ioo (-r) r))
    (hinj : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, Function.Injective (fderiv ℝ e p)) :
    IsMetricOn (levelMetric g e) (ball 0 r) := by
  have hzP : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r,
      ((z, (0 : ℝ)) : _ × ℝ) ∈ ball 0 r ×ˢ Ioo (-r) r :=
    fun z hz => ⟨hz, neg_lt_zero.2 hr, hr⟩
  refine ⟨isOpen_ball, ?_, fun z u v => hg.symm _ _ _, fun z hz u hu => ?_⟩
  · have hline : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => (z, (0 : ℝ))) (ball 0 r) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have hA : ContDiffOn ℝ ∞ (fun z => (fderiv ℝ e (z, 0)).comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)) (ball 0 r) :=
      (((he.fderiv_of_isOpen (isOpen_ball.prod isOpen_Ioo) (m := ∞) (by simp)).comp hline
        hzP).clm_comp contDiffOn_const)
    refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
    exact ((hg.contDiffOn.comp (he.comp hline hzP) fun z hz => hmem _ (hzP z hz)).clm_apply
      (hA.clm_apply contDiffOn_const)).clm_apply (hA.clm_apply contDiffOn_const)
  · refine hg.pos _ (hmem _ (hzP z hz)) _ fun h0 => hu ?_
    simpa using hinj _ (hzP z hz) (h0.trans (map_zero (fderiv ℝ e (z, 0))).symm)

/-- **The product form.**  In coordinates in which `f` is the last coordinate up to a constant and
`X` is the last unit vector, a metric for which `X` is parallel and dual to `df` is `h + ds²`, with
`h` the level metric. -/
theorem IsMetricOn.product_of_parallel (hg : IsMetricOn g U) (hr : 0 < r)
    (hmem : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, e p ∈ U)
    (he : ContDiffOn ℝ ∞ e (ball 0 r ×ˢ Ioo (-r) r))
    (hX : ContDiffOn ℝ ∞ X U)
    (hpar : ∀ z ∈ U, ∀ u, fderiv ℝ X z u + christoffel g z u (X z) = 0)
    (hdf : ∀ z ∈ U, HasFDerivAt f (g z (X z)) z)
    (hflow : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, fderiv ℝ e p (0, 1) = X (e p)) {c : ℝ}
    (hlevel : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, f (e p) = c + p.2)
    {p : EuclideanSpace ℝ (Fin n) × ℝ} (hp : p ∈ ball 0 r ×ˢ Ioo (-r) r)
    (a b : EuclideanSpace ℝ (Fin n)) (σ τ : ℝ) :
    g (e p) (fderiv ℝ e p (a, σ)) (fderiv ℝ e p (b, τ)) =
      levelMetric g e p.1 a b + σ * τ := by
  set P : Set (EuclideanSpace ℝ (Fin n) × ℝ) := ball 0 r ×ˢ Ioo (-r) r
  have hP : IsOpen P := isOpen_ball.prod isOpen_Ioo
  have hed : ∀ p ∈ P, HasFDerivAt e (fderiv ℝ e p) p := fun p hp =>
    ((he.contDiffAt (hP.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  -- the field is orthogonal to the levels
  have horth : ∀ p ∈ P, ∀ v, g (e p) (X (e p)) (fderiv ℝ e p v) = v.2 := fun p hp v => by
    have h1 := (hdf _ (hmem p hp)).comp p (hed p hp)
    have h2 : HasFDerivAt (f ∘ e) (ContinuousLinearMap.snd ℝ _ ℝ) p :=
      (hasFDerivAt_snd.const_add c).congr_of_eventuallyEq
        (eventually_of_mem (hP.mem_nhds hp) hlevel)
    simpa using congrArg (fun L : _ →L[ℝ] ℝ => L v) (h1.unique h2)
  -- the metric on the levels does not depend on the last coordinate
  set F : ℝ → ℝ := fun s =>
    g (e (p.1, s)) (fderiv ℝ e (p.1, s) (a, 0)) (fderiv ℝ e (p.1, s) (b, 0))
  have hF : ∀ s ∈ Ioo (-r) r, HasDerivAt F 0 s := fun s hs => by
    set q : EuclideanSpace ℝ (Fin n) × ℝ := (p.1, s) with hq
    have hqP : q ∈ P := ⟨hp.1, hs⟩
    have hzU := hmem q hqP
    have hl : HasDerivAt (fun s : ℝ => (p.1, s)) ((0, 1) : EuclideanSpace ℝ (Fin n) × ℝ) s :=
      (hasDerivAt_const s p.1).prodMk (hasDerivAt_id s)
    have hD : HasFDerivAt (fderiv ℝ e) (fderiv ℝ (fderiv ℝ e) q) q :=
      (((he.contDiffAt (hP.mem_nhds hqP)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt
    -- the mixed second derivatives
    have hmix : ∀ v, fderiv ℝ (fderiv ℝ e) q (0, 1) v =
        -christoffel g (e q) (fderiv ℝ e q v) (X (e q)) := fun v => by
      rw [((he.contDiffAt (hP.mem_nhds hqP)).isSymmSndFDerivAt
        (by simpa using WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq]
      have h1 := hD.clm_apply (hasFDerivAt_const ((0, 1) : EuclideanSpace ℝ (Fin n) × ℝ) q)
      have h2 : HasFDerivAt (fun x => fderiv ℝ e x (0, 1))
          ((fderiv ℝ X (e q)).comp (fderiv ℝ e q)) q :=
        (((hX.contDiffAt (hg.isOpen.mem_nhds hzU)).differentiableAt
          (by simp)).hasFDerivAt.comp q (hed q hqP)).congr_of_eventuallyEq
            (eventually_of_mem (hP.mem_nhds hqP) hflow)
      have := congrArg (fun L : _ →L[ℝ] E => L v) (h1.unique h2)
      simpa [eq_neg_of_add_eq_zero_left (hpar _ hzU _)] using this
    have hgd : HasDerivAt (fun t => g (e (p.1, t))) (fderiv ℝ g (e q) (X (e q))) s := by
      have := (((hg.contDiffAt hzU).differentiableAt (by simp)).hasFDerivAt.comp q
        (hed q hqP)).comp_hasDerivAt s hl
      rwa [ContinuousLinearMap.comp_apply, hflow q hqP] at this
    have hv : ∀ v, HasDerivAt (fun t => fderiv ℝ e (p.1, t) v)
        (-christoffel g (e q) (fderiv ℝ e q v) (X (e q))) s := fun v => by
      have := (hD.clm_apply (hasFDerivAt_const v q)).comp_hasDerivAt s hl
      simp only [add_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
        zero_apply, map_zero, zero_add, hmix] at this
      exact this
    refine ((hgd.clm_apply (hv (a, 0))).clm_apply (hv (b, 0))).congr_deriv ?_
    simp only [add_apply, ← hq, map_neg, neg_apply,
      fderiv_eq_christoffel hg.symm (hg.isInvertible hzU), christoffel_comm hg.symm _ (X (e q))]
    ring
  have hconst : F p.2 = F 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv) hp.2 ⟨neg_lt_zero.2 hr, hr⟩
  have hsplit : ∀ (v : EuclideanSpace ℝ (Fin n)) (μ : ℝ),
      fderiv ℝ e p (v, μ) = fderiv ℝ e p (v, 0) + μ • X (e p) := fun v μ => by
    rw [← hflow p hp, ← map_smul, ← map_add]
    simp
  have hXX : g (e p) (X (e p)) (X (e p)) = 1 := by
    simpa [hflow p hp] using horth p hp (0, 1)
  rw [hsplit a σ, hsplit b τ]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hXX,
    horth p hp (b, 0), hg.symm (e p) (fderiv ℝ e p (a, 0)) (X (e p)), horth p hp (a, 0)]
  rw [show g (e p) (fderiv ℝ e p (a, 0)) (fderiv ℝ e p (b, 0)) =
    levelMetric g e p.1 a b from hconst]
  ring

/-- **The local splitting.**  Near each point a parallel unit field gives coordinates `(z, s)` in
which it is `∂ₛ` and the metric is `h(z) + ds²`. -/
theorem IsMetricOn.exists_product_coordinates (hg : IsMetricOn g U) (hy : y₀ ∈ U)
    (hX : ContDiffOn ℝ ∞ X U)
    (hpar : ∀ z ∈ U, ∀ u, fderiv ℝ X z u + christoffel g z u (X z) = 0)
    (hunit : ∀ z ∈ U, g z (X z) (X z) = 1) (hn : finrank ℝ E = n + 1) :
    ∃ r > 0, ∃ (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n) × ℝ) E)
      (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
      e.source = ball 0 r ×ˢ Ioo (-r) r ∧ e 0 = y₀ ∧ e.target ⊆ U ∧
      ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧ IsMetricOn h (ball 0 r) ∧
      ∀ p ∈ e.source, fderiv ℝ e p (0, 1) = X (e p) ∧ ∀ a b σ τ,
        g (e p) (fderiv ℝ e p (a, σ)) (fderiv ℝ e p (b, τ)) = h p.1 a b + σ * τ := by
  obtain ⟨ρ, hρ, hρU, f, hf, hdf⟩ := hg.exists_potential_of_parallel hX hpar hy
  have hg' : IsMetricOn g (ball y₀ ρ) :=
    ⟨isOpen_ball, hg.contDiffOn.mono hρU, hg.symm, fun z hz => hg.pos z (hρU hz)⟩
  obtain ⟨r, hr, e, hsrc, he0, htgt, hes, hesymm, hp⟩ := exists_flow_coordinates isOpen_ball
    (mem_ball_self hρ) (hX.mono hρU) hf (fun z hz => by rw [hdf z hz, hunit z (hρU hz)]) hn
  rw [hsrc] at hes hp
  have hmem : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, e p ∈ ball y₀ ρ := fun p h' =>
    htgt (e.map_source (hsrc ▸ h'))
  refine ⟨r, hr, e, levelMetric g e, hsrc, he0, htgt.trans hρU, hsrc ▸ hes, hesymm,
    hg'.isMetricOn_levelMetric hr hmem hes fun p h' => (hp p h').1.injective,
    fun p h' => ⟨(hp p (hsrc ▸ h')).2.1, fun a b σ τ => ?_⟩⟩
  exact hg'.product_of_parallel hr hmem hes (hX.mono hρU) (fun z hz => hpar z (hρU hz))
    (fun z hz => hdf z hz ▸ ((hf.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt) (fun p h' => (hp p h').2.1) (fun p h' => (hp p h').2.2)
    (hsrc ▸ h') a b σ τ

end Riemannian

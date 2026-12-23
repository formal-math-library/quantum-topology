/-
Limits of transports and variations along converging curves.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear

/-!
# Limits along converging curves

If curves converge point by point in an embedding of a closed manifold together with their
derivatives, with bounded derivatives, the transports of a connection and their variations
converge: the velocities read in the frame do so, as the differential of the embedding is bounded
below on the frame, and the transports differ by at most the integral of the difference of the
coefficients.

## Main results

* `FarTopology.InstantonClosed.tendsto_curveTransport`: the transports and variations converge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  [CompactSpace M] {N : ℕ} {ι : M → EuclideanSpace ℝ (Fin N)}

/-- The differential of `ι` on the vector with the coefficients `v` in the frame at `x`. -/
def frameImage (ι : M → EuclideanSpace ℝ (Fin N)) (x : M) (v : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  ∑ a, v a • Manifold.frameDeriv e.toFun a ι x

omit [CompactSpace M] in
/-- The differential depends continuously on the point and the vector. -/
theorem continuous_frameImage (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) :
    Continuous fun p : M × (Fin 3 → ℝ) => frameImage e ι p.1 p.2 :=
  continuous_finsetSum _ fun a _ => ((continuous_apply a).comp continuous_snd).smul
    ((Manifold.contMDiff_frameDeriv
      (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a) hι).continuous.comp
        continuous_fst)

/-- The differential of an immersion is bounded below on the frame. -/
theorem exists_norm_le_frameImage (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 N) ι y)) :
    ∃ K, 0 ≤ K ∧ ∀ x v, ‖v‖ ≤ K * ‖frameImage e ι x v‖ := by
  have hinj : ∀ x v, frameImage e ι x v = 0 → v = 0 := fun x v h => by
    have h1 : mfderiv (𝓡 3) (𝓡 N) ι x (∑ a, v a • e.toFun a x) = 0 := by
      rw [map_sum]
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h
      exact (mfderiv (𝓡 3) (𝓡 N) ι x).map_smul (v a) (e.toFun a x)
    have h2 := (injective_iff_map_eq_zero _).1 (hd x) _ h1
    funext a
    rw [← coeff_sum_frame e x v a, h2, map_zero, Pi.zero_apply]
  set S : Set (M × (Fin 3 → ℝ)) := univ ×ˢ Metric.sphere 0 1
  have hS : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · refine ⟨0, le_rfl, fun x v => ?_⟩
    have hv : v = 0 := by
      by_contra hv
      have : ((x, ‖v‖⁻¹ • v) : M × (Fin 3 → ℝ)) ∈ S := ⟨mem_univ _, by
        simp [norm_smul, norm_ne_zero_iff.2 hv]⟩
      rw [hS0] at this
      exact this
    simp [hv]
  obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne
    (continuous_frameImage e hι).norm.continuousOn
  have hp0 : 0 < ‖frameImage e ι p.1 p.2‖ := norm_pos_iff.2 fun h => by
    have h1 : ‖p.2‖ = 1 := mem_sphere_zero_iff_norm.1 hp.2
    rw [hinj _ _ h, norm_zero] at h1
    exact one_ne_zero h1.symm
  refine ⟨‖frameImage e ι p.1 p.2‖⁻¹, inv_nonneg.2 hp0.le, fun x v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [frameImage]
  have hv0 := norm_pos_iff.2 hv
  have h := hmin (show ((x, ‖v‖⁻¹ • v) : M × (Fin 3 → ℝ)) ∈ S from
    ⟨mem_univ _, by simp [norm_smul, hv0.ne']⟩)
  have hlin : frameImage e ι x (‖v‖⁻¹ • v) = ‖v‖⁻¹ • frameImage e ι x v := by
    simp [frameImage, Finset.smul_sum, smul_smul]
  simp only [mem_ofPred_eq, hlin, norm_smul, norm_inv, norm_norm] at h
  rw [inv_mul_eq_div, le_div_iff₀ hp0]
  rwa [inv_mul_eq_div, le_div_iff₀ hv0, mul_comm] at h

omit [CompactSpace M] in
/-- The velocity in the embedding is the differential on the speeds. -/
theorem hasDerivAt_comp_frameImage (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) {c : ℝ → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c) (τ : ℝ) :
    HasDerivAt (fun r => ι (c r)) (frameImage e ι (c τ) (frameSpeed e c τ 1)) τ := by
  have hd : DifferentiableAt ℝ (fun r => ι (c r)) τ :=
    ((contMDiff_iff_contDiff.1 (hι.comp hc)).differentiable (by simp)) τ
  refine hd.hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv]
  exact Manifold.fderiv_comp_eq_sum_coeff e.isFrame ((hc τ).mdifferentiableAt (by simp))
    ((hι (c τ)).mdifferentiableAt (by simp)) 1

omit [CompactSpace M] in
/-- Two transports, of two connections along two curves, differ by at most the integral of the
difference of the coefficients. -/
theorem norm_curveTransport_sub_le {c c' : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    (hc' : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c') {A A' : Form M} (hA : IsConnection A)
    (hA' : IsConnection A') {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ‖curveTransport e A' c' τ - curveTransport e A c τ‖ ≤
      ∫ σ in (0 : ℝ)..τ, ‖alongCurve e A' c' σ - alongCurve e A c σ‖ := by
  set T := curveTransport e A c
  set T' := curveTransport e A' c'
  set a := alongCurve e A c
  set a' := alongCurve e A' c'
  obtain ⟨S, hS⟩ : ∃ S : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, S q = star q :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := star, map_add' := star_add, map_smul' := fun c q => by simp }, fun _ => rfl⟩
  set g : ℝ → ℍ[ℝ] := fun σ => star (T σ) * (a σ - a' σ) * T' σ
  have hg : Continuous g := (((continuous_curveTransport e hc hA).star).mul
    ((contDiff_alongCurve e hc hA).continuous.sub (contDiff_alongCurve e hc' hA').continuous)).mul
      (continuous_curveTransport e hc' hA')
  have hd : ∀ σ, HasDerivAt (fun r => star (T r) * T' r) (g σ) σ := fun σ => by
    have h := (S.hasFDerivAt.comp_hasDerivAt σ (hasDerivAt_curveTransport e hc hA σ)).fun_mul
      (hasDerivAt_curveTransport e hc' hA' σ)
    simp only [Function.comp_def, hS] at h
    refine h.congr_deriv ?_
    rw [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (re_alongCurve e hA c σ), neg_neg]
    simp only [g, a, a', T, T']
    noncomm_ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun σ _ => hd σ)
    (hg.intervalIntegrable 0 τ)
  simp only [T, T', curveTransport_zero e hc hA, curveTransport_zero e hc' hA', star_one,
    one_mul] at h
  have hrew : ‖T' τ - T τ‖ = ‖∫ σ in (0 : ℝ)..τ, g σ‖ := by
    rw [h, ← one_mul ‖star (curveTransport e A c τ) * curveTransport e A' c' τ - 1‖,
      ← norm_curveTransport e hc hA τ, ← norm_mul, mul_sub, ← mul_assoc,
      (star_mul_curveTransport e hc hA τ).2, one_mul, mul_one]
  rw [hrew]
  refine (intervalIntegral.norm_integral_le_integral_norm hτ).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr fun σ _ => ?_
  simp only [g, norm_mul, norm_star, T, T', norm_curveTransport e hc hA,
    norm_curveTransport e hc' hA', one_mul, mul_one, a, a', norm_sub_rev]

variable {A b : Form M} {c : ℝ → M} {cn : ℕ → ℝ → M}

/-- **The transports and variations converge.** -/
theorem tendsto_curveTransport (hι : ContMDiff (𝓡 3) (𝓡 N) ∞ ι) (hinj : Function.Injective ι)
    (hd : ∀ y, Function.Injective (mfderiv (𝓡 3) (𝓡 N) ι y)) (hA : IsConnection A)
    (hb : IsConnection b) (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ c)
    (hcn : ∀ n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (cn n)) {L : ℝ} (hL : 0 ≤ L)
    (hx : ∀ τ ∈ Icc 0 L, Tendsto (fun n => ι (cn n τ)) atTop (𝓝 (ι (c τ))))
    (hv : ∀ τ ∈ Icc 0 L, Tendsto (fun n => deriv (fun r => ι (cn n r)) τ) atTop
      (𝓝 (deriv (fun r => ι (c r)) τ)))
    {C : ℝ} (hC : ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 L, ‖deriv (fun r => ι (cn n r)) τ‖ ≤ C) :
    Tendsto (fun n => (curveTransport e A (cn n) L, curveVariation e A b (cn n) L)) atTop
      (𝓝 (curveTransport e A c L, curveVariation e A b c L)) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_frameImage e hι hd
  have hderiv : ∀ (γ : ℝ → M), ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ → ∀ τ,
      deriv (fun r => ι (γ r)) τ = frameImage e ι (γ τ) (frameSpeed e γ τ 1) := fun γ hγ τ =>
    (hasDerivAt_comp_frameImage e hι hγ τ).deriv
  have hpt : ∀ τ ∈ Icc 0 L, Tendsto (fun n => cn n τ) atTop (𝓝 (c τ)) := fun τ hτ =>
    (hι.continuous.isClosedEmbedding hinj).isInducing.tendsto_nhds_iff.2 (hx τ hτ)
  have hspeed : ∀ τ ∈ Icc 0 L,
      Tendsto (fun n => frameSpeed e (cn n) τ 1) atTop (𝓝 (frameSpeed e c τ 1)) := fun τ hτ => by
    set v := frameSpeed e c τ 1
    have hJc : Continuous fun x : M => frameImage e ι x v :=
      (continuous_frameImage e hι).comp (continuous_id.prodMk continuous_const)
    have hJ : Tendsto (fun n => frameImage e ι (cn n τ) v) atTop
        (𝓝 (frameImage e ι (c τ) v)) :=
      (hJc.tendsto (c τ)).comp (hpt τ hτ)
    have hdiff : Tendsto
        (fun n => deriv (fun r => ι (cn n r)) τ - frameImage e ι (cn n τ) v) atTop (𝓝 0) := by
      simpa [hderiv c hc τ, v] using (hv τ hτ).sub hJ
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => ?_) (by simpa using hdiff.norm.const_mul K))
    refine (hK (cn n τ) _).trans (le_of_eq ?_)
    rw [hderiv _ (hcn n) τ]
    simp [frameImage, sub_smul, Finset.sum_sub_distrib]
  have hform : ∀ F : Form M, IsConnection F → (∀ τ ∈ Icc 0 L,
      Tendsto (fun n => alongCurve e F (cn n) τ) atTop (𝓝 (alongCurve e F c τ))) ∧
        ∃ B, ∀ᶠ n in atTop, ∀ τ ∈ Icc 0 L, ‖alongCurve e F (cn n) τ‖ ≤ B := by
    intro F hF
    refine ⟨fun τ hτ => ?_, ?_⟩
    · simp only [alongCurve_eq_frameSpeed]
      exact tendsto_finsetSum _ fun a _ => ((tendsto_pi_nhds.1 (hspeed τ hτ)) a).smul
        (((hF a).1.continuous.tendsto _).comp (hpt τ hτ))
    · obtain ⟨R, -, hR⟩ := hF.exists_norm_le
      refine ⟨∑ _a : Fin 3, K * C * R, ?_⟩
      filter_upwards [hC] with n hn τ hτ
      rw [alongCurve_eq_frameSpeed]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
      rw [norm_smul]
      have h1 : ‖frameSpeed e (cn n) τ 1 a‖ ≤ K * C :=
        ((norm_le_pi_norm (frameSpeed e (cn n) τ 1) a).trans (hK (cn n τ) _)).trans
          (mul_le_mul_of_nonneg_left (by rw [← hderiv _ (hcn n) τ]; exact hn τ hτ) hK0)
      exact mul_le_mul h1 (hR a _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  obtain ⟨hAt, BA, hBA⟩ := hform A hA
  obtain ⟨hbt, Bb, hBb⟩ := hform b hb
  have hsub : ∀ {τ : ℝ}, τ ∈ Icc 0 L → ∀ σ ∈ uIoc 0 τ, σ ∈ Icc 0 L := fun {τ} hτ σ hσ => by
    rw [uIoc_of_le hτ.1] at hσ
    exact ⟨hσ.1.le, hσ.2.trans hτ.2⟩
  have hT : ∀ τ ∈ Icc 0 L,
      Tendsto (fun n => curveTransport e A (cn n) τ) atTop (𝓝 (curveTransport e A c τ)) := by
    intro τ hτ
    have h0 : Tendsto (fun n => ∫ σ in (0 : ℝ)..τ,
        ‖alongCurve e A (cn n) σ - alongCurve e A c σ‖) atTop (𝓝 (∫ _σ in (0 : ℝ)..τ, (0 : ℝ))) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun σ => BA + ‖alongCurve e A c σ‖)
        (Eventually.of_forall fun n => ((contDiff_alongCurve e (hcn n) hA).continuous.sub
          (contDiff_alongCurve e hc hA).continuous).norm.aestronglyMeasurable)
        (by
          filter_upwards [hBA] with n hn
          refine ae_of_all _ fun σ hσ => ?_
          rw [norm_norm]
          exact (norm_sub_le _ _).trans (add_le_add_left (hn σ (hsub hτ σ hσ)) _))
        ((continuous_const.add (contDiff_alongCurve e hc hA).continuous.norm).intervalIntegrable
          _ _)
        (ae_of_all _ fun σ hσ => by
          simpa using ((hAt σ (hsub hτ σ hσ)).sub_const (alongCurve e A c σ)).norm)
    rw [intervalIntegral.integral_zero] at h0
    exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => norm_curveTransport_sub_le e hc (hcn n) hA hA hτ.1) h0)
  refine (hT L ⟨hL, le_rfl⟩).prodMk_nhds ?_
  simp only [curveVariation]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => Bb)
    (Eventually.of_forall fun n =>
      (continuous_variationIntegrand e (hcn n) hA hb).aestronglyMeasurable) ?_
    intervalIntegrable_const (ae_of_all _ fun σ hσ => ?_)
  · filter_upwards [hBb] with n hn
    refine ae_of_all _ fun σ hσ => ?_
    simp only [norm_mul, norm_star, norm_curveTransport e (hcn n) hA, one_mul, mul_one]
    exact hn σ (hsub ⟨hL, le_rfl⟩ σ hσ)
  · exact (((hT σ (hsub ⟨hL, le_rfl⟩ σ hσ)).star).mul (hbt σ (hsub ⟨hL, le_rfl⟩ σ hσ))).mul
      (hT σ (hsub ⟨hL, le_rfl⟩ σ hσ))

end FarTopology.InstantonClosed

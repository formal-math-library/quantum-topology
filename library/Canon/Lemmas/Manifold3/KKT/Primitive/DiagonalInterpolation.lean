/-
Interpolation between the two points of a pair near the diagonal.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Manifold3.KKT.Primitive.DiagonalStep
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Interpolation near the diagonal

A compact three-manifold is a smooth retract of an open subset of a Euclidean space.  For two
points whose images are close the retraction of the segment between the images interpolates
between them.  In a chart the interpolated point moves along the chord by a family of linear maps,
the mean differentials of the retraction after those of the embedding, injective near the
diagonal as they are the identity on it.

## Main results

* `Manifold3.KKT.exists_interpolation`: the interpolation.
-/

open Set Filter Metric Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

/-- The mean partial differential in the second variable turns increments into values of linear
maps. -/
theorem exists_partial_mean {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    [CompleteSpace C] {f : A × B → C} (hf : ContDiff ℝ ∞ f) :
    ∃ G : A × B → B →L[ℝ] C, ContDiff ℝ ∞ G ∧ (∀ a b, G (a, b) b = f (a, b) - f (a, 0)) ∧
      ∀ a, G (a, 0) = (fderiv ℝ f (a, 0)).comp (ContinuousLinearMap.inr ℝ A B) := by
  have hD : ContDiff ℝ ∞ fun q : A × B => (fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ A B) :=
    (hf.fderiv_right (by simp)).clm_comp contDiff_const
  let ψ : A × B → ℝ → B →L[ℝ] C := fun p s =>
    (fderiv ℝ f (p.1, s • p.2)).comp (ContinuousLinearMap.inr ℝ A B)
  have hψ : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    hD.comp (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd))
  refine ⟨fun p => ∫ s in (0 : ℝ)..1, ψ p s, contDiff_intervalIntegral_of_contDiff hψ,
    fun a b => ?_, fun a => by simp [ψ]⟩
  have hc : Continuous (ψ (a, b)) := hψ.continuous.comp (continuous_const.prodMk continuous_id)
  have hd : ∀ s : ℝ, HasDerivAt (fun s => f (a, s • b)) (ψ (a, b) s b) s := fun s => by
    have h2 : HasDerivAt (fun s : ℝ => (a, s • b)) ((0 : A), b) s :=
      HasDerivAt.prodMk (hasDerivAt_const s a)
        (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const b)
    exact ((hf.differentiable (by simp)) (a, s • b)).hasFDerivAt.comp_hasDerivAt s h2
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((hc.clm_apply continuous_const).intervalIntegrable 0 1)
  rw [one_smul, zero_smul] at h
  show (∫ s in (0 : ℝ)..1, ψ (a, b) s) b = _
  rw [← h]
  exact ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1) b

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M]

variable (M) in
/-- **Interpolation near the diagonal.** -/
theorem exists_interpolation :
    ∃ (N : Set (M × M)) (H : (M × M) × ℝ → M × M), IsOpen N ∧ (∀ x : M, (x, x) ∈ N) ∧
      (∀ p t, (H (p, t)).1 = p.1) ∧ (∀ p ∈ N, H (p, 1) = p) ∧
      (∀ p ∈ N, ∀ t : ℝ,
        ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞ H (p, t)) ∧
      ∀ x₀ : M, ∀ z₀ ∈ (extChartAt (𝓡 3) x₀).target, ∃ W L, z₀ ∈ W ∧
        IsInterpolationInChart H x₀ W L ∧ ∀ z ∈ W, ∀ w ∈ W,
          ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm w) ∈ N := by
  obtain ⟨n, ι, U, r, hι, hU, hr, hmem, hinv⟩ := exists_smooth_retraction (n := 3) (M := M)
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range hι.continuous).exists_cthickening_subset_open hU
    (range_subset_iff.2 hmem)
  have hnear : ∀ x v, ‖v‖ ≤ δ → ι x + v ∈ U := fun x v hv =>
    hδU (mem_cthickening_of_dist_le _ (ι x) δ _ (mem_range_self x) (by simpa using hv))
  set H : (M × M) × ℝ → M × M := fun q =>
    (q.1.1, r (ι q.1.1 + Real.smoothTransition q.2 • (ι q.1.2 - ι q.1.1))) with hH
  set N : Set (M × M) := {p | ‖ι p.2 - ι p.1‖ < δ} with hN
  have hlam : ∀ t : ℝ, |Real.smoothTransition t| ≤ 1 := fun t =>
    abs_le.2 ⟨by linarith [Real.smoothTransition.nonneg t], Real.smoothTransition.le_one t⟩
  have hseg : ∀ p ∈ N, ∀ t, ι p.1 + Real.smoothTransition t • (ι p.2 - ι p.1) ∈ U :=
    fun p hp t => hnear _ _ (by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hlam t)).trans (le_of_lt hp))
  refine ⟨N, H, ?_, fun x => by simpa [hN] using hδ, fun p t => rfl, fun p hp => ?_,
    fun p hp t => ?_, fun x₀ z₀ hz₀ => ?_⟩
  · exact isOpen_lt ((hι.continuous.comp continuous_snd).sub
      (hι.continuous.comp continuous_fst)).norm continuous_const
  · simp [hH, Real.smoothTransition.one, hinv]
  · have h1 : ContMDiffAt (((𝓡 3).prod (𝓡 3)).prod 𝓘(ℝ)) (𝓡 n) ∞
        (fun q : (M × M) × ℝ => ι q.1.1 + Real.smoothTransition q.2 • (ι q.1.2 - ι q.1.1))
        (p, t) :=
      ((hι.comp (contMDiff_fst.comp contMDiff_fst)).add
        (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.comp contMDiff_snd).smul
          ((hι.comp (contMDiff_snd.comp contMDiff_fst)).sub
            (hι.comp (contMDiff_fst.comp contMDiff_fst))))) (p, t)
    exact (contMDiff_fst.comp contMDiff_fst).contMDiffAt.prodMk
      ((hr.contMDiffAt (hU.mem_nhds (hseg p hp t))).comp (p, t) h1)
  -- the chart
  set φ := extChartAt (𝓡 3) x₀
  let E := EuclideanSpace ℝ (Fin 3)
  let V := EuclideanSpace ℝ (Fin n)
  have hι₁ : ∀ z ∈ φ.target, ContDiffAt ℝ ∞ (fun z => ι (φ.symm z)) z := fun z hz =>
    contMDiffAt_iff_contDiffAt.1 (hι.contMDiffAt.comp z
      ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hz)))
  -- the embedding in the chart
  obtain ⟨i, hi, hieq⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (eventually_of_mem ((isOpen_extChartAt_target x₀).mem_nhds hz₀) hι₁)
  -- the retraction in the chart
  let g : E × V → V := fun q => ι (φ.symm q.1) + q.2
  have hgd : ∀ᶠ q in 𝓝 (z₀, (0 : V)),
      q.1 ∈ φ.target ∧ g q ∈ U ∧ r (g q) ∈ φ.source ∧ ContDiffAt ℝ ∞ g q := by
    have h0 : g (z₀, 0) = ι (φ.symm z₀) := add_zero _
    have h1 : ∀ᶠ q in 𝓝 (z₀, (0 : V)), q.1 ∈ φ.target :=
      continuousAt_fst.preimage_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hz₀)
    have hgc : ContDiffAt ℝ ∞ g (z₀, 0) :=
      ((hι₁ z₀ hz₀).comp (z₀, (0 : V)) contDiffAt_fst).add contDiffAt_snd
    have hrc : ContinuousAt (fun q => r (g q)) (z₀, (0 : V)) :=
      ((hr.continuousOn.continuousAt (hU.mem_nhds (hmem _))).comp_of_eq hgc.continuousAt h0)
    filter_upwards [h1, hgc.continuousAt.preimage_mem_nhds (hU.mem_nhds (h0 ▸ hmem _)),
      hrc.preimage_mem_nhds ((isOpen_extChartAt_source x₀).mem_nhds
        (by rw [h0, hinv]; exact φ.map_target hz₀))] with q hq h2 h3
    exact ⟨hq, h2, h3, ((hι₁ q.1 hq).comp q contDiffAt_fst).add contDiffAt_snd⟩
  obtain ⟨K, hK, hKeq⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    (g := fun q => φ (r (g q))) (p := (z₀, (0 : V))) (hgd.mono fun q ⟨_, h2, h3, h4⟩ =>
      contMDiffAt_iff_contDiffAt.1 (((contMDiffAt_extChartAt'
        (by rwa [← extChartAt_source (𝓡 3)])).comp q
          ((hr.contMDiffAt (hU.mem_nhds h2)).comp q h4.contMDiffAt))))
  obtain ⟨GK, hGK, hGKv, hGK0⟩ := exists_partial_mean hK
  obtain ⟨GI, hGI, hGIv, hGI0⟩ := exists_partial_mean
    (hi.comp (contDiff_fst.add contDiff_snd) : ContDiff ℝ ∞ fun q : E × E => i (q.1 + q.2))
  let Δ : E × E → V := fun q => i (q.1 + q.2) - i q.1
  have hΔ : ContDiff ℝ ∞ Δ := (hi.comp (contDiff_fst.add contDiff_snd)).sub (hi.comp contDiff_fst)
  let L : E × ℝ × E → E →L[ℝ] E := fun q =>
    (GK (q.1, Real.smoothTransition q.2.1 • Δ (q.1, q.2.2))).comp (GI (q.1, q.2.2))
  have hL : ContDiff ℝ ∞ L :=
    (hGK.comp (contDiff_fst.prodMk
      (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd.fst).smul
        (hΔ.comp (contDiff_fst.prodMk contDiff_snd.snd))))).clm_comp
      (hGI.comp (contDiff_fst.prodMk contDiff_snd.snd))
  -- at the point the family is the identity
  have hid : (GK (z₀, 0)).comp (GI (z₀, 0)) = ContinuousLinearMap.id ℝ E := by
    have hlim : Tendsto (fun w : E => (z₀, i w - i z₀)) (𝓝 z₀) (𝓝 (z₀, (0 : V))) := by
      simpa using ((continuous_const (y := z₀)).prodMk
        (hi.continuous.sub (continuous_const (y := i z₀)))).tendsto z₀
    have hev : (fun w : E => K (z₀, i w - i z₀)) =ᶠ[𝓝 z₀] fun w => w := by
      filter_upwards [hlim.eventually hKeq, hieq,
        (isOpen_extChartAt_target x₀).mem_nhds hz₀] with w hw hw' hwt
      rw [hw]
      show φ (r (ι (φ.symm z₀) + (i w - i z₀))) = w
      rw [hw', hieq.self_of_nhds, add_sub_cancel, hinv, φ.right_inv hwt]
    have h1 : HasFDerivAt (fun w : E => (z₀, i w - i z₀))
        ((ContinuousLinearMap.inr ℝ E V).comp (fderiv ℝ i z₀)) z₀ := by
      refine ((hasFDerivAt_const z₀ z₀).prodMk
        (((hi.differentiable (by simp)) z₀).hasFDerivAt.sub_const (i z₀))).congr_fderiv ?_
      ext v <;> simp
    have h2 : HasFDerivAt (fun w : E => K (z₀, i w - i z₀))
        ((fderiv ℝ K (z₀, 0)).comp ((ContinuousLinearMap.inr ℝ E V).comp (fderiv ℝ i z₀))) z₀ :=
      HasFDerivAt.comp z₀ (by simpa using ((hK.differentiable (by simp)) (z₀, (0 : V))).hasFDerivAt)
        h1
    have h3 := h2.unique ((hasFDerivAt_id z₀).congr_of_eventuallyEq hev)
    have h4 : GI (z₀, 0) = fderiv ℝ i z₀ := by
      have hc : HasFDerivAt (fun q : E × E => i (q.1 + q.2))
          ((fderiv ℝ i z₀).comp
            (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E)) (z₀, 0) :=
        HasFDerivAt.comp (z₀, (0 : E))
          (by simpa using ((hi.differentiable (by simp)) z₀).hasFDerivAt)
          (hasFDerivAt_fst.add hasFDerivAt_snd)
      rw [hGI0]
      show (fderiv ℝ (fun q : E × E => i (q.1 + q.2)) _).comp _ = _
      rw [hc.fderiv]
      ext v
      simp
    rw [hGK0, h4, ContinuousLinearMap.comp_assoc]
    exact h3
  -- the neighbourhood
  have hPK : ∀ᶠ q : E × V × E in 𝓝 (z₀, 0, 0),
      Function.Injective ((GK (q.1, q.2.1)).comp (GI (q.1, q.2.2))) := by
    refine ContinuousAt.preimage_mem_nhds
      (f := fun q : E × V × E => (GK (q.1, q.2.1)).comp (GI (q.1, q.2.2)))
      (((hGK.comp (contDiff_fst.prodMk contDiff_snd.fst)).clm_comp
        (hGI.comp (contDiff_fst.prodMk contDiff_snd.snd))).continuous.continuousAt)
      (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
    show Function.Injective ((GK (z₀, 0)).comp (GI (z₀, 0)))
    rw [hid]
    exact fun _ _ h => h
  have hPd : ∀ᶠ q : E × V × E in 𝓝 (z₀, 0, 0),
      (q.1 ∈ φ.target ∧ g (q.1, q.2.1) ∈ U ∧ r (g (q.1, q.2.1)) ∈ φ.source) ∧
        K (q.1, q.2.1) = φ (r (g (q.1, q.2.1))) ∧ ‖q.2.1‖ < δ := by
    have hlim : Tendsto (fun q : E × V × E => (q.1, q.2.1)) (𝓝 (z₀, 0, 0)) (𝓝 (z₀, (0 : V))) :=
      (continuous_fst.prodMk continuous_snd.fst).tendsto _
    filter_upwards [hlim.eventually hgd, hlim.eventually hKeq,
      (continuous_snd.fst.norm.tendsto (z₀, (0 : V), (0 : E))).eventually_lt_const
        (show ‖(0 : V)‖ < δ by simpa using hδ)] with q h1 h2 h3
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1⟩, h2, h3⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hPK.and hPd)
  have hWev : ∀ᶠ q : E × E in 𝓝 (z₀, z₀), dist q.1 z₀ < ε ∧ dist (i q.2 - i q.1) 0 < ε ∧
      dist (q.2 - q.1) 0 < ε ∧ (q.1 ∈ φ.target ∧ i q.1 = ι (φ.symm q.1)) ∧
        (q.2 ∈ φ.target ∧ i q.2 = ι (φ.symm q.2)) ∧ ‖i q.2 - i q.1‖ < δ := by
    have hc1 : Tendsto (fun q : E × E => q.2 - q.1) (𝓝 (z₀, z₀)) (𝓝 0) := by
      exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    have hc2 : Tendsto (fun q : E × E => i q.2 - i q.1) (𝓝 (z₀, z₀)) (𝓝 0) := by
      exact Continuous.tendsto' ((hi.continuous.comp continuous_snd).sub
        (hi.continuous.comp continuous_fst)) _ _ (by simp)
    have hpt : ∀ᶠ z in 𝓝 z₀, z ∈ φ.target ∧ i z = ι (φ.symm z) :=
      ((isOpen_extChartAt_target x₀).eventually_mem hz₀).and hieq
    filter_upwards [(continuous_fst.tendsto (z₀, z₀)).eventually (ball_mem_nhds z₀ hε),
      hc2.eventually (ball_mem_nhds 0 hε), hc1.eventually (ball_mem_nhds 0 hε),
      (continuous_fst.tendsto (z₀, z₀)).eventually hpt,
      (continuous_snd.tendsto (z₀, z₀)).eventually hpt,
      hc2.norm.eventually_lt_const (show ‖(0 : V)‖ < δ by simpa using hδ)] with q a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  obtain ⟨ε', hε', hball'⟩ := Metric.eventually_nhds_iff.1 hWev
  have hW : ∀ z ∈ ball z₀ ε', ∀ w ∈ ball z₀ ε', dist (z, w) (z₀, z₀) < ε' := fun z hz w hw => by
    rw [Prod.dist_eq]
    exact max_lt hz hw
  refine ⟨ball z₀ ε', L, mem_ball_self hε', ⟨isOpen_ball,
    fun z hz => (hball' (hW z hz z hz)).2.2.2.1.1, hL, fun z hz w hw t => ?_⟩, fun z hz w hw => ?_⟩
  swap
  · obtain ⟨-, -, -, ⟨-, hiz⟩, ⟨-, hiw⟩, hlt⟩ := hball' (hW z hz w hw)
    show ‖ι (φ.symm w) - ι (φ.symm z)‖ < δ
    rwa [← hiz, ← hiw]
  obtain ⟨hz1, hv, hu, ⟨hzt, hiz⟩, ⟨hwt, hiw⟩, -⟩ := hball' (hW z hz w hw)
  set lam := Real.smoothTransition t
  have hΔe : Δ (z, w - z) = i w - i z := by simp [Δ, add_sub_cancel]
  have hP := hball (y := (z, lam • (i w - i z), w - z)) (by
    rw [Prod.dist_eq, Prod.dist_eq]
    refine max_lt hz1 (max_lt (lt_of_le_of_lt ?_ hv) hu)
    rw [dist_zero_right, dist_zero_right, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hlam t))
  obtain ⟨hinj, ⟨-, hgU, hgs⟩, hKv, -⟩ := hP
  have hLe : L (z, t, w - z) =
      (GK (z, lam • (i w - i z))).comp (GI (z, w - z)) := by simp only [L, hΔe, lam]
  have hK0 : K (z, 0) = z := by
    have hP0 := hball (y := (z, (0 : V), (0 : E))) (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      exact max_lt hz1 (by simpa using hε))
    rw [hP0.2.2.1]
    show φ (r (ι (φ.symm z) + 0)) = z
    rw [add_zero, hinv, φ.right_inv hzt]
  have hval : z + lam • L (z, t, w - z) (w - z) = φ (r (g (z, lam • (i w - i z)))) := by
    have e2 : GI (z, w - z) (w - z) = i w - i z := by
      rw [hGIv]
      simp
    rw [hLe, ContinuousLinearMap.comp_apply, e2, ← map_smul, hGKv, hK0, hKv]
    exact add_sub_cancel _ _
  refine ⟨by rw [hLe]; exact hinj, ?_, ?_⟩
  · rw [hval]
    exact φ.map_source hgs
  · rw [hval, φ.left_inv hgs]
    simp only [hH, g, hiz, hiw]
    rfl

end Manifold3.KKT

end

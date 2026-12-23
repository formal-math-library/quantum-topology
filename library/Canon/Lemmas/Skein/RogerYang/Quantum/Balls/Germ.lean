/-
A germ of a diffeomorphism fixing a point as the last stage of a supported family.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# A germ as a supported isotopy

A map fixing the origin of a vector space, smooth near it and of positive Jacobian determinant
there, agrees near the origin with the last stage of a family of diffeomorphisms which fix the
origin and are supported in a given ball.

## Main statement

* `Manifold.exists_supportedFamily_germ`.
-/

open Set Function Filter Metric
open scoped ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A germ as the last stage of a supported family.** -/
theorem exists_supportedFamily_germ {G : E → E} {W : Set E} (hW : IsOpen W) (h0W : (0 : E) ∈ W)
    (hG : ContDiffOn ℝ ∞ G W) (hG0 : G 0 = 0) (hdet : 0 < (fderiv ℝ G 0).det) {R : ℝ}
    (hR : 0 < R) :
    ∃ Θ : ℝ → E → E, IsSupportedFamily (ball 0 R) Θ ∧ (∀ t, Θ t 0 = 0) ∧
      ∀ᶠ y in 𝓝 (0 : E), Θ 1 y = G y := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set L : E →L[ℝ] E := fderiv ℝ G 0 with hL
  set Le : E ≃L[ℝ] E := L.toContinuousLinearEquivOfDetNeZero hdet.ne'
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := Surface.Plane.exists_linear_family L hdet
  -- the germ read through its differential, less the identity
  set k : E → E := fun y => Le.symm (G y) - y with hk
  have hkW : ContDiffOn ℝ ∞ k W := (Le.symm.contDiff.comp_contDiffOn hG).sub contDiffOn_id
  have hk0 : k 0 = 0 := by simp [k, hG0]
  have hkd : ∀ y ∈ W, HasFDerivAt k
      ((Le.symm : E →L[ℝ] E).comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E) y := fun y hy =>
    ((Le.symm : E →L[ℝ] E).hasFDerivAt.comp y ((hG.contDiffAt (hW.mem_nhds hy)).differentiableAt
      (by simp)).hasFDerivAt).sub (hasFDerivAt_id y)
  have hkd0 : (Le.symm : E →L[ℝ] E).comp (fderiv ℝ G 0) - ContinuousLinearMap.id ℝ E = 0 := by
    ext w
    have : Le w = L w := rfl
    simp [← hL, ← this]
  have hev : ∀ᶠ y in 𝓝 (0 : E), y ∈ W ∧
      ‖(Le.symm : E →L[ℝ] E).comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 := by
    refine (hW.eventually_mem h0W).and (((continuousAt_const.clm_comp ((hG.continuousOn_fderiv_of_isOpen
      hW (by simp)).continuousAt (hW.mem_nhds h0W))).sub continuousAt_const).norm.eventually_lt
      continuousAt_const ?_)
    simp only [Pi.sub_apply, hkd0, norm_zero]
    norm_num
  obtain ⟨ρ, hρ, hρW⟩ := Metric.eventually_nhds_iff.1 hev
  have hball : ∀ {y : E}, y ∈ ball (0 : E) ρ → y ∈ W ∧
      ‖(Le.symm : E →L[ℝ] E).comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E‖ < 1 / 2 :=
    fun {y} hy => hρW hy
  have hlip : ∀ x ∈ ball (0 : E) ρ, ∀ y ∈ ball (0 : E) ρ, ‖k y - k x‖ ≤ 1 / 2 * ‖y - x‖ :=
    fun x hx y hy => (convex_ball 0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hkd z (hball hz).1).hasFDerivWithinAt) (fun z hz => (hball hz).2.le) hx hy
  -- the family of embeddings
  set τ := Real.smoothTransition
  have hτ : ∀ s, τ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set f : ℝ → E → E := fun s y => A (1 - τ s) (y + τ s • k y) with hf
  have hfc : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ ball (0 : E) ρ) := by
    have h1 : ContDiff ℝ ∞ fun q : ℝ × E => τ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact hAs.comp_contDiffOn ((contDiff_const.sub h1).contDiffOn.prodMk (contDiffOn_snd.add
      (h1.contDiffOn.smul (hkW.comp contDiffOn_snd fun q hq => (hball hq.2).1))))
  have hf00 : ∀ s, f s 0 = 0 := fun s => by simp [hf, hk0]
  have hsmall : ∀ᶠ y in 𝓝 (0 : E), ∀ s ∈ Icc (0 : ℝ) 1, f s y ∈ ball (0 : E) R := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : ContinuousAt (fun z : E × ℝ => f z.2 z.1) (0, s) :=
      ContinuousAt.comp' (g := uncurry f) (f := fun z : E × ℝ => (z.2, z.1))
        (hfc.continuousOn.continuousAt ((isOpen_univ.prod isOpen_ball).mem_nhds
          (show (s, (0 : E)) ∈ univ ×ˢ ball (0 : E) ρ from ⟨trivial, mem_ball_self hρ⟩)))
        continuous_swap.continuousAt
    refine hc.eventually_mem (isOpen_ball.mem_nhds ?_)
    simpa [hf00] using hR
  obtain ⟨ρ', hρ', hρR⟩ := Metric.eventually_nhds_iff.1 hsmall
  set r := min ρ ρ' / 2 with hr
  have hr0 : 0 < r := by positivity
  have hrρ : closedBall (0 : E) r ⊆ ball 0 ρ :=
    closedBall_subset_ball (by linarith [min_le_left ρ ρ'])
  have hrR : ∀ y ∈ closedBall (0 : E) r, dist y 0 < ρ' := fun y hy =>
    lt_of_le_of_lt (mem_closedBall.1 hy) (by linarith [min_le_right ρ ρ'])
  have hAinj : ∀ t, Injective (A t) := fun t =>
    ((A t).toContinuousLinearEquivOfDetNeZero (hA t).ne').injective
  -- the perturbation of the identity is injective
  have hsep : ∀ s, ∀ u w : E, ‖w‖ ≤ 1 / 2 * ‖u‖ → u + τ s • w = 0 → u = 0 := fun s u w hw e => by
    have h1 : ‖u‖ ≤ 1 / 2 * ‖u‖ := by
      calc ‖u‖ = ‖τ s • w‖ := by rw [eq_neg_of_add_eq_zero_left e, norm_neg]
        _ ≤ ‖w‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hτ s).1]
          exact mul_le_of_le_one_left (norm_nonneg w) (hτ s).2
        _ ≤ 1 / 2 * ‖u‖ := hw
    exact norm_le_zero_iff.1 (by linarith)
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) (closedBall (0 : E) r) := fun s _ x hx y hy e => by
    have h1 := hAinj _ e
    refine (sub_eq_zero.1 (hsep s (y - x) (k y - k x) (hlip x (hrρ hx) y (hrρ hy)) ?_)).symm
    rw [smul_sub]
    linear_combination (norm := abel) -(h1 : x + τ s • k x = y + τ s • k y)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : E) r,
      Bijective (fderiv ℝ (f s) y) := fun s _ y hy => by
    obtain ⟨hyW, hyn⟩ := hball (hrρ hy)
    have hd : HasFDerivAt (f s) ((A (1 - τ s)).comp (ContinuousLinearMap.id ℝ E + τ s •
        ((Le.symm : E →L[ℝ] E).comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E))) y :=
      (A (1 - τ s)).hasFDerivAt.comp y ((hasFDerivAt_id y).add ((hkd y hyW).const_smul (τ s)))
    rw [hd.fderiv]
    have hi : Injective ((A (1 - τ s)).comp (ContinuousLinearMap.id ℝ E + τ s •
        ((Le.symm : E →L[ℝ] E).comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E))) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => hsep s w
        (((Le.symm : E →L[ℝ] E).comp (fderiv ℝ G y) - ContinuousLinearMap.id ℝ E) w)
        (((ContinuousLinearMap.le_opNorm _ w)).trans
          (mul_le_mul_of_nonneg_right hyn.le (norm_nonneg w))) ?_
      exact hAinj _ (by rw [map_zero]; exact hw)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨Θ, T, hΘ, -, -, -, hT1, -, hag⟩ := exists_supportedFamily_extending
    (isCompact_closedBall (0 : E) r) isOpen_ball hrρ hfc
    (fun y _ => by simp [hf, τ, hA1]) (isOpen_ball (x := (0 : E)) (ε := R)) isOpen_empty
    (fun s y hy => absurd hy.1 (notMem_empty y)) hinj hder
    (fun s hs y hy => Or.inl (hρR (hrR y hy) s hs))
  refine ⟨Θ, hΘ, fun t => ?_, ?_⟩
  · rw [hag.self_of_nhdsSet 0 (mem_closedBall_self hr0.le) t, hf00]
  · filter_upwards [eventually_nhdsSet_iff_forall.1 hag 0 (mem_closedBall_self hr0.le)] with y hy
    rw [hy 1, hT1]
    simp only [hf, k, τ, Real.smoothTransition.one, sub_self, one_smul, add_sub_cancel, hA0]
    exact Le.apply_symm_apply (G y)

end Manifold
